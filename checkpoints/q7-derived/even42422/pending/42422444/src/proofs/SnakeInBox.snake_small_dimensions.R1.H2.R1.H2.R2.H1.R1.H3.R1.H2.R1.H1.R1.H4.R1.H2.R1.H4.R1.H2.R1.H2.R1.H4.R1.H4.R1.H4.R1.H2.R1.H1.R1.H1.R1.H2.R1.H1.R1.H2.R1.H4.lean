import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31001 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 9372081008709192351820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 91270472106022) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 5829855753602429288464) (lf 10403111059) (lf 10403111059)) (node (lf 135801968418967) (lf 9298113863140357341214) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 115459526590546) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 7453286324582622838798) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102815008792731) (lf 6715326495137909162008) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 9371765739143089799212) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1157555957258895398) (lf 14832853205) (lf 14832853205)) (node (lf 9445881518900173848766) (lf 9002758790178584969242) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11544101029) (lf 6715371533333206204444) (lf 11544101029) (lf 11544101029)) (node (lf 14430052551) (lf 9150485880549023481910) (lf 14430052551) (lf 14430052551)) (node (lf 1958055) (lf 1157559260625666158) (lf 1958055) (lf 1958055)) (node (lf 3522857) (lf 9003074048749571244070) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13624369291) (lf 3244399) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 9298239993616737894484) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 11946524722) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 98966516727954) (lf 9297861653864642740240) (lf 98966516727954) (lf 98966516727954)) (node (lf 3825541145) (lf 7895990182247599030312) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 1107974028549603342) (lf 5973385241) (lf 5973385241)) (node (lf 69827243630683) (lf 747687708163620886) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 8043618172539944263818) (lf 7822203197156533583896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 9150404811357684154414) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 14094180434) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 11141414950) (lf 3482023) (lf 3482023))) (node (node (lf 1333096279248805926) (lf 7822203199355556839452) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1044953874766045320) (lf 9371909859828724056118) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175145129) (lf 9530572814) (lf 16175145129) (lf 16175145129)) (node (lf 3522871) (lf 129755660517446) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453732493) (lf 3252619) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363716799950966136882) (lf 7822239229252087496734) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410953375891) (lf 9372081028500401651824) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028021) (lf 1044946173620453450) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615582834835) (lf 9297942718657935556624) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115739) (lf 9150422822457658785832) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 1157555956185153558) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732019293) (lf 115458787917846) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636696870935) (lf 7822347312344609701912) (lf 34636696870935) (lf 34636696870935)) (node (lf 401441) (lf 7896134300734210031662) (lf 401441) (lf 401441)) (node (lf 778329) (lf 16778535034) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 945853789289201714) (lf 3277079) (lf 3277079))) (node (node (lf 8560118009301034123428) (lf 7527109337371195686940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 9150548933142830039098) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 13557104714) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 135254024044626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10035389090458612408334) (lf 3309947) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 141300532838470) (lf 16443482325) (lf 16443482325)) (node (lf 17114800375) (lf 7305658328797149446158) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 9298239956233342550032) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 8855392010868080934952) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 1343521) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 9003083047152732979222) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191075032088930599054) (lf 6198817663272125448220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 9298239972726016966702) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 1157552661139882058) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 1126030759733182574) (lf 3440925) (lf 3440925))) (node (node (lf 1062952877965025420) (lf 9371864809538799108124) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 43435743043599) (lf 9298086864632337252424) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 675618018826567694) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 137455463252086) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 110512261177481) (lf 3195235) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 9372080982320913285148) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 9150548944137946316878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718383) (lf 111061681406026) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 7822104113566684741648) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9298122870339612098590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 141303619879028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238745) (lf 9224173755661961019406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102814874558603) (lf 7822131139562495524888) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341815) (lf 9371873825534146887724) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1157562554328760358) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 111061009776666) (lf 1056889) (lf 1056889))) (node (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 7822347328837284118582) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365787725990) (lf 1157562559563251828) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3457327) (lf 108863597101106) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112709673787531) (lf 3408241) (lf 112709673787531) (lf 112709673787531)) (node (lf 168229171789875) (lf 7600842271570151194654) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432081) (lf 9371927891819419615318) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 15570403432) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 116560313417880) (lf 7379409277394614468624) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416639145) (lf 9371729708147047514152) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 10066599958) (lf 14564384981) (lf 14564384981)) (node (lf 13946297033705294348346) (lf 945846091768283158) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1279072873855819802) (lf 7600878297068635340824) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12819226783) (lf 8043618181331607306286) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 15839010924) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 1107976778805067814) (lf 3211535) (lf 3211535))) (node (node (lf 101716168335525) (lf 9371729701549977747484) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979639883) (lf 9372062982216054931510) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803273) (lf 10335879194) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440961) (lf 137452242026566) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43433863553039) (lf 3375481) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995749) (lf 9297978755151535980574) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130453138) (lf 141303082745889) (lf 119861130453138) (lf 119861130453138)) (node (lf 138555110105268) (lf 1108019658147938420) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782145171) (lf 8043618164838932889616) (lf 118209782145171) (lf 118209782145171)) (node (lf 138001394393267) (lf 8043681228427855724584) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 1125988427595989014) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 134150485868566) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52231030431771) (lf 9371873814539030609944) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 9298086850338686091310) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 1157554858552557618) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 909835987386449990) (lf 3408153) (lf 3408153))) (node (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9150566947541339553850) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788193594314408012) (lf 15973023854) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195211) (lf 134155988795496) (lf 3195211) (lf 3195211)))) (node (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 8855337962174994251806) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 141302814539880) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 9076545759876487626766) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161576584) (lf 6420169582758764707864) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9150548923247225389096) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 141303083204716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634747966) (lf 801730903960600602) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 6715326497336932417564) (lf 1318945) (lf 1318945)) (node (lf 630857) (lf 9371765743541136310324) (lf 630857) (lf 630857)) (node (lf 2105561) (lf 1157555960211685458) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 115459861659686) (lf 3440927) (lf 3440927))) (node (node (lf 61026049777679) (lf 8855364982673246896156) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 9298113886230101524552) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 945833996469288974) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424597) (lf 9002920932959310135346) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 109962438246537) (lf 3342691) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702673) (lf 7600815249972386922526) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 11141218342) (lf 1974385) (lf 1974385))) (node (node (lf 14295441555) (lf 5829873768000938803216) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361651826838) (lf 9298140884738121613342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9529729038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854496202495295672) (lf 9224281842053018107918) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008776331) (lf 9150296712871999160344) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309039) (lf 9371927868729675431980) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 13288128545) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 130852219371546) (lf 2105593) (lf 2105593))) (node (node (lf 100617059377319) (lf 9371702679952213475356) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 9371873831031705026614) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 11007000712) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 129754318340146) (lf 3277107) (lf 3277107)))) (node (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816485367955) (lf 9297942726354516951070) (lf 102816485367955) (lf 102816485367955)) (node (lf 8855378520966094717072) (lf 9372062999808240975958) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 16509927542) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 7379454313390888255504) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 7896026211044618059816) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 1157533965952270358) (lf 14564368585) (lf 14564368585)) (node (lf 139654890217690) (lf 1107975678353915926) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 10537361549) (lf 9371765728147973521432) (lf 10537361549) (lf 10537361549)) (node (lf 516145) (lf 9371783754641110941742) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 17248927854) (lf 14967070879) (lf 14967070879)) (node (lf 3375377) (lf 14094205010) (lf 3375377) (lf 3375377))) (node (node (lf 128104447402121) (lf 7379517370382741323804) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188972619) (lf 9150485882748046737466) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621220008) (lf 108862658117702) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3547567) (lf 130855440597066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014783430770703) (lf 3473785) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443154611) (lf 7600896314765679738910) (lf 16443154611) (lf 16443154611)) (node (lf 7852433491) (lf 17248125064) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 7453160223793056235534) (lf 2023543) (lf 2023543))) (node (node (lf 963870386017198226) (lf 8855337954478412857360) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001260109979) (lf 9371864816135868874792) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439179) (lf 17248239642) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 8560090973405255712790) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550765582) (lf 9298113859841822457880) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 9298113871936450363438) (lf 1548473) (lf 1548473)) (node (lf 663585) (lf 1157540566243360838) (lf 663585) (lf 663585)) (node (lf 3522841) (lf 1098989370759610442) (lf 3522841) (lf 3522841))) (node (node (lf 130304007577765) (lf 9371783744745506291740) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 9372026955618059157562) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 1044932979212484658) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391821) (lf 134156257230956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 6493974569610265067656) (lf 3359103) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730989123407855638) (lf 7896134291938117009438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 135250735857782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 115458251046926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738724379) (lf 7822122132363240767512) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 9150666016837537234984) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 17248337958) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889967) (lf 1071946881603321882) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270353) (lf 7600770212876601507868) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 7379535399074901999670) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 1157555961688080488) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227943) (lf 134151559610406) (lf 3227943) (lf 3227943))) (node (node (lf 1071961176731410598) (lf 8855392004271011168284) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300559) (lf 9298239987019668127816) (lf 114912858300559) (lf 114912858300559)) (node (lf 61030076637231) (lf 1107963583054921742) (lf 61030076637231) (lf 61030076637231)) (node (lf 3359063) (lf 9003083062545895768114) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 8855193846986918133790) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 9372081009808703979598) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 1044926382411153446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12147990681) (lf 7822122127965194256400) (lf 12147990681) (lf 12147990681)) (node (lf 8120639543) (lf 9372080983420424912926) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 1044923633766301710) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 9224480000436622770190) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868939) (lf 9297915701458217795608) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 6863008546213539004462) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 13556596769) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 9076599809669085937690) (lf 3285391) (lf 3285391))) (node (node (lf 100067236446375) (lf 9371720694350722990108) (lf 100067236446375) (lf 100067236446375)) (node (lf 972891882211819656) (lf 9371900852629469298742) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1621357445551554600) (lf 108861047504966) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424565) (lf 137450899849266) (lf 3424565) (lf 3424565)))) (node (node (node (lf 774704907479523466) (lf 3277173) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102266796662930) (lf 6863008537417445982238) (lf 102266796662930) (lf 102266796662930)) (node (lf 185823237144659) (lf 9298276025712291807322) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 1107983374264221746) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10256777044239291973655) (lf 7379481334988652527632) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1157552657650221078) (lf 14564270233) (lf 14564270233)) (node (lf 139654822838458) (lf 9076545764274534137878) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 12684861581) (lf 7896107267041817853976) (lf 12684861581) (lf 12684861581)) (node (lf 499761) (lf 8855337970971087274030) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 16509747233) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 16375906420) (lf 3490065) (lf 3490065))) (node (node (lf 128105521160357) (lf 8855256896282189807644) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860593524939) (lf 9298086856935755857978) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255299691) (lf 135250937184374) (lf 8255299691) (lf 8255299691)) (node (lf 3162439) (lf 127557442535506) (lf 3162439) (lf 3162439)))) (node (node (node (lf 927837190414786698) (lf 3195259) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058213) (lf 8855274911780210950174) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 1114145) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975031351) (lf 6567734522651896659982) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774806) (lf 9298086833846011674640) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126004373065261210) (lf 9150512894450206359592) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 1157555956453589018) (lf 122610245066955) (lf 122610245066955)) (node (lf 139104664527069) (lf 9076707893861119770646) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014031999119) (lf 9371909843336049639448) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515697) (lf 9298122879135705120814) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1157555959406379078) (lf 1827025) (lf 1827025)) (node (lf 3293467) (lf 1126015366570393682) (lf 3293467) (lf 3293467))) (node (node (lf 130303739076749) (lf 8855337961075482624028) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298815628) (lf 9371864833728054919240) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 138554573168812) (lf 1062960571861532746) (lf 138554573168812) (lf 138554573168812)) (node (lf 3457359) (lf 135255903092846) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237139) (lf 3473791) (lf 1237139) (lf 1237139)) (node (lf 135802102669463) (lf 9371873817837565493278) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 141297580081178) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 134149948997646) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404369013426501156891) (lf 9297861658262689251352) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12685058221) (lf 9372062974519473537064) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 945847192018108454) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 7453232287984164061210) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319057) (lf 8855148809891132719132) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 9150422830154240180278) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908935) (lf 1157562558757945448) (lf 1908935) (lf 1908935)) (node (lf 3408169) (lf 8781541983078813581350) (lf 3408169) (lf 3408169))) (node (node (lf 1071961176664227982) (lf 9298122869240100470812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 9371900864724097204300) (lf 131406606491851) (lf 131406606491851)) (node (lf 13503584176538449985582) (lf 909809597496770582) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375457) (lf 8781695129655400267858) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1196170) (lf 3514795) (lf 1196170) (lf 1196170)) (node (lf 3288703017) (lf 9371927859933582409756) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 7896161339924160348238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 1343628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 6420151563962208682000) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8043744273325080887326) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 141301338177618) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 8707664921597154050062) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407194837147) (lf 6862900447727854010392) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 8043618180232095678508) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 1157559255793827878) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 9076545766473557393434) (lf 2105473) (lf 2105473))) (node (node (lf 12080971941) (lf 6862945485923151052828) (lf 12080971941) (lf 12080971941)) (node (lf 14430101703) (lf 9298059833138968330294) (lf 14430101703) (lf 14430101703)) (node (lf 2023623) (lf 1157560360137310318) (lf 2023623) (lf 2023623)) (node (lf 3391789) (lf 9003083055948826001446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 909811796654784651) (lf 3285391) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 32439284441139) (lf 6715398556030482104350) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 9372026969911710318676) (lf 14027448465) (lf 14027448465)) (node (lf 132507057856721) (lf 13288702022) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 116558702772370) (lf 6198817656675055681552) (lf 116558702772370) (lf 116558702772370)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 1157562552718147598) (lf 8120901705) (lf 8120901705)) (node (lf 69827243630651) (lf 11007082518) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8043618171440365453450) (lf 7895990173451506008088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 9297978763947629002798) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 17248698450) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 1044926384021766182) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786848227366) (lf 7895990175650529263644) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 909805199181824014) (lf 16712016073) (lf 16712016073)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171471) (lf 3277175) (lf 1171471) (lf 1171471)) (node (lf 1387172460931514421) (lf 7896026205547059920926) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 119861130461395) (lf 9372081032898448162936) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 1098989369148997706) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118207768879251) (lf 7896026197850478526480) (lf 118207768879251) (lf 118207768879251)) (node (lf 67624193450011) (lf 9371783751342576058408) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 1098966829831716886) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727731888189) (lf 127553416003606) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 52228882915351) (lf 7896134288639582126104) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056817) (lf 8043708253324154880046) (lf 1056817) (lf 1056817)) (node (lf 778321) (lf 17249026170) (lf 778321) (lf 778321)) (node (lf 3293463) (lf 1062947379601047602) (lf 3293463) (lf 3293463))) (node (node (lf 8560081976655523119240) (lf 7600896313666168111132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315497035) (lf 9298122885732774887482) (lf 7315497035) (lf 7315497035)) (node (lf 68727060930605) (lf 14093975634) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 137453047332946) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1225023082331373585) (lf 3375485) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 31339772796951) (lf 7822320294045380313118) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269854716114) (lf 111061480046666) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672215) (lf 7453232281387094294542) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119307280507017) (lf 9372026932528314974224) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 9298113868637915480104) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 1343649) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 9224480004834669281302) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 6346391615862070296604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 9372026949020989390894) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 1157555959674814538) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 97867675353126) (lf 3473693) (lf 3473693))) (node (node (lf 8707709976289488437388) (lf 7822347314543632957468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534031) (lf 9371873840927309676616) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574827) (lf 747675612864626702) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293523) (lf 7453376416366379712562) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 6420223629252828135454) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 9371909873022863589454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 115459727917138) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 7895891089861657165840) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9371909846634584522782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1157509776159227918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 8560199055398266290190) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407060603019) (lf 7895918115857467949080) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341807) (lf 7896161321232462676012) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 11945787425) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 115459056353306) (lf 1056881) (lf 1056881))) (node (node (lf 161631296618535) (lf 7895963154052764991516) (lf 161631296618535) (lf 161631296618535)) (node (lf 7047028807) (lf 7896134305132256542774) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1126035157578367094) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 111062620389426) (lf 3162419) (lf 3162419)))) (node (node (node (lf 95118293049483) (lf 3441009) (lf 95118293049483) (lf 95118293049483)) (node (lf 168229171806259) (lf 7895990176750040891422) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948553) (lf 9150666042126304673878) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107209818288) (lf 15838838892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 7822131135164449013776) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 6863008542915004121128) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 10805755926) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 1044925283570614294) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10478164998020239958042) (lf 7896026202248525037592) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 8855274920576303972398) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 17248911468) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 11946721330) (lf 3244303) (lf 3244303))) (node (node (lf 92919941079177) (lf 6862999529118679597084) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486237360290627659) (lf 9372080996614564446262) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803241) (lf 1044919785072951322) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473729) (lf 115462277578826) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058227) (lf 9371765731446508404766) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 141303619682337) (lf 1744981) (lf 1744981)) (node (lf 136355885252788) (lf 6124994650483552600078) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 118209782210711) (lf 7600959357463881646096) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001394393243) (lf 8855337967672552390696) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 1157562553255018518) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419772) (lf 135249997512726) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696838159) (lf 7896161310237346398232) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 9371873826633658515502) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 1157560356110778418) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 945864784405479494) (lf 3424537) (lf 3424537))) (node (node (lf 1351139265865973805) (lf 8855274910680699322396) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 130306960629963) (lf 9298140900131284402234) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314407980) (lf 16375677044) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244363) (lf 135255500439656) (lf 3244363) (lf 3244363)))) (node (node (node (lf 97316510998665) (lf 3473789) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258007) (lf 9298059819944828796958) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 141303082975340) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 97866064740366) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9298122875837170237480) (lf 4094009373) (lf 4094009373)) (node (lf 8191345281055680184474) (lf 141303620075636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634616894) (lf 909817295017689114) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 6862900449926877265948) (lf 270367) (lf 270367)) (node (lf 696393) (lf 8043618184630142189620) (lf 696393) (lf 696393)) (node (lf 1777825) (lf 1157560358258262098) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 127554489745446) (lf 3490079) (lf 3490079))) (node (node (lf 11142328850567662002190) (lf 9298086840443081441308) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929432590) (lf 8855401035659521736776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1044913188271620110) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473749) (lf 8781695112063214223410) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 109962438312073) (lf 3178857) (lf 109962438312073) (lf 109962438312073)) (node (lf 16174686383) (lf 7822176178857304195102) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 9298239990318203011150) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 801732002532704294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147990675) (lf 6198808649475800924176) (lf 12147990675) (lf 12147990675)) (node (lf 9076653868811560468630) (lf 9371927861033094037534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 10805690382) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8781695092272004923406) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820747) (lf 9297870665461944008728) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228309023) (lf 9372026947921477763116) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 13288874054) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 134150754304026) (lf 2105585) (lf 2105585))) (node (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 7896161326730020814902) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 91268861460518) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 130853829984306) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266796671155) (lf 9371729702649489375262) (lf 102266796671155) (lf 102266796671155)) (node (lf 1728595) (lf 9372081014206750490710) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 16778363002) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 7600815242275805528080) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 8855256902879259574312) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 909815645481811990) (lf 16711885013) (lf 16711885013)) (node (lf 139654890217658) (lf 1125990076863430678) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12684861595) (lf 8043618169236979400728) (lf 12684861595) (lf 12684861595)) (node (lf 516129) (lf 7600959373956556062766) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 16375513121) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 15570600040) (lf 3408145) (lf 3408145))) (node (node (lf 97318121808009) (lf 7822239228152575868956) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 8043699252721969889338) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 111061681373258) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 134153975529546) (lf 3178821) (lf 3178821)))) (node (node (node (lf 87420906365067) (lf 3506553) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622757) (lf 7822257243650597011486) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 88520216608782) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511255) (lf 8781325797102559870990) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419859607) (lf 9298059812248247402512) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 855787295844221082) (lf 7822347321140702724136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003542139091) (lf 1157522971104264218) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 8707664925995200561174) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421577519247) (lf 9371900836136794882072) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 9371900848231422787630) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1157552660871446598) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195163) (lf 1107996570014367818) (lf 3195163) (lf 3195163))) (node (node (lf 130304007577741) (lf 7600959364060951412764) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 9372062984415078187066) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 1062947377721999410) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457357) (lf 135255768875116) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 8043708244528061857822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 137449759113338) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 127552879132686) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 8043483061248158040088) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 9298239969427482083368) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1157522971909570598) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889951) (lf 1107975678622351386) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319071) (lf 7822131141761518780444) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 7896044233139708969014) (lf 47834058006599) (lf 47834058006599)) (node (lf 2900074) (lf 1157559260223012968) (lf 2900074) (lf 2900074)) (node (lf 3260711) (lf 135251071254566) (lf 3260711) (lf 3260711))) (node (node (lf 1071953480082833550) (lf 9371900838335818137628) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858267791) (lf 9372026963314640552008) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 747680010911137814) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424599) (lf 9076870038840868192306) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 11879653521) (lf 9297915704756752678942) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 8855401042256591503444) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 1071947980175425574) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14295474329) (lf 7895909104260166680592) (lf 14295474329) (lf 14295474329)) (node (lf 3825639465) (lf 6715398561528040243240) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 1157552657113350158) (lf 5973401625) (lf 5973401625)) (node (lf 68727732002907) (lf 738675011350642710) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 6862900449933387776138) (lf 9371702677753190219800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 7600878309163263246382) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 13557309514) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 8781695098869074690074) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 6715398554930970476572) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 8855401025763917086774) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621361843598065704) (lf 135249326571638) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506485) (lf 111063962566726) (lf 3506485) (lf 3506485)))) (node (node (node (lf 918820095555379338) (lf 3309941) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 7379517371482252951582) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 9372081016405773746266) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 1071965572361470022) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047979033067543) (lf 7895990169053459496976) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1062938032812687382) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 97866601611286) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 8855337958876459368472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056829) (lf 9150485876150976970798) (lf 1056829) (lf 1056829)) (node (lf 14966972575) (lf 16510099574) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 16510124150) (lf 3522833) (lf 3522833))) (node (node (lf 128104447385737) (lf 9297978754052024352796) (lf 128104447385737) (lf 128104447385737)) (node (lf 113263389532298) (lf 9371873833230728282170) (lf 113263389532298) (lf 113263389532298)) (node (lf 7449960523) (lf 11141185574) (lf 7449960523) (lf 7449960523)) (node (lf 3211591) (lf 129756465823826) (lf 3211591) (lf 3211591)))) (node (node (node (lf 927837191354318991) (lf 3219847) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443220149) (lf 9150422816960100646942) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 1319048) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537923153974) (lf 8781343811501069385742) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10330573028833030774806) (lf 8855391997673941401616) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126003273486450842) (lf 9298086847040151207976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003676356819) (lf 1157559254988521498) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345131196) (lf 8781596017478249103382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592727) (lf 9298239960631389061144) (lf 122608365592727) (lf 122608365592727)) (node (lf 1515681) (lf 9371909855430677545006) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1157560357452955718) (lf 2105567) (lf 2105567)) (node (lf 3326235) (lf 1126027461198299240) (lf 3326235) (lf 3326235))) (node (node (lf 130304812884109) (lf 9298059818845317169180) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 7822347338732888768584) (lf 1695823) (lf 1695823)) (node (lf 131957301805228) (lf 1071967771116290122) (lf 131957301805228) (lf 131957301805228)) (node (lf 3162451) (lf 137454926381166) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1269907) (lf 3506559) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 7896161313535881281566) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 1146913) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295481) (lf 135249460641806) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1270064576834273307) (lf 9371648634557661675544) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 9372080988917983051816) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1157540564095877158) (lf 8389369933) (lf 8389369933)) (node (lf 140204578693311) (lf 8560036932408750424090) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 99517413531813) (lf 9150296715071022415900) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 9371783759039157452854) (lf 179226167328839) (lf 179226167328839)) (node (lf 1908903) (lf 1157559260491448428) (lf 1908903) (lf 1908903)) (node (lf 3424553) (lf 8781559997477323096102) (lf 3424553) (lf 3424553))) (node (node (lf 1450033) (lf 9371909845535072895004) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 9150566957436944203852) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734831) (lf 1071939184082403350) (lf 17114734831) (lf 17114734831)) (node (lf 3408225) (lf 9003083080138081812562) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 9298239962830412316700) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 8855392031758801862734) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 97867541872690) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161207443) (lf 7379382255796850196496) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 8855401012569777553438) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 141303083008108) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 8781451897892126474254) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102814874558611) (lf 7379409281792660979736) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298010295745849426076) (lf 9371783753541599313964) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 1157560355305472038) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 97866870046746) (lf 1056895) (lf 1056895))) (node (node (lf 12081004709) (lf 7379454319987958022172) (lf 12081004709) (lf 12081004709)) (node (lf 117661570236615) (lf 9371846809433940754486) (lf 117661570236615) (lf 117661570236615)) (node (lf 2023591) (lf 1126030759531855982) (lf 2023591) (lf 2023591)) (node (lf 3506477) (lf 9076870032243798425638) (lf 3506477) (lf 3506477)))) (node (node (node (lf 86321394720907) (lf 3309935) (lf 86321394720907) (lf 86321394720907)) (node (lf 1378133375436881971) (lf 6862972508620426952734) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432137) (lf 9372081013107238862932) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856689) (lf 13557137482) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 116560313385106) (lf 6715326490739862650896) (lf 116560313385106) (lf 116560313385106)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 141298251251734) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 891802896239738902) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8043618172539877081226) (lf 8855220865286147522584) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 15570108449) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1071947981786038310) (lf 3547567) (lf 3547567))) (node (node (lf 1333122668064800809) (lf 8043564128240474112028) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 50033081294923) (lf 9298239977124063477814) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016041) (lf 90170020921366) (lf 16712016041) (lf 16712016041)) (node (lf 3375425) (lf 134153707094086) (lf 3375425) (lf 3375425)))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 8043600158137004769310) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661972979858) (lf 10805674113) (lf 117661972979858) (lf 117661972979858)) (node (lf 139104664330421) (lf 1107996568403755082) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 9297978747454954586128) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949019) (lf 7600959370658021179432) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 1157559254720086038) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366109) (lf 129752439291926) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696870927) (lf 8855364980474223640600) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 8855364992568851546158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778273) (lf 945853789087875122) (lf 778273) (lf 778273)) (node (lf 3326231) (lf 1071954578855804978) (lf 3326231) (lf 3326231))) (node (node (lf 8560118005452542083208) (lf 7822257242551085383708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285802504266) (lf 9371909862027747311674) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722466349) (lf 15570370664) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490121) (lf 129757942218856) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508531) (lf 7896107270340352737310) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761367) (lf 115459526557778) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 7748380186566983991310) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416393353) (lf 9372080975723843518480) (lf 12416393353) (lf 12416393353)) (node (lf 8389107771) (lf 9371900844932887904296) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 1343617) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243729007) (lf 747687708432056346) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843104910) (lf 6420178592157042720796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 9372062977818008420398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 1107996569813041226) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 108862791794726) (lf 3490077) (lf 3490077))) (node (node (lf 1433647) (lf 7896134290838605381660) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 7896161336625625464904) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856929871) (lf 9530605582) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342675) (lf 8781541989675883348018) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 92369178460297) (lf 3260771) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703057) (lf 6862945487022662680606) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 127554355822696) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10537345171) (lf 8043465042451602014224) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361651925142) (lf 8855419026968287068190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 747686058359308302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812229816) (lf 8781559984283183562766) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073885339) (lf 8043492068447412797464) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 9298122878036193493036) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 11946696754) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 127553684439066) (lf 2105599) (lf 2105599))) (node (node (lf 161631833489447) (lf 8043537106642709839900) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101532535098593321030) (lf 8855364996966898057270) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 1157562559697469558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 115460666966066) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112710479093899) (lf 3457393) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619602099) (lf 8043564129339985739806) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027399313) (lf 9298239994716249522262) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 15973056622) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 30238650343447) (lf 8043492064049366286352) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 17248206870) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 1071946881334886422) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958042) (lf 9150404799263056248856) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 9150422825756193669166) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 15972810785) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 13288898630) (lf 3260687) (lf 3260687))) (node (node (lf 128104447402149) (lf 8043591149838238384156) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246156383649867) (lf 8043681238323460374586) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132506789159081) (lf 91270472073254) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506497) (lf 127556905664586) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1216014782356914191) (lf 3424633) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12148170917) (lf 7379535385880762466334) (lf 12148170917) (lf 12148170917)) (node (lf 5973385299) (lf 134151224172660) (lf 5973385299) (lf 5973385299)) (node (lf 138554908508340) (lf 82472901722126) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 819742003801809042) (lf 7822320286348798918672) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001528610995) (lf 9298059825442386935848) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694811) (lf 10335035418) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 137449020801046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431767) (lf 8855392002071987912728) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564833) (lf 7896161322331974303790) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 1157562555134066738) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 1126008769500627014) (lf 3473689) (lf 3473689))) (node (node (lf 1351139265865973805) (lf 9150422815860589019164) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 121509793849485) (lf 9371927876426256826426) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429734148749316948012) (lf 16509894774) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3260747) (lf 137454523727976) (lf 3260747) (lf 3260747)))) (node (node (node (lf 114908697043081) (lf 3506557) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 8043699237328807100446) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 130852689346670) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 108861181181966) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437673631771) (lf 6862891440528599253016) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 9371909852132142661672) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 11140382753) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186097745982) (lf 945846092036718618) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 7379409283991684235292) (lf 270365) (lf 270365)) (node (lf 696397) (lf 9371864822732938641460) (lf 696397) (lf 696397)) (node (lf 2105553) (lf 1126015366369067090) (lf 2105553) (lf 2105553)) (node (lf 3522847) (lf 129753513033766) (lf 3522847) (lf 3522847))) (node (node (lf 105015105872015) (lf 7896161312436369653788) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 9150548940839411433544) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438324303) (lf 1071934786035892238) (lf 69826438324303) (lf 69826438324303)) (node (lf 3490133) (lf 9076843017243103920178) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 900812294652559497) (lf 3211625) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686313) (lf 7895963155152276619294) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 9372026966613175435342) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991999184944) (lf 891803995080278054) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14295474323) (lf 6862891436130552741904) (lf 14295474323) (lf 14295474323)) (node (lf 3825655849) (lf 9298239963929923944478) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 17248141326) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979499) (lf 9076870019049658892302) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073901723) (lf 9371657641756916432920) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 13288611910) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 135250265948186) (lf 3219847) (lf 3219847))) (node (node (lf 12282306727) (lf 8043555121041219354652) (lf 12282306727) (lf 12282306727)) (node (lf 128107132035209) (lf 8855392018564662329398) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098120) (lf 1147016) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326259) (lf 134152364916786) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 100067639189650) (lf 6862999530218191224862) (lf 100067639189650) (lf 100067639189650)) (node (lf 50033618231379) (lf 9150666044325327929434) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 909824990659559474) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252030385236410391) (lf 7895963147455695224848) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416524441) (lf 9150404808059149271080) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1157540563022135318) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663316666) (lf 91269531746326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14832345243) (lf 7600959361861928157208) (lf 14832345243) (lf 14832345243)) (node (lf 1056831) (lf 7822320302841473335342) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 16375881844) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 15839035500) (lf 3440913) (lf 3440913))) (node (node (lf 128104984289445) (lf 7896026204447548293148) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455051) (lf 8043708259921224646714) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 127554355789928) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 135253487173706) (lf 3260741) (lf 3260741)))) (node (node (node (lf 783713206245908618) (lf 3539321) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 7896044219945569435678) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 91270270746662) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 9076473702282449567758) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419851410) (lf 9371864802941729341456) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1126004373065261234) (lf 7896134297435675148328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003542139083) (lf 1157536165243994138) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 8781451902290172985366) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014032031895) (lf 8855401009271242670104) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 8855401021365870575662) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 1062958374515998790) (lf 1827037) (lf 1827037)) (node (lf 3244315) (lf 1126010968523882570) (lf 3244315) (lf 3244315))) (node (node (lf 103915460010125) (lf 7822320292945868685340) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298815690) (lf 9372080998813587701818) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127393965) (lf 945864782526431302) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490125) (lf 137454792163436) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7674638256168252850312) (lf 3408255) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107957911) (lf 8855364983772758523934) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 141296774774798) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371592886) (lf 129751902421006) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1270046982769180699) (lf 8855139800492854706200) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107357) (lf 9372026945722454507560) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1157533967026012198) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889919) (lf 1125990077131866138) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319069) (lf 7895918118056491204636) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 8043618185729653817398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1958121) (lf 1157560359734657128) (lf 1958121) (lf 1958121)) (node (lf 3309863) (lf 137450094542886) (lf 3309863) (lf 3309863))) (node (node (lf 1071961176731410574) (lf 8043744272225569259548) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 9372062992111659581512) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503584177088541573198) (lf 10067476502) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3539287) (lf 9224471013028577312818) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 6862963501421172195358) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 9298122900026426048596) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 1098969577939697702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295670937) (lf 8043483056850111528976) (lf 14295670937) (lf 14295670937)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 1157555955648282638) (lf 5973385289) (lf 5973385289)) (node (lf 68727732002875) (lf 84672461881366) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8043492070650799079562) (lf 7895981166252251250712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 7822239238048180518958) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 17248632906) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 9003083049351756234778) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128487) (lf 6862972507520915324956) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296258696) (lf 9150548930943806783542) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712081641) (lf 137448349827194) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 115462009143366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828891648401546) (lf 3162487) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325255864371) (lf 7527091324072197799966) (lf 64325255864371) (lf 64325255864371)) (node (lf 185823505596499) (lf 9298276037806919712880) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 1107994369380499526) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033116695) (lf 8043564121643404345360) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 33539064487963) (lf 8043618178033072422952) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 1157554856673509398) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 108861718052886) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 9298059816646293913624) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 9298059828740921819182) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 17248993398) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 16778559610) (lf 3211543) (lf 3211543))) (node (node (lf 128104984289417) (lf 9371765730346996776988) (lf 128104984289417) (lf 128104984289417)) (node (lf 119860459298954) (lf 8043735281518988918842) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255266891) (lf 11946491954) (lf 8255266891) (lf 8255266891)) (node (lf 3227975) (lf 130855977467986) (lf 3227975) (lf 3227975)))) (node (node (node (lf 927837191354310794) (lf 3244411) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16443154597) (lf 9297996769550045495326) (lf 16443154597) (lf 16443154597)) (node (lf 16443416787) (lf 2105480) (lf 16443416787) (lf 16443416787)) (node (lf 1684412239320891446) (lf 11007016974) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1261056277933719577) (lf 9298113855443775946768) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1126004372998078618) (lf 9371873823335123632168) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003676356811) (lf 1157560354500165658) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 8781695096670051434518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122608365592719) (lf 9372026936926361485336) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105529) (lf 9371927869829187059758) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1126008769299300422) (lf 1826977) (lf 1826977)) (node (lf 3375389) (lf 1108015261712040044) (lf 3375389) (lf 3375389))) (node (node (lf 846773498580074636) (lf 9371846795140289593372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523106831) (lf 8855365006862502707272) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554371571884) (lf 1044950571398529106) (lf 138554371571884) (lf 138554371571884)) (node (lf 3195219) (lf 135256305746036) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1466515) (lf 3539327) (lf 1466515) (lf 1466515)) (node (lf 105015642841239) (lf 8043735266125826129950) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 1319052) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 137448483930126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270064576834289691) (lf 6420178589958019465240) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 9371729710346070769708) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1157552658723962918) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 8707610884998695272474) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98967590600869) (lf 9297870667660967264284) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393167559) (lf 7896107283534492270646) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023663) (lf 1157560360003092588) (lf 2023663) (lf 2023663)) (node (lf 3457321) (lf 9076743931454231822374) (lf 3457321) (lf 3457321))) (node (node (lf 3288719401) (lf 8855419025868775440412) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 9372026965513663807564) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 747682209934393370) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 9076870070726705397868) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 8855401038958056620110) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 108862658150470) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 7600743184681767469072) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 9150548917749667250206) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 134151224262772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 9076599803072016171022) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120407060603027) (lf 7600770210677578252312) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1125991177113255974) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 108861986488346) (lf 1056893) (lf 1056893))) (node (node (lf 1368103) (lf 7600815248872875294748) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 1630375) (lf 1157560360539963508) (lf 1630375) (lf 1630375)) (node (lf 3359023) (lf 9224471006431507546150) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95117487743115) (lf 3375473) (lf 95117487743115) (lf 95117487743115)) (node (lf 168228903354419) (lf 7379481342685233922078) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948557) (lf 9298140915524447191126) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 14094008402) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 116560313417874) (lf 6862900443329807499280) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416639157) (lf 9297942731852075089960) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1157516373765963798) (lf 8120901657) (lf 8120901657)) (node (lf 67627146502203) (lf 909817294749253654) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 7600896323561772761134) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 17248878696) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 1098969579550310438) (lf 3383707) (lf 3383707))) (node (node (lf 97318121824421) (lf 9297942725255005323292) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979623499) (lf 9372026953419035902006) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638012073) (lf 10067443734) (lf 15638012073) (lf 15638012073)) (node (lf 3408193) (lf 135253218738246) (lf 3408193) (lf 3408193)))) (node (node (node (lf 43432789811215) (lf 3342711) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622771) (lf 9150404802561591132190) (lf 12416622771) (lf 12416622771)) (node (lf 119860996235410) (lf 88520216551438) (lf 119860996235410) (lf 119860996235410)) (node (lf 138555110105300) (lf 1108016359613055086) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118209782161559) (lf 9371765723749927010320) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916399648923) (lf 7896107275837910876200) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626341195803) (lf 1157560354231730198) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366077) (lf 130851950936086) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882915343) (lf 9298086838244058185752) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 9150512897748741242926) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 1157552659529269298) (lf 761945) (lf 761945)) (node (lf 3375385) (lf 1107983375874834482) (lf 3375385) (lf 3375385))) (node (node (lf 8560118009301034123400) (lf 7896044218846057807900) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323595) (lf 8855419042361449857082) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 15838806124) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539273) (lf 130857453863016) (lf 3539273) (lf 3539273)))) (node (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 30239992635415) (lf 8043681222930297585694) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 127554154463336) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 8781397854696597929998) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877001) (lf 5829873772398985314328) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 8855401018067335692328) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 141302814769256) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227999) (lf 11007115290) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8191210140627843072142) (lf 6641539521041959993372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5704884297) (lf 9372080992216517935150) (lf 5704884297) (lf 5704884297)) (node (lf 1777873) (lf 1157552661676752978) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 111061815083046) (lf 3359007) (lf 3359007))) (node (node (lf 61026184060967) (lf 8043708243428550230044) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232104501263) (lf 8855392028460266979400) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574799) (lf 801718808393170958) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375445) (lf 8781560004074392862770) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 109961364504713) (lf 3309923) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 7379454321087469649950) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 9371927887421373104206) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788145326) (lf 135250937217142) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12147957907) (lf 9297843639466133225488) (lf 12147957907) (lf 12147957907)) (node (lf 9076626847213796245654) (lf 9150566932148176764958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1157516373229092878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302006923448) (lf 9076707889463073259534) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194820755) (lf 8855148807692109463576) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 9298140892434703007788) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 17248436274) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 129752707727386) (lf 2105597) (lf 2105597))) (node (node (lf 161631833538599) (lf 9297915703657241051164) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614601) (lf 9298086854736732602422) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 78074721927182) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 127555295051826) (lf 3227955) (lf 3227955)))) (node (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617462112403) (lf 8855220868584682405918) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948497) (lf 9372026971011221946454) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 16375709812) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47830836387863) (lf 9297870661063897497616) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 7822239234749645635624) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1157522970835828758) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 1098968479099158550) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1279072875734892573) (lf 9297978751853001097240) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 516153) (lf 9297996778346138517550) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 15973228654) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 13557334090) (lf 3293455) (lf 3293455))) (node (node (lf 97318121824393) (lf 6863008536317934354460) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188956235) (lf 8855337977568157040698) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136904835670185) (lf 1343624) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 129755928952906) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9961593105864873607183) (lf 3449251) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 134702322573477) (lf 7527109338470707314718) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820755) (lf 137449759055994) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461982617780) (lf 6567716508253387145230) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963857191877664914) (lf 7896107262643771342864) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 138001528610971) (lf 9371846801737359360040) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 10805788698) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 7453286328980669349910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550798358) (lf 9150539907251877609496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105535) (lf 8855392014166615818286) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 1157536168196784198) (lf 1056849) (lf 1056849)) (node (lf 3490073) (lf 945866983428735050) (lf 3490073) (lf 3490073))) (node (node (lf 97318390243469) (lf 9297996768450533867548) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 9150666026733141884986) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 16778330234) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293515) (lf 130857722298476) (lf 3293515) (lf 3293515)))) (node (node (node (lf 114910844559497) (lf 3539325) (lf 114910844559497) (lf 114910844559497)) (node (lf 93694038668630720082395158) (lf 9371864810638310735902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 134151224230004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 111060204470286) (lf 17114783927) (lf 17114783927))) (node (node (lf 50029859676187) (lf 7600761203478323494936) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 9150566937645734903848) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 11141390374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711701987074490430) (lf 1044925283839049754) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270361) (lf 7526983236581629083676) (lf 270361) (lf 270361)) (node (lf 178126521466952) (lf 9372026952319524274228) (lf 178126521466952) (lf 178126521466952)) (node (lf 1712289) (lf 1157554862176436328) (lf 1712289) (lf 1712289)) (node (lf 3211559) (lf 130853024677926) (lf 3211559) (lf 3211559))) (node (node (lf 855780697969049742) (lf 8043735265026314502172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967755) (lf 9298122893429356281928) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438324271) (lf 1098956383800164366) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539285) (lf 9076861031641613434930) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 8043537107742221467678) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 9372062995410194464846) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 945847190608822310) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295670931) (lf 7379400270195359711248) (lf 14295670931) (lf 14295670931)) (node (lf 3825655833) (lf 9372026940224896368670) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 891801246435426318) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 9224443971639603740686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073868947) (lf 8855193843688383250456) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228243487) (lf 7600869301964008489006) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 17248600134) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 137449289236506) (lf 3252619) (lf 3252619))) (node (node (lf 12282355879) (lf 9297933718055750565916) (lf 12282355879) (lf 12282355879)) (node (lf 1044953874766045382) (lf 9298113876334496874550) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361844068098088) (lf 97865931227186) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391797) (lf 135251876560946) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552966797) (lf 3195253) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266662445202) (lf 8043591150937750011934) (lf 102266662445202) (lf 102266662445202)) (node (lf 1522266157846528083) (lf 9372026973210245202010) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528305913909) (lf 1071954577245192242) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047977422454807) (lf 9297915697060171284496) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622825) (lf 9297978760649094119464) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 1044923634303172630) (lf 16711885001) (lf 16711885001)) (node (lf 138555311210682) (lf 7748380190965030502422) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 121506572230797) (lf 7822320290746845429784) (lf 121506572230797) (lf 121506572230797)) (node (lf 499769) (lf 7896107279136445759534) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 17248977012) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 15973253230) (lf 3457297) (lf 3457297))) (node (node (lf 101716168319113) (lf 8043600157037493141532) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410282221707) (lf 8855364999165921312826) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 130852890673262) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 137452510462026) (lf 3293509) (lf 3293509)))) (node (node (node (lf 927828394321764490) (lf 3187075) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16443187381) (lf 8043618172535514284062) (lf 16443187381) (lf 16443187381)) (node (lf 14564368595) (lf 141298385354790) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 84671925010446) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 8043708236831480463376) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 8855364989270316662824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139035) (lf 1157552657918656538) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180221) (lf 9002812831175090257942) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076311) (lf 9298122867041077215256) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105533) (lf 9150548926545760272430) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1157554859894734918) (lf 1827033) (lf 1827033)) (node (lf 3277083) (lf 1108000968060878930) (lf 3277083) (lf 3277083))) (node (node (lf 130304812884133) (lf 7896107269240841109532) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280989769868) (lf 9150503904843137646664) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554573168844) (lf 1044946173352017994) (lf 138554573168844) (lf 138554573168844)) (node (lf 3359055) (lf 134156391448686) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7674638256168252833928) (lf 3441023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 9298086841542593069086) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 88521021947930) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 130851414065166) (lf 2039929) (lf 2039929))) (node (node (lf 1270064574955225115) (lf 9150287705672744402968) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 909818394999078950) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824415) (lf 91269800181786) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319065) (lf 8043492070646436053020) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 8855274924974350483510) (lf 179225630408775) (lf 179225630408775)) (node (lf 2023657) (lf 1126027460996972648) (lf 2023657) (lf 2023657)) (node (lf 3326247) (lf 7453376409769309945894) (lf 3326247) (lf 3326247))) (node (node (lf 8781505959783715618958) (lf 8855401011470265925660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 9372081006510169096264) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666798638) (lf 801723206439682070) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3318163) (lf 9076897073632771997770) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 8043555122140730982430) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 9371909876321398472788) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107217) (lf 1107976777194455078) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295670941) (lf 8855139796094808195088) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 7822203205952626606120) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 1157559254183215118) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 9076491721079005593622) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539944263826) (lf 7600842268271616311320) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325103) (lf 7896026214343152943150) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 14093533217) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 9076870025646728658970) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999399) (lf 7600842270470639566876) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 9298122883533751631926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 90169484050446) (lf 16175145161) (lf 16175145161)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567)))) (node (node (node (lf 918828892453707914) (lf 3211639) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325524299827) (lf 7600878300367170224158) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953392339) (lf 9372063014101892137072) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 945866981818122314) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421443301523) (lf 8855220860888101011472) (lf 87421443301523) (lf 87421443301523)) (node (lf 67624059232283) (lf 8855274917277769089064) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278219) (lf 1071945232067444758) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 111060741341206) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 17044242358287) (lf 9371864807339775852568) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056825) (lf 9371864819434403758126) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 16778215457) (lf 778333) (lf 778333)) (node (lf 3227927) (lf 891810593760657458) (lf 3227927) (lf 3227927))) (node (node (lf 6789194545579406164104) (lf 7379535384781250838556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593516682) (lf 8043744288718243676218) (lf 119860593516682) (lf 119860593516682)) (node (lf 1941613) (lf 13288669254) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 134154512400466) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10035389090458612408334) (lf 3277179) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 9002857885867424759972) (lf 9371783745845017919518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449557) (lf 108862456791110) (lf 16443449557) (lf 16443449557)) (node (lf 1684415537855774774) (lf 91268994875406) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10268893321) (lf 9298122862643030704144) (lf 10268893321) (lf 10268893321)) (node (lf 4094124085) (lf 7896161319033439420456) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356763) (lf 1157562553523453978) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513899808129212) (lf 9076843001849941131286) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7010483411371519295630) (lf 9372080980121890029592) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1450145) (lf 9150666020136072118318) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1157562556476244038) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 1108016361223667822) (lf 3391773) (lf 3391773))) (node (node (lf 1062952877965025444) (lf 8043699236229295472668) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556295) (lf 9150512912042392404040) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399170220) (lf 1108013060809736296) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3227987) (lf 137455329034356) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1728659) (lf 5756068777307456864272) (lf 1728659) (lf 1728659)) (node (lf 100617327796375) (lf 8855392005370522796062) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 2105484) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 7305712371992677990414) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87421711769739) (lf 6641539518842936737816) (lf 87421711769739) (lf 87421711769739)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1157554857747251238) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 8781397861293667696666) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 98967590600869) (lf 9371657643955939688476) (lf 98967590600869) (lf 98967590600869)) (node (lf 13893181639) (lf 8855337975369133785142) (lf 13893181639) (lf 13893181639)) (node (lf 1958087) (lf 1126029660020228204) (lf 1958087) (lf 1958087)) (node (lf 3506473) (lf 8781695105466144456742) (lf 3506473) (lf 3506473))) (node (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 9372062994310682837068) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194287) (lf 10335911962) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 9076897093423981297774) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p31001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ea45c284a30e262e9c20c870f220616fc5d5870306c20d3c31a829f1ae61a042bd8575109a340c6c0871f1056186c0f381f11649441e2d3870d0e261c3c2ec910722061c445d48bab06ba35cc31a8b69215a022c88951078ada15a42d3910ea2071c343888ba90e262e9c387856d0ad2162c2c7858d15722e1488891030e1a1c445d4870f0e262e9c2c78ab906ba1764856870d0e222ea43878bab220e2da2881d1030e1a1c4c5d387111752163c55c808b046a444e389870f0bb2175c001802f2161440e889870d0e222ea43878bab0ad2158c23191028ea31c943a851138e1a1c4c5d38711175216345c2858f1572162c387856d0ad244462ec910f872e1c44387836106ba19242c3910d82f60702885c58d1a4d442612e8648a20f18d469b4cdf8d3e337a882c4ff025d440e5cc86331a6d44062b1836306ae01ec09d50ff80f2058a87ec357069e203416b50fb85a2021c11c4c358b7615ca5fdc7130e222fec2e08c34a1f3007409250f78e261c3c2eb506d8e1e1c3435884e510191dde3bb906d06f143d604490f3803a000a878c70d0a7215c2877c507021604ea876c5ab0d21265e87682e505c2265a876c99305da273a875c4990e120a641888657068a19fc86387a8a18b43140974109869e156c0b241058212041400150e98036000a873c5530dd621c43fc50e58e3a1e5c12150e38b060e7a870c2ff0309437e0ba82f5063a0d9247ec049008e23f286ec20f03c1048600c8002823f0484000811ea1b709ac1368e12a1b3156c2ae8364a1af15fc20150d580f6000a317c7130c5d434e4838045123d43463d38344a19f184c2fb4a618afe101a513ca610092011c5134a6194c2011459950c1a1820d12866c07b0141432e14685850511432600c8038a07f1c94402473da07e1cf2863c71f109943162a9875f10ce1fea54dcab906322a6a861c1750a2200dc09d48018e4620042a947d590061f52860c7a510e321cc43850bf816a42f63a98f5990b61cf27aacf5909963d5285dc8670f2d42e625b868e8eab21043aa50b7824e028213dc2cd04f608e285ac5af0d2142ce4898635122142c610a82f902f60772074c17701d215a41b250af825e090c3b0884f0f3142b60bd82f904bd42ae2bd81bea153094c0c2415f82e6057a853c50f0dc134366878d0d06c933be6778cf106c9429618e82d2a147094c850c1a90305427e15a909aa13b093411b509b896a03a284cc24d014103a60bb80e8a12f05cc190815e8e531ca442d87c8a03b40743b75095a0061f7a430c7f710c1424e02890918e561ef2847d0050f914236177907ea1170144844c7710e5721043955087849a08d2842c47f0891420e03f8002a10315fc2c18fd88ddf1c14377507f8e0e13fc1a2812f0f4e219c3af507d868a20b441787aaa0f707640c247cd81fa1d5c38c87cd076141ce43388289583210442e47f190e61fc23ebc82710e61f5a40dc85710352afe12e81849577412c0c54741901215ca353c8230e811a8e0f48c94821f158c2ad8363069e043c276808502c51a762b1855b0116021c276469b8e1e1c3434d869d0d461a9c61d46a18e261c445608abb0b1a2afa34dc70f0e1a1a845e6869b17a91a863508695179541c683283768f831fdc3e050478cae164c1bc480da08e2034387870d069e061c1b0871320e2183c0f786b120e6158c2ad84eb0116404463f5071901a1c3c38686b1097a15d483890731a4e0f6c68e83ab0f9241e638a87bb20eb0e2c1bb43ab8e261c3c1d883ab0b6e0f042eb8d2aa0e741c440685750afe15f4387870d0d6212f42b4855b09c2121c83990751a7a119c21e87dd0e2a1dbc3dd818b06f2349c831c7130e22418a83bc07d000541d6389870d03ca183c1ed90611a7941ce387870d0d6213846915071901a15fc68b471b8e361dda837c77706f641b638d87c2a0d71c543dd837aa0d3120406a5039a072063a833c18b20cb1f043fb877497471c4c38885910b262e8a831c5910b2630aa830c46720bf0dec82ec43d20b71eec80ec85b0fb9400e42087ca901b1c3c38686b1203a348c38790470ac6156c80e84eb0e22404c6988d37097a417480187e18ae6203438c87e120b54176389870f0bae0f3c63f505b88a210ea823c70f0e1a411a5c6c5f30bd22e3282cc26908ce411282bc6350c66415611490430875414e3fb87e2a09f413c2b950518ae610ec827c80d209b208c3f0504b8ae61dbc42d8808a09301e4001504786ae0d3c16986b2a08b10f411590438fc61fdc3c9504183d2063a80ec4e1203940fe42d878ca07b09a4812c573204a08aa81dc5d70782406a81cc76f0e2a1e3411550378e261c442b685690af20e642d85035a00a1e32819c2270f1a1c543b7818ca063099c663502f84d208aa816c80d0ae540ae2db901aa053401c3e550278e221c3c22e8646a04b20343c8c8230f21407669884bd0e261c3c80e85d7204a16ec68e5025878212f48124b658cb22d92812c7170f960ebc68e5023a0320ec2810c7f70f9d407e1e183aea03b400c68e8d2b0786406e1d790198e2e1f2a80bd00d0f911ece42b87b2a02b020c001501384a21922808c0170005403e404900d90b61eea38bc7172017202c2b94b178e221c3c58b8b470c6a2d22804c4810891401e420880aa00b216c3b750038b6634aa800c7110e1e1c3433a822d0c91) (ReplayFast.packedGroup 6 0x1d243d3805f01b20d1402180ab0296059c5374715a1ee0d841ab81e10e292e1625380dc8e2b1c54386871317fa43dc3878c0115732c1c2e18abf1af51c56386871117fe1c4c5fe8b850b1a2f642c78ad1170e43dc3878c010c6a18cc5b68bf902f62c1c38a8ab8970f15b41b18361001201da5c2d0f70e221c345ff870f18021c4c5fe8b8516da3184675817b170e2c1c4f085c31af6027c3198bf899d743dc1b0835703c20602630c70d170a09745b64b878e1a2e145b68b8721ee1c3c600871317fa15b41b1836102f606ec58380770e292e1687b87110e1a2ffc3878c01047618d45c286491af52ea65d08cfe970b1c343878c0121ee1c4c5fe836106ae2e125d0c28b04d204b25c3c35721ee0d84386871317fa1c3c6008d6f170b170c0f08b06900f201c2b94b698ae640a41d64b018e221c3c3244ab9813e2782463c75f10ce1d22426c721105920ae1b0835700061c640bd8011004e078238cc36106ae077a38ac1270392170c0208c848c2b1c4c3888d7319d606ec2d8414d98c20e2c634412d8e261c44387870d0e062eac5d38ba90c2a2e1420c84a30b1a2134498816f054a04b458082070b86186c38c882a825b1c343898ba70e222ea430a8b850b1a1c543878bab06c20d5c096863516d205345c385c11ade077c389871102f616c20a6c70d0e222ea44268931054a05bc30a8b8509461c4c5d38419157200dc01a89bd118e08345d087330e6a1cdc38e871f0e421d7c3a587ab0ffe053406d4ab98e2a15b42b183d883c71c943c0412d8e1a213449881e30e262e9c38a870f175615b42b18d7b0b822e1c09683d8909b2ae43868713174e1c445d48615170a1634251870f17561c0c426809d16d2355e174829f0d024394425484d95721c343888ba90e1e2eac31a8d5683c72ae43868713174e1c445d48615170a163420c870f17561c0c318864903c62c0410385c305da186c414871d10ca1b4427f809f1379078e89387110e1e1c4c30a86490b6218c455c87150e1a0d841ab817b03c6441c096c70d0e262e9c3888ba90c2a2e142c684a308321c0c1528681109a1c7c096816f0e6a26f401888c7041a018a096c70d0e262e9c3888ba90c2a2e142c684a30e1e2eac3818d87025a17044638035170d449e3188ab90e1a1c4c5d38711175218545c2858d09461c543878bab0ada158c6b785c30b822c045c383d9006a00dc46389bd025a0a9414f89311aaf02745b44ab98e1e1c345d5871117522e643198713174e18545c2858d0e2a15b42b1835d06ce2e1c1ea83d9003644946bd85c3160200d401b88c7137a355c151829f15722da483b90aca24b1c443878646a243025c001412d8e1e1c345d582ef09fe1c4c5d3841d041a05c43888ba90e060d8c0964d578e1e1c345d582ef09fe1c4c5d3841d041a05c43888ba90e060d8c319849f025b1a04425884d0e3a1c7c3af87350ffa04b402f855301d6051c0218109149531262c381c68c2b15b42b486150b160e843868713174e1c445d486150b1e2ae400488c7001624c46248d572241448e0108002a2431c343898ba7083a1c445d4911f894e44760b7806322371cd438cc71f0e9603720a6c0ab0e1e1c345d587030ab60d8c1a784ff05de154c0968345029a03ac0b18a4a8c2b1c543868713174e1c3c5d5856d0ac618542e185c116022e1c1ec8035006e231c4de8171041a13fc1778ba10e321cca88bc02f00052e8601a88c702e2445a30ac7150e1a1c445d48713174e1c3c5d5870318d635bc1c98d570c2a20ac38f884d18922e845cc8633093e1a025d0c70d0e222ea438a8c6b189235bc1c98713174e355c30a882b0e3e1dec5d084a71262002c0d28ab8a2331ecc3dc4c4985460a9455c800b12612e8638a8c6b1ade0e4c3868713174e355c30a882b0e3e21343a58c490e222ea43878bab0e061a0433f863517422da406d91068c2b1c543868713174e1c0c2b685630ab6186c30a8415082210742f08b871722231c1ec80650811355e105820d157200244634ba18156194438a870d0ad2156c6b783931aae123c2368ba0a22f107403150378d260b6238ac70d0e222ea438785690ac61c5481b849f094e2e644988463013a192281bc7150e1e1c343888ba9175615a42b190370c6218cc2318b98a06f16fc386870f17561c0c81b89bd221f05b427f82ef22071b4443687230eca04ba81bd1030b7e1c343888ba90e0640dc340884b10a61c7439188650e9e443c498911582de0372889c20d083a186a887c70f0e1a2eac381809b01322e645b484f705d21b4281bc2a5053e24c404c8b689b0f0bbc27f86810da2212c3bec86710c91c5638687151572440c6c3877d206d441e04e8930a06f40dc634477d8e1a1c4c5d3820b0e222ea415191030b7e1c0c0d2877b0efa1c7c390882b0e9a186c2a88419083a03745c288c7000e24c26c3c7030e1a1c445d491030e2a2ae41518713174e082c2df854b0c3620ac38f877b03491c5681387148f6f1fdc3db47158e1a1c445d49107170a128c389819b0e1e17648818bab06ba443c5b490ad011608e415d87150c662e6404e809f126226f4387870d17560bbc27f871117520a9442cc16f01ba1d2438cc71d0ebe04ba38acd730af615dc2ba8d031b0e36048368d89031a16e43b787730e2a1c6442c88430d56197c888c4bd08ca1122887c70d0e22)) (q (ReplayFast.packedGroup 6 0x1c3438982990ada15a41d08bf30b0e05323d4c34501b61ea4583c84f0e951e863d3800300f61e82415ca0709fe33a446380d88fdb1ea41a247a786c6005c41547a18ab60d8c1a790fe8b8f0b5c5e8429985324124389870f0e1a0d8c1b0834f002e00642e381ef02122d8c54b804511c600a401380310bbe1e762e28d2a85331c3438980bf12ba32b414c85c700061c4c386855b06c60d741a7807b00fa058c1448a97015a04b22e3c70f0e1a1c4c62085630ab60d5c1a780170032006c647880d05b213bc6518bd10d3e30da14cccad0e1a1c4c05f895d0ab60d8c1ae834f0086059c54b80ad027e04b4144807d0006006466841a18e96213c39a40e99846027c5b740c38e461fb205fc0e9017e1c4c386870f18821c0c2b685630006005c00c801b0b8e281c0b684ff05de33a43b2872310da03040d086d10e2a16fc1ea40c18e1e1c343898c410e2230fc3198635184602745b740bf81561c4c386870f18821c4461f8703017e023406180c1010602140408a97140e30bc09686750932195c14c831319ba35ac6a580ef01da415c5e8867d21fa215413987250f411c9e439879c83431c3c386871318820bbc27f836302122a5c0558711187e1c0c2b1855b06ae0d3c66d8c9f01de03b40a28c3717a213bc1698693101a08843668d0310c609fc393812d0f3a0a6413740e986c20d741ab834f034203a22e3c70f0e1a1c4c62087110b8e30fa0d0c1a100060d8c387870d0e2631043888c3f0e06158c2ad834f00f601fc048808f011a058c6118b6f0c9e281c54b84f70c660ba46258ce919b61d940778723186e21b427686930d9906861b1870f0e1a1c4c6208711187e156c1a7801702ce2a5c0d08a070b8f026c583802d0056308c01885df162618cc101c5c71af506860b580170e1e1c343898c410e2230fc3818361069e13fc1778ce90ebe1c743bc87a720e62c4c8188af50546080c1a2831716c607bc0c381a0a0631c34389800b000a2fcc4718205206141ce387870d0e26310427f816b19d21d7c38e8733002e0d841ab834f004e00bc4718031082e018c0ff820916c62bd40f781ab21ee077a818c41b02da322e3998062982b1c4c386856d0ac60d8c1b0835707ae0edc00f8021076a30dc039813b021230544718a07152e011c0778c8aa0531d7c674500f8b7e0f626bec2a50cfa35ce06e8d5790a63526401874e99ff080430d4ceb803e000a674c2ef025d32f603f8444970f1c8c0b7874f01b92b3e389870d159e16345c34acf8e261c345678bf298d71c4c38785d898c31d9c3fc47378e96213c3fe47218e421cda624c8270ecf21cc3b34bff8ad2156c03f807909112ff6089800297f31e3441fc85b107d1c5638a912497530b148124b3f8356060a580ccbd1a920d741a7828d1afa1c66135812c8e2b1c542c38bd90e2a23542c1871891ab1c4438791088e3300c4389870f0bae1c62415c01902111c6638c8ba88e2b15b42b4882b072e15dc5ec87150af6117401887130e1e15a42ad835d069e121c145812d15a224fc46a85d717512b4606f807901a1235638987110e1a2b42415c0310e2a43dc580825d012e20ac2e28ce88e2b00c4389870f11aa1c540a685d70ad215b41cc8b3f18d51c562b4856d07321c4c388870f0b62442438a4b3f8e261c3c3868bf70b822fca46ac579167d1c6638c85c58e261c3c38688d50b8a31025ecc7110e1e404a5d4cd491afa0d741a78ba8967f00c487b8b3e970f164c57a4b6d8b8234aa59fc36106ba31242b6856907421c44387870d13c231ac2e08c4317ee16346344acf8b1e2b3a583c7110e1e026c04c864e95a32b442e08c3f0cae30ba568c7110e1e1c346218657186529be388870f0c92027c32345c58b8a2c5246ac7130e1a23524f0c7130e2216c43868c3f15ea2fcc2c98c68927f352c8188d0491ab17042e38b128f071c4438780950126193a38ac36106ba42aa1bac7250e75081e09f8c9a806300c410390f70e31081e87b870d0e1e30043898bfd160e170c69541cd86ea052e8078572806300c412e814a80631c443868bff0e262ff40188ad10b1e349c386871117fe1c3c6008d370c662fe40a5871317fa00c4568820b054643dc1b0835d069e15ec2ba857703e22cfc69586c7049a027c14589e1025a05b4188907e8297060c018c70d0e222ffc3878c010e262ff4381803117b2128c20c858d02962c1c0bd8b6d0c6a355a0a5c2070b860bb40e6861b20e61e0a018c70d0e1e30043898bfd0062002446a8171041a107403187330e3a1e0c0a58b6d02f62c1c2e182ed0399052e3868031001624fc00488d50e222ffc3878c010c6a052a018c7150e1a1c445ff870f180200c431a863316da2fe40bd809f0ada0d8c1b08041007e005c03a40318e2a1c443868bff0e1e30042b6836306c229bc46a8075002e00c44f0803f09fe0bbc0bd8b6d053e2ae60b690ae80631c5487b870d0e1e30043898bfd00622ae2537d0f70e1a1c3c600871317fa29bc0bd8b070b8609746bd4a6f8e261c345fe841d041a05c438a871117fe1c3c600870316da0ba414f814b127e090c3cb87990e3a1c7c39987a70ec2017c1a28a6f220a2782537c0430e221c3c38683630262026c084864f14de051466d414b8e221c345ff84a7053e1c3c60082e90e262ff420e820d02e21c0c2ad8363069e090c3cb871d0e66) (ReplayFast.packedGroup 6 0x1c34381856d0ab613d4077812919aa1d943af880310ce20c4399861900be17841f28043080e3062074c02d083a08340b8870f0e1a0d8c2b1855b069e000c03f807909d6058c61d8a9909ea03bc094875f10ce322a04bc09701d2006c38a856d0ac631ac1ea40e98c62025c425870f0e1a1c0c2b1855b06c60d5c1a780030f0601fc03e807902c631ac4638b1513320bbc0b684ff025e1d94391886d0d9a1a4c16b84ed01d1231e1a7855b06c6058c016870f0e1a231c2e18a990b06238e387870d0e22310c2b4855b06ba0d3c245828d186604b432b80b3198d231e2c18b0090cb13fc881484b80324352415c481019d0f662b6856318d60f623d0c16f054a129c06c8d570d011e6627f82ef0da204ac436879790061d9204bc7110e1e191c324809722410a6614c8a0313a203cc4bf42998532297c0778bcc8edb094411b474b87ee0efa392c085201103066688d43058a343a04bc0c1003e025a38fc7250ed91c76386829919a103a6387870d162a2884588874b1609030606087130e1e0d841a780e9004602541db83b50afe07d438e85d91a551c762b1835706c604ec016870f0e1a1c7450485c313311c761b181090ada0d84039802d0e1e1c3438e85c311ca2d9c60c804918e91c76016870d16122bf45108b110bd603bc66c40958e261c3c04a80308bbf41f430d45c5805a1c443868bd30b1e2b0a14cc0f101da2a4a074c70f0e2219241b08357012103060108096817f33f46ba82691a8d025e2b6856307ae1c52048c25d03b900b6016870d0e2602445038097017e1c5204bc357005a158c1b1870d0e2602445038097027644043878c41000604148778bd1186e1a7c35a8d88817f440405f40978e1a1c4c0488a070e1e31043888c3f0c6618d407440958bbe171464240918e1e1c343898c4105de13fc3888c3f0f2e308c048809512ba129c38e409581221c3c386871318820bbc27f816d0e2230fc04e8b6f02561d8438f8799053102460488095015600b4389870d0ac6156c1b1834f01d6058c54b80ef186e13ac04b895d0182409c64447978e1a1c443898c3f0e1e31043198091005a15b42b183d70e2a322238ec16d054a0374463812a8123024403d91230121193e1ae834f2195024604a80ab005a1c4c386855b06c60d3c0b18a97012230dc0778c7881231c3c386871318820bbc27f816d005a1c0c2b685630122193c4ae80c10256336c3b287150e4621b480786d08c9f02443868713069e156c04a80ab06c6058c54b870f18821c4461f8563015e02b4617812d0f2e193c611843f0d6613b2327c2a5094e0bbc27f816d0e221c3c381835d069e112c3198cdb0256193c128875f0e3a0a323cbc0950e1a1c4c1a7855b01560d8c0b18a97015a02bc3888c3f094e024425e870f18820bbc27f816d0576025c611863319b604ac32782510ec2334c38f90450fd2114a048c70d0e260d3c2ad809501560d8c0b18a9706ae03b45e88091184640dc3cb40918e1a1c4c1a7855b012a02ac1b18163152e025c4ae813f0182024400f83b70e2a327a048c0910005025e3868713069e156c04a80ab06c6058c54b8569015e02b4617812d087e19cc24540918e1a1c4c1a7855b012a02ac1b18163152e03b45e8870f18820bbc27f8711187e1c0c2b4835700fa0b5c34984e10f2e308c04b809116de257431a829f094e02bc3668c2f10ca122c38ec71d0ca2212c33e47978e1e1c343898c4105de13fc0b68711187e1c0c31986cd10da1c8c3b28ce88b8f120c1408674853318d414f8242812b025438e870d0e261d7c3878c4104070bbc27f814d82da04ba04ac70d0e2605b43888c3f0e9202544ae84a7054a036204ac70d0e2602545b787110e1e0534060809d0c8e33120a6c02d01be314205fcc150005025638687110e2630fc14f870f188218d417784ff157100b6387870d0e2631043888c3f017e25740b784a7054a025441580950e1e1c343898c410e2230fc0a68b6f0c6a00b400180790f06331204ac70f0e1a1c4c6208711187e05345b786350f422a5c05f895d054a129c381835d069e02ac056812d05320a34328867d10961c743af8203140e04c404a420382de13fc67440958e1a1c443898c3f017e257415284a70e061c3c620814d16de18d405587a1152e02b4096835d069e0a6414686510cfa212c38e88650f2e0ba41ab8241005a000c3c1809519b6308c27b86cd0d260b142e3402d8e1e1c343898c410e2230fc0a68b6f0c6a00ac0168b130bbe00c438a820285331c4c38680bf12ba1e8454b80af185e02ac3878c410e2230fc0a68b6f0c6a0a642b4855b0b0a122c0458003216e281c015802d1626177c813820300611d2e0778cde829b053438687110e2630fc05f895d054a129c0b7870f188201f4625800301ba1d243a5871d0e3e1d7c39a8ce9140e00ac012802d1626238c0188205082e018a0a6c2990af605344f082990ada15a42c3839693c302fc00989e098971c3c3868713188213fc27b8a07013e308a0a6c35d18960a641ab825f035615ec0a64c4b8e1a1c4c3d08a970e2230fc05f895d054a129c0b7870f18821c0c1ae834f0c6209746478ca5015a04b414686510cfa212c38e8a6f1895323e38a870d0e221c4c61f80bf12ba0a94253816f0e1e3104055807901b2000c3a4802d0e3a312e50384ff20512fce0408120829b))) (q (q (ReplayFast.packedGroup 6 0x158c2ad836106ae0d3c16c84ef0756350c68e8cd10d36133c5178d311586161c2c181f10f9634f2561cd311a3a1c3c386856d0ab6345c20083df1586303c34c8c0c945f1c4c387836106ba0d5c1a785750b0215f42bf8d2719de34f468b8a2f207634aa517c7110e1e15cc404880f10b61fdc3dd876f0f9e063c0c583af208e0f045fd8c388f971b9451743ab8ac6156c2778357069e0b640f28d431a3a334434d84cf15fa34c450183ab0f9621044058d31186a347257ec7130e1a183c1ed901907552b0e387870d176a2eec34b8bb8945f1c340028b5d0d3e2cc245fc5e7117e011c5174a6f8ada156c2c08587080129862b6855b118e101a510cb030d322c3a501c5f30bd600b245ec9e1115a012c45e49e1808e012451649d18e261c3453c8a750bd228a24ccccd11a3a1c342b1855b1a8613bc26786e5181d231e2b6855b118d1a8e2b6855b18fe006c00b86a3118f435c41646a398fe005c64a801b1a3a231c69387130e1a15b42b4855b06c20d3c698840703ea0f943518d17072e0e2c5998be30bd22f72351c361002e0d3c0fa835d06ae161c2c18cef0d4634f2472c6791a6d238e2c18d3c91ab289c46548c786c20d741ab834f0aea15ec2bb81f119de34f463f86a39a621c342b6855b0036005c00c8d1d080e3254351880d07ca2d2c3728d42905b1c4c3868361069e183c2c081ee81bb05b415080dc8f8f1c2c10585910c351e9e10b80728f3b14bc38047838a6a121a3c0cb2116ca2d5a3bbc0e501490e7613e8239064203321cdc39b0ace0e723b2c4250a0615c230cc70b0c311d7e0bb80c502cd1d3e21680728e6f080430b47238c8a142c36e46158e1e0acc320868c8947022c224440385de1b3a1cfc53d065a15dc38042d78aa631840a842a38222000a097c17109fa04ba144c16d05d604ba074c07f08ba111a06cc2a5094e02562a9873701b1001604a8005002e03a204ac5630ada02541eb8005003e03a6387870d06ae0d3c001807b00fa0b4c5ea86b3018102561b0835721ee078404a40298eee0632005c171054a129c88d8060800b00142bc870f0e1a1c44621802d0052163c57d800b06c20d7400280978b0e0702014cce700173174387870d0e22310c01680290512002c004800715f6257c2c7874e801700a439182890e1e1c343888c43005a239404b858f15f6002c4af82a5223d025e386870f11ca05c4014872305121c44621802d0e06025c2f08619105a20cc41787b10e9a1e040748afb0016257c1528b8481d30a8c0d24097800a00a41c985871ae2326c387870d06c20d3c0748cfc805300141b880970e1e1c343888c43005a1c0c1b0834f17ee10642c684a3071a18543e28803106215e464d802911ca004410681ab0c3233f42f080e983d2100a014c0050af21c3c3868bf706c615b41b08073005200142b6855b00fe03a4001838500362982014c70f0e1a025c2b4856308c600a461240e9800a15e4016870f0e1a1c446218bf70b1a01fc240800301d232e2014c02d0e1e1c343888c430b1a0d9c2288c011ace00a484140058e1a1c3c2b6836106c6001403a88e50ad21d7c16b839e8ebf1c3438780050e22310c0168bf70b1a31a4386870f0ada0d841b1800500ea239416bc57b05ad1cee00d803a8e731cec3d887c68e2b022409040058e1a1c3c0168711188600142c68bf7036315b42b4858b072d001600282890e461c34387875f11ca05c40d888030e72018a16bc57505ad06c6386870f0ebe239400287150e460a243888c43005a1c0c3bf88310c32178416b818703622bec15181a28ebf0014144870f0e1a1c446218009000e2bec4af874f854605bc25380dd0e9e200c3bf81a48e471c3c3868711188600b41b1856d06c2152c2a4841d082a239460080730012001c01a803315f6257c58a8a0905461c7617588588e2b00141ecc56d0ad20e5a144c02d0e1e1c34105820d15f6002447240058e1e1c3400282890e390b5e2b6855b06c20d3c16b4289800a035c00783d920910016387870d17ee0d8c2ad834f02ce2a64002895f05121c5465c4289800a1c4c38885b103620a2400783d900050a26387870d0ab60d3c1b1816705122a621ecc56d06c20d8c039870f0e1a00a40138c0118d61e72002c70f0e1a156c1a7836302ce2a64389871107b216c40d8800511ca3254387870d06c20d3c02281ef16cd0a26388870d06ba0d3c03f807d17fe0a2433a88e287b31c3c386855b069e0d8c0b38a990ada326c6a98cb9027e335c03d800300420f6238ac16b0e1e1c343888c43094600b42c687030ad2156c15280af1866123c3288d730cfd0b5e20481f705ad100e0fb8b6687b3358420183e118310b5e387870d183200b45b385eb0e1e1c3460c871316ce183c0248c9c840f20c4094c8030e71017e106841d00bd03a6387870d0f4e006400b8a99040e335a04bd027012e162c387870d01d21c541ec884b0e22158c2ad82d714de006c3d38029141213ac54c88e5025230ea04bc70f0e1a03a404b8711188600b42b68569072e442c5fb471d81be257a074c0e917b21c5438787110ada158c1eb82d70e1e1c341b185630ab60d5c1a7801f076e0084169816502762f5438e8a0881d31c541b0835701d20f3c46a81de85af1924890864681d31c343878715006a239401b8a09005e43540744129805a107410681710e1e) (ReplayFast.packedGroup 6 0xd8c2ad810f02ce2e6c5ce88c30b1a00245be47cb87b21f2a34dc7110e1a158c2ad80c109da2f145e08b730d3619546c6460f8e1e1c341ab834f05aa0b4c27386b0891315d4389870d0cae183c6ad8d051aea0f6c56444378ad2156c21b88e5091110de00284370afa2ac4021834f06c207dc2ad856d081215dc388870f0e1a0d8c33a82610502059c45d8a2b15de1acc57487130e221c3c3868b4516962d1c5a48b270d32357c6bc858d15f12bbe002857d0aee156c2b6804308120d8c1a7870d0e2219d41408167117640041168d37162e2ba668b83e9162128ae5af8cf49177010c38987110e1a0d8c2b6836116822d545ad8b571456179c0238d7111762cb42c6807500122cda552cae916de356221bc4371a7929be5378b3b154a163454e4ac98e261c445aa8b5706f6163c833482d95de163456444378ad2156c243800500860d841a781ef105a2ac449f865704c2156c2b680050086102435187130e221c3c3868b4116aa2d6c5ac8b570bce34046ac8d69031e0f843ba8d630fee0efc3f184bd086e112c31986471b012ac667881e91a6120b6472882c927f348c2338d1691cb1a8c80a47cb8e221f2c49f482d800a010c41683db0ad2156c243870f0e1a0d741a7829111ca1ac487d84bd101a33d48308cfa91cb2cac1a788e506ae0b640438235049a0d840028043118e15d438987110e1e0d740e08b710bb22ddc57f8b9b173e2e7455885c30b1e35ba5bfc3630ada0d84019807296ef33c41368cac96e31c4c387836106ae077c0ee83cf0bad2ba61f283e91a9d230e461804514851f2e38887cb20c62ba25b7c3e11ac52cce42d87bb06ed24fe3e58bed0b1e2b1a38cc583069e0d7414585790afe0e04240810f127e2ad438c4b1f8b6640b258ad06f031d2be6838818e8d371c3c3868af90d362f1434b8bc2962335a42348cc095fb21044104af98e1e1c3457e8bbe959f1aac38bc71710b92a8e388870d0ad2156c5674a6f8e261c44551493f9a1235e455a87819a9a099c66541978e261c343c08b40800b1c3c3868357069e00143598c95032e00c4169419795f2161469e85871a2e1604698857b1a4e1c3438786b10d661a8c2b4855b09ce04542728a6f1a46121c02e8467032e24fa57cc70d0e1e1acc1b0834f06ba0d5c677880d05a20eaa567c64f091219d249fc6a30e2201740c98b33127e179c5c58655181124fe3898711185619545cd48e591ca35442358cb091cb119c2368cb48f971c4c57c469d8cae35d21d5c70d0e1e1ac435986a306ae0d3c16981170005043e58f8ca7127e09ac67940bf959e02fa002c361069e0eac34e8c95000a161c0f8810e800b0014018c07d158500b656787130e2200b434c86a1179e164c5d7402d8e261c4438787ca800b0d841a7835d06ae00146a18d310b721c443868d0d005a19d4130864f16120304812402d97fe2b0a002cd171a62350c38987110e1e1c342b6856906c20d5c69e86e5005a00142bd8d270c2634ac2eb85d9079e0e5c0ee838b159e05ec5fa864911c900166988d431a7a1b9468b870d06c20d741ab834f03e233bc58a8b71162209841488083000a00c4691846716dd00c622483b300612c46096826d195a020c5884b718d4615a42ad8465090e123c0458b1104c2032c32f805d108a0f6c5b64b1186ae0d3c11c8b1105b12dbe0168b5b0cbe17ac4228b6d8f820dea57ccae720c62faa567c7110e1a00b45678af90b222fd25afcca708d233ea596c7130e222cb259dc58f0b222cea551cb5f1546164c59c4b6589c6112238cc7191ae92d76040815301a92cce388870d005a30c42c78aec965b2d5c550858f16a92cae03e8238961f280c389870d176e17a45dd410f8d460fdc1df805d021e000a018c6a316660efa002c02d000a1c4c38785d716da00c2555c7130e221c345938b31165a2cac58c86550bce360a34ec3ab0d4616042be857f192a0ff41df8aab161e1a745614aab87fa1a8c1df8aab16671a740014aab86ae0d3c16c857d1a7a0d841ae858119de15d46938d0d051603041348aaa9643413c21e4ab58e261c4455a8ba316fe163c5c04aab8b0215d435187130e220d841ae8b7716f2163c2c68aab16e2000c0e3810f0012015a58fc93f04d209b46574ab58e261c445598ab50b1a2ab2589d04b03190eae388870d0ada15a41d58c951a8634745898d31163e15ec2c3858514de349c68b8d3d07be1b940168c170b1a0e5c5f14b1f9a623474351856d0ab60d841ae8357069e33bc0f88b210b06345c20083df160a2c7c656871306c20d741ab834f1a1a193c133812d171a2c6a590cd310d4634f43728b15163f021c0014b159a7a0d841a7835d06ae33bc5d08d0c962716042be857f161e2c460438ac2961f34f41b0834f06ba0d5c5878cee901315cc83c8808961f350c16a8d0d051609a4584812d1a2e34f438785690ab632b4247846d16e61a645cf4ad995ae2b642c68ac495f31c443868acf15f117e637285f89613020456146578e221c3432b47199ae232e46a386e50e311e0660585e9180d195e3c086570caa194c58f46578e1a1c443c0812d0cae2d6a582c15300b9207e42d881e817f0d741a7828b017e04b2580cb7716f2163c5554ae98b1a2ba257ecc270d3230a2561c6a3000520464088572945f196435547cb987a2bcc2c98bf08d371a9434f80048757)) (q (ReplayFast.packedGroup 6 0x1c343ce46e18e1e1c8a36fc71121711b760bc87a68db705e43a746ab85e6437202fc17100bd1a8e38591128d4305d4877469d8e1e429a348c2af215901de0bc807680e305e4038407582f201d2039c17900e504ee0ba813a82cf05cc0b3416382e6058a316c7130c5918ae389862a8c531c4c31446278e26189a347c70f0dc11a3638886908d171c3438046578e221a3a327c7110d19183e388868a82c305cc0b0416582e605922fcc70d0dfd178e38686fc8b8b1c3c36f456d8e1e1b722b4c70f0db5156e17f90c2886f213c3bd440b8d761ada202c3450aa640fc3d743d98262048a1d5c7a506890d8e1a287b10f5d0d8600b806500790d76040815321f10d5e2b99025101e202c3fb88410fc62174517843c869f16f42da8fae83f316cc7ea41f3803a2c120d8c573200e20820cbc40b0ab210120cac1f3069607e2096c3c32055043e2dc85f8821321cc3c340c787d24182060c6ab10c21f3a05fc5b90dca2b3a018d00d0f1900b63fb872e801311b41bd400586c20d741ab834f0d4600140218009006200b42bf85870b0607dc096828b021e000c04483ab15620b4c0608b18805b0024351802d0112000a016c357069e00c41d582d50ab615b40028043017e1604204802d032a064c2c280c1018e2aaa05fc031000a010c2b6855b06c20d5c1a781ef07560b5409680bf0c9e102455886570e1e1c345938b4b16922c6c34c87811a1102fe01883ab025a0d5c1a782d50012001402185690ab615f405f88c7091e0424060808916c904b60048085158504261a7835d05161c442b4855b021e123c0968b730ca62de2063cb0f1a6100b6016857b1a4e00b42f185870ab615b400280430b02102432b8436805b0024002804306c20d741a781ef005a031c1d581090afe15e42c1871915620a2c34e4109800a06c4558855b0ada010c2048361069e07bc00486a30e261c3c386835d06ae0b54084885f154a2d2c5a48b45164e065c34c85771b1a0a2c421410986ae0d3c16a800503622ac42ad856d008610241b081ef01821a8459340c7805a031c2bc8d26818f00b4004800500861a8c387870d0ada156c1ec84090212217c06384e50d61031e2ad856d000a010c204870d06c20d3c0f78ab1154a2d2c3878b490e262d140cb8577018e34f20cbc36319f9031e2ad856d000a010c2048711168e1c0c1ae834f0ca2210c41681970522183c5a080ab045a031c58b87a1123d042600283d91562156c2b68043081200240458361069e07bc387870d06ae1714406810905b215dc11c82610d422d2c5a48b270c1e1a646c646a1800a195e68b83e91a61183e387870d16962d2459381970d32342458a8d5e8b8b00242e2906d19e1171600283d9154a2ac42ad856d008610241b0834f03de04242bb8d31133234f21ecc02d036315d4693402d805a238c1b0834f000a010c0f7802d017e2ac40d8893e817f15f469e402d86c20d3c002804303de0d743288031051600b42bf8ab1127e0e0432b402d8ede19441a7835d00620a2c2c58361000a010c0f780090d46156c2c488c70c1e203401680c116ca138c1de812502460f643af8b7f017e24fc3e5801518ad00b600280430b1619442c488c7101a00c4307834f06ba0a2c38885c507b22ad43508d430caa00b42c88bb08edf19441a7835d00620a2c00487130e221c3c3868357010a022408782d30d66030458045e38b0e15ec1ec45c78cf2197221bc713118610dc2c9858f17b910de3898711182216445ef4363800a2a94004906d0e221c342c48d531ae235e46b085e30d2e0ec43e4885b0f761dbc1bd904108ca098433a41098ab615b4002804308120d8c08480090e221c342c483d9127e35c421b8cd713a204fc2e38cb890bf138c1df4843963620b6388870d169619545a3480d80121c3c38684e10d611f2e38987110e1e2ad40c482690caa2bdc578882d0d2e353234dc37b0ac719743df84899046210a064c82310bd0026002804306c20d3c004857f0b0e160c0fb80c908ca2ac434d80090b06161c1ae834f0516239414841978e221c345a58653168d032600280430012161c1a783610afe07dc2c186a30e1e1c342b4855b06ae2ac40018489032e0e0c24580c911ca020416986b301822aaa0cbc0050b0e15fc5588043069e0d840fb8579032e22ea244c3630ab60d3c0b2808102cd065e00280430b0e0d3c1b0857f03ee1c345588b5b0e222d5c3898b550b0615e43878a6106fe2cdc2c68cfd1ae235d43728d790d62139c4064009801216142448361001216041a78005008607d42b4855b0b0a121c2b68409032e158c0ca8d3114060fa432b8d5a8ac7156c2b68005008600242c084090ad216142438361069e07d40cb857b0f9610da0cbc5850b0215ec38987110e1a301c6058c09032e360c6b886550b1e2e2c0ca8ad4886f354c1f48d7080131c3c3868357069e10dc00486b30d620b4c08b8ac28013002421b8aa316120d5c1a7843705aa0014004857d1562010c1b081f70ab615b420486a30ac603042768b27077e2a9249fc71114dd230e389871115b1002621b8005008615a42ad836106ba0d3c243828b001207dc558869b8cae34f2004c009091324fc69e40098e1a1c3c21b80050086231c30786b306c20d3c0f7857506ba0a2c2b4855b090e1224693869b0f96071c584834f06ba0a2c02187130e22) (ReplayFast.packedGroup 6 0x33760d58cdb83020be40c14bd18a722f42657c679195e166a66cc4e10891335e1f283b099ab0aa46684cd3864a032c29b81668e530ec4394805099a3085417982dc999705e40bb81ab0019331e0ba817700fa4262662cabf08c53306234905e997305e40bb800c996b17642ed82fd0a1e15b2109c4210c0a084c3164cb186ee32be3e08816995b17742ec84270c59189e2158626994f14dc0b04ca5817a0dec3a2c7450f8514ce254853306c9328e27083bc993f0c84298811502c532762de84cf0761326e3348ad8992b19ac56c4c8f895a195a645c085090611123d1c2b70f45322614f86350cf9321629a83270ce2178a25cc4ab097203422cfc59f0c5d320e09c80a098ff12ec3464b6f8a0614242234005800a2dba09bc005026d2ae60028ab8909f00144274765800a1d922b8c00521bd0d96002857085bb00141b242db85b60d1c16e4c799f020f3c70e4a43827e09ac5214c75878231ae1ed83ba98d330fc5484b3181de273a433cb2f16621a5c594483ba0a620ea2e6c59910ce1732630c19b03053176294831b21cd287e18d86ec91d725a405788ea943b277c53680ed1765258e4b18a1f01e2287262bc7210ec531460cd859a989711b41368028988712141454c3f979603b45004c3d899610ea61dd0c70e1d06c60d8810e987340b43c88226986f04c403d80a6986b007c02e4c31827e03f485e80bc9857412c820402d805a0142614ca55147202c44814a5f8d2e297a613c5b716d130661f08b32839b194c0e64c1784d6204a60ac6510dd530460d58012981f05ec0ef4c0d84d22c52604c1ab0301206638d88189683066c5a04c0797c6185a600c85b06f52ffe3e0837697f707a40c54bf78efa1c0a5fac07d046d2fb6264843c8e6f099c81246c384021cdc4138831106621c41b188010d861bb2599c3ad16661f225f1c84d10f12f7e39a8bd9960e44525eacb870689046608c800297a7006c1e783ba97a3183434542ad855a195a5e7c1710e261c3c3908b0700c20cf488a4bcd82760bec0524bc58a1a0bd409d4bc38a0213ba5e0c07d21392eee17f81e09557184c55585cc977302142224bb789ca02242234bb18dc617d25d7c6790b2d08461088076974719dc32e40318062089a5d0ccb9196e0d925cfce17002e39925cec77d21a12e6e0248060971b09a40c64b8b84da06325c2c465089611125c0c4e5011211225bfc261031d219e0e4886696ef09ac1154b7182c601725b7c2f9041e0d925b2c6b90d6614145744b5f990632041b24b5b87d61f5c30c4b578cf2166a5aac4510c792d1e13482268c7319e431c424984920b225a2c2190c552d0611d8182967709a4537c18d033629ba59bc1830c96066c33b818d0cba2cb6244877294df29bc0c14b2b8912197a593c6c709e610124e8c46b13a12c5e2338378962343043764b0f849e08d2584c07b1dfd2c1603d8f00960311941bd4aff811608e257bc4bd0892119449f4af18d6e1acc19386fc95df1ae435882f70d1d2ba617e868e95b30ab43274293811608da147c29306920a3a567c26b20492b2603f845b088d2b0e21584b1072d2ae626984db0ae12ad603f844695631adc34783470d152aae40d8806954b01fc2244aa387c22db2537c23b044d298616883d8945f425421d4a2b8d76172a501c6130b3104de08e8175026e15c22d8c64f0b61274613680bc9333052c49fc3df06f523f6136818e91cb1dac1a247ff8ffe2112471c14b06f1231e1e18b68918712f421e45938cba164c0c648bf87160de245dc0df002521ce12e8b3e90cf066c0c048658cf218ea430c7ff0ae5217e1f083ad202e0dea42ec37910b7416c21c48578976195a164c2c9046d213e165884e84ab09548504075885201d2427c2cf06c9210e25d80a4908309640c24839864a059a41ac38706f120be11d864a905b119c2358ea4904712f41ec482184c243ea40ec2010fd9205621c9043044d204e3a0883f0cb9203e2288438901b200443d480b84d608ac15d87ce900b1e2437f480385a2021c11b47ffa0a610e23fed04f0fc51fee00e87f98102000a3fbd095075d0f6600c807b07b11fce113873d01751fa604182388fc7132c21e47d987c20dea3e9c6170fa3213438947cf8cbe10f437184bd0d711f2e0b690c48f8f17cc45f40d982de03623e2c16d10c91eee1738ab88f631c1c6c347af8e1235f2386c16d20fd0e7e386839e8f3305b43cc47ad91fa434a3d5c16d21191e9e010885e81bb128406e47378e161cda1cec0830739100e38384028f4b1c2c67f47118e2243b23d1c71121691a0638486808cff1c2433f412b82da04aa375c7050dd51bb638286ec8dd31c14374467d8e1219f2365c7070d95018e0b880628c371c2c30d40db82de036a366c7070d991b4638386d08d931c1c36446cf8e0e1b3a30bc70b0c2d1e8640187c48ed7200c3b547958f461e523adc7a30eb51d163d187448eb31fdc3ac47438fee1d0a3cfc82f0fb11e7641787d28f1320bc3c44787909e1fca3c0c84f0fd11dee427879e8edf219c3e8475f904620e23abc8230ead1d3e420881c8e5f216c40a472390ae20d238cc857102515ce40785728aa720142a947138ffe154a387c7fd0aa51c0e3fd85528e031fe42a943458f5a0d1237fc7ab0689053e0b5814e80c305c4030415182d605420fcc5b903f1106620c87c68dfb)))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c4e48933177e2dd438384ff05de02cc24d8523052e0c4c65d86bd19861a0c3178bc7041a107420243358d2615741a685e30ca217e42b283550b8a05cc0b481770986133426383350d822cc438386bf01de219c6148a5509361c3c3c3846e8d7f05cc0ba896b135e271c0568297093611bc3fa875101b50cd60b981750d7d09c634a856506aa1a4c2e2817302ea09c419a86bf81e603c434f897c866b1a4c2ae834d0bc619442fc817902ea273419a86bf10ce03bc44a841d0826272c30089c28d7f1b0425382a50aca0d5434985c516621c1c26384c302f205a40ba856f06be2884400858b10a618bc33e86bf080a38740778895041a272a70ec17902e6229c1068a58866b15941aa86930b8a2cc4360855d069a17e42f085e30ca2387419a49cd82e605d452d80ef13992cc60b98175166138760bc817510ce03bc18b8895133a107430189ca90cf05e40b988a7083a104c52c860114a11b060b9817502ee23b40778902866b0cc41978335098e130c0b9816902ea15bc1af84a7144220042c58853106218bc33e86bd0c2e296407789ca84e31a4c2ae834d0d2a17e42f085e30ca215941aa85c502f205cc0b4856f06be05dc138862f1c3a219c52b88c9179624cc5e48bc70e0e0bbc15284a7041a1074360875106c6050406d486782f205cc0b482bf058630ec0768a8f152222b44338a8c9c3b05e40b4817502ee272450089ff113a23cc4fe82bf0586219e38382a5094e083420e83630d832154419867d0d7a185a138c6930aba0d3434a85e30ca217e42b283550b8a05cc0ba858b10ce0b1415f82c30d8209c44cdc9ff01da2a3a138cc3b0ca205e40b481750e120a94253867f1092214442a8727109a0d8c70e8a211cfe03b42938523028622744f389f504e207fc3068671133539fe2f0817902e622b424881ff151a180c5164e1d8bc205e40b98e1d01da22b42488413151a18045394e1d8bc205e40ba889d0922104c4fe860113cd1b062b283550d2617140b981751aaa28043608d289aab03b427f8a90987705cc0ba8177121a03b44794a218e120a942538c3b0cfd219e2f0817902e605a40ba817714ae23245e589c912662f2438384ff054a129c33f885110a621342488bc70c022ed4293841310011a562b283550d2617140bc817302ea15bc1af817705321c146c48c9d14ae23245e589c9126614a427f8e1d0d2a0814106820903fe28845e38abd10ce2d1431785ab0b5a18145e48bad176a129c20d8047179d1a560ba89c90aca0d5434985c5179613fc177817314ae14a418d8177126605e4464870502d215bc1af8e7f068a0d8c43e88550dde19447528bc70c5e162c34a8bc90b522eb420d84a508091a560ba89c90aca0d5434985c5179613fc34a817314ae14a40bb893302f2232438281690ca6129c5df88010d02106c20986bd175a07345da837d1aa93a960b48363106605dc4998179119215ac1ad841d092210142c584a70cae2f2273fc17314ae14a418d8177126605e446487050ad60d6c0b482a1052e0a9414e8abd16ea2f245b58e65178e107473f86571af619443358bbd0dde2efc24a880c9cff162c2d78619175a20c425288009ccb15bc1af85ab0c5d38762b283550d2617140b981750532362464e89c917960bbc52b8529063605e446487050ade0d7c2f0862b178e17a4106841d10ce05dc4998179119205cc52b816906be0d340f881f5008623945ba8191157a0a846c6c0610dff1c8437f48e5815a0a5c47281509b1305cc0ba86a50d3231a264ec17302ea1a5c598cb3114b903062dd82c5099e327437280c09a2f0cac3048d1703ed0b1e04382c7046d361e0b7816b08d202da471c38b11c5127e24f86330cf9360e283813a9b0315d43454d7d819614dc0b14d7b8566190c346472987ca07a43944d79827e02d26bac3bd083e0efa2fec6d30d6d10862fe84210c5935ce29e85e299ab11444324b6f863a061466a81828a67107c5b784490a66111a6b8c5b3100d35be8058afd219d35ae15d90549ad341ac3ee4c4386b605cc1a68177019a310c0674d67849e060a6b1c2bb045130be0bc8177001d17962f685e5185d3586235904498ef11a4133904496bf05e40b9805690570d6c1aa835f069a2d7c2718c768ebb05cc0bb8085105504ae095814f0ece1d726afc2ef0d99356e2b5855d0b0a161c2474c5f8716317a6acc24d0305355e266843c8dbb0034009842d0db932ce67b826d1965354e15381829aa30fa483a4491841a107430c41a1854a129c06d81a100c1123624885570919353e022831702a13536152867c82cf14f40b34d4b8116352c11c8d47a12e0c840b2847d1a8d352e045832519a605946a3c5310891350e266843a9a7b075c0e882dc9a6f073c0ea82dc9a630bf43704d2b812600fa693c01f07ee0eea691cce70c5a10bc0084d1d84ba060a68bc5850d15343e1fe83ba9a1b12b43074d0997a63e42682c4690871108e211852d0811046e098811a904b15ec7c7403d879e076401e402d805a2092158cd050562060a682c00d0db63042681c5690d1e1554282868b0d7133ee67d8d0307ca0fa47f14d039fce0f847f24d01865a14f40b24cff8a0a171267ec25302f933ee7428e7f07be3a0267ac52f0d5e178a679cbf70d9933c61298ce8907710ec41d886499d306dc0c14ce7885618b266fc2fd1959) (ReplayFast.packedGroup 6 0x129c33e84f3139e1a3c3188d4d0cda19bc42489c7135e1d9c0598d4e943f102c084851d01de1b042ae817506aa15941af834d0c121a2c328880d139a129c33e84f3139e1a3c3188d4d0cda345c3378849138e010c4d787670166054233ec1090d82129c152817902ea03bc44a841d041a1c2c205851d02d20d542b2835f14421014400858f10a6260c33e86310d1e2cc44cb82e9181e26aa406c55d069a1a2c0bc817501de225420e820d0e161474360835b02e605a41aa856506be05dc3328663135e034c4e380ad052e32ec24d8cbf0c262e84341868f19862c9c598440b82ea0424077817306360c5c1898299133a27fc4d74109821215bc1af840b178e18ae31585750c5d1b162948a1e881705dc084893308162f2425382a502f22324106880c828b05140a081a0829308341a281291a92017c09f80da81b3083425382a505de03640a481430f51036617784ff083a083425382a5080a050406c440b8d8a04240bb893302ea27240bc88c902e6295c138856b06b605a41aa8565177e102c1508297053a2af45ba8b6b1cca19945e38299083a14a4614868f0c9e1e8c61f8651175a13fc2528c5c985305dc4998175139205cc52b81690c62190c3208bbd187e13e42508cf28d8b04240b981750ade0d7c3858705178e0a642e1c5fb0c55102e0848bd1177e102c0bb893302ea27240b98a5704e215ac1ad8169068a43443f68d490efa10dc2e18abd01ba2ef4362868d0b1606922e1c10917a22efc2058179119209c473285c3083a2f1a5e8c17314ae05d418d8313053219945ba4bbf82ea04244e4817314ae0d542b282e705de2dac5df8c3e8b8705dc4998175139205cc52b856b02d20d148688d490efa2a3c5d687a30d8a2ef427c84a10b861012547cd49094a4452362c6310c7e30fc27f86cc881705e44648209041a2af47328bc6821309c40bc817302d205d461d810901da0b8c456840b0a8215342a384a1093612942538a7d1506299c54787f50cc60a6442889e106c608241068a170d8a2a324f0c56b02e60a8414e8a17146e190c3d148518ad60d6c0b9887d10de1bac328864f0c6218fc42846638ad615741ad834d0cc62d123fac17302ea0c241878a45093f199414c440b82e604240768179115a0b8c61d81750816285c10482a1093e0a643fa8a8d101b107488e47f582f205cc45681690ade0d7c3158601101a29cc02d8a2d082627841858c471b19127e61d82a102f205cc07688ad05c605a4382830f093d102e0b9810901da05e44568c3b04e205a40ba83550aca102c3fa832f052e0a9414e8a45151e28dc7328a8d083a199414c86e70ca219ac54185210dd621ec4008d55177f190434746e782e605d40768665053205e4456841d05c615ac1ad81690c2a195c56c8d5515221ad42c586311b161b34435886d109a200437384908ccb15ac2ae835b069a19945a2cd810cad1fd608480ed02e605d43fa830b06120c3c5168a4513fe0a62500c35f069a07c24ffc55d069a1824337868a901b15bc1af86030c551fd608480ed081605e40b988ad04e205a40ba83550ade15941af87f503fe08345168a8d0c561b142f086050c06299c53982990d72106c29285c50dda355440648518d9a2a423fac169021203b420582e30fda2c1c88a8c3a8d8b15bc1af85ad0c5d102e0b9870b0e122a347328a8e821305d41aa856502ee102c500868f02121a56320863f0151127e1048bd4821315941aa817508162804347863102e625dc1868179113a30ec2b7835f13fe0a94253849f0c5e27f4106841d0d2a042417082df132a26b4362898d0b1e1a0442886e98e42018a362c35506be303a084c17502f2227410684a7054a1c24318817312ee15740b4834d06c60eac42a81091a9a194434586c5008a011c4d28bd113cd1b162f0817503d618244d2469582ea102c500856506aa19fe35c85c4893f15941aa85c50d7211be2ae834d0aee3602205c17302ea25dc1868c3b05ca11bc4ff82a5094e102c24f45c38286036a24fc70702ea05e444e817312ee09c42ae81690ade0d7c1a68d7f093e178c14c85290b86162c31789fd041a184c58845c382e605d44bb85290e0e05e444e81690b8627f4106841d06c6101442a86c50d01170e0b9817512ee14a43838179113a05a42b7835f0c561784376887710f621f486383630d0207fc36289a51002181420989e6893f1c1c0ba8179113a09c40b981690ade194424f858b0cfe212442a887106c608140ff820d132a26944fe8b450c0617843748298893f19441388d7f0e0e05d40bc889d0ad605cc0b4856f0aca0d7c3178d7713fa184c106858f0b860d8c4c6899510fa2154374867d093e322414c863113de26b43488463011608e433884a288df0b9438386bb02e605d44bb830d02f2227461d82710ad60d6c0b4856f06be11bc35a82991afe1a5431786570d1a35dc4fe86510c62184c10686e910ea21f43be83630d9a0a7427b89ad0d7f190c4f7469584e2131e639817902ee30bc2d7800c88df1aec2ae834d08de1adc2f1446f82e605d44bb8c3b02ee199433189b701a60cd60568caa84e315740b98175069a05dc34986950bc609c4332866301a60cd42378c3b098e03b44fa89b7016632aa263c17302ee034c5228a83016232aa237c17302ee034c2b283550d2617140bc816902ea15bc1af8a571192)) (q (ReplayFast.packedGroup 6 0x23240848a93135e03645e385d317660b9c3b1812e81b31c1c0bc88c902ee24cc0b98a57101a04242df856b06b605a406c841d13361a342c586a310622c9e094806295270b9c08485d10baa2f1c5d984fd15261d8c0a64a9382f2232420e820d021216fc2ae856f0e421e74426805f078a185c02183e5074617842038bb485cf042419b833905d60b9c1778b0316d62f2c2e88bc702f2232420e8177126604242df856b00c6447409484a1094e20c45de899b0c36162c6bd4a8d8da2105c5fb45df841a10742ef4a5f82ea05e444e89c9101a0424102820d132a17444fe4a1f8aba0d342f1c5f90afa178a4e2c5cf19391f4620e87d10d451dbe20b87030ede0f1234ac80d14be04242fe86310b7e05cc0ba8177138a0a6434a817302ea25ac18d851d02f222542b5835b02ee2cc464e84f30d92218c4358871109a1bac37686510bc2195c2c586a3143e272a52fc1090bfa18c440685bf0ad60d6c0bc817302ea05dc07880f31122271414c86a50a360c3c52e897d05ca1b2c431886b10e2213437586ed0ca2178432b858b0d46287c4bc4a5d82ee05d434a424182e605d440681090bfa271414c8977061a30ec3188169057e36241628641135a0a7486890bb048127f60b9817513fa03b45464a2182e605d4406855d069a178c510829894a705cc0ba898d01da285a51ac9cf144315ac1ad865702f205dc084861d143f16ac2d4801518e631c43728c6c939f15bc1af8683138f15f431649c58aba0d3433085e2933720344cd8bc8935f20340b9817518d1266e0b98175133526ae406817302ea2dd451c80ef135d267600d83bc91af1ae4424c55d069a16142c0868a907b1c8c41e480d82e605d408f8cce8fa705e40b98a7311ae01145a1473587fa0efa370c20d0c2d1b36106841d0fa51b1e0458aff089209fc6ad467d8dca197a337c01b079e0ef2315c25117e9182604582930dc2111a084c17302ea047c0848cce8b3f315c031440b83760602174c467181909c6138869f0d322a4a138ca5f14ad04262b5835b02f205cc0b4817506aa15940bb827102120ba407980f111ce224431589790e16083420e840b0b3e178430482990d720c3c2e286ed12fa21d443c887109e60b943be884d0e021b3430c84a70c62162c346897a8c13167c0ba810905d203cc0b980f10c5625e40ba817902e6224420e820d02ee239c2b5835b0aea15fc2c0857d0c12181c32b896500b625c44bd80491942325c64c8c8d0b1a163c62581a08b3f05cc0ba810905d203cc078862b12f205dc473855d069a167c345866d0aee19bc069897512d202c465f8cbb0c2632da2cfc59f0c62102c0ba810905d203cc0bc817301e222443158979083a0834385817711ce09c40b483550aca0a6435c830f0b8a35fc6c2897d0c2613cc17286cd1aee21b4437857b0af220041b18d071aba126c25282a1052e00a22cfc40b02ea042417480f302f205cc07888910c5625e420e820d0e1605dc47382710ad60d6c1aa85650d1e167c4be86b7053213cc1728d7f1b0a0c3c309867d1aee129c2bb864f12f519f60b9817702ea239c2b581690e0210144388297054a1bac4b4897b0ca22b622cfc56506aa1a3c2ae834d086f1adc2fc440b82120ba4079817502e603c42ae834d0a2e146c4ba82990c5e05d408482e901e203cc0b9851912e2146c303829885d305e40b9856f06be102c45382e9083a106c52c859f14990ba608486c105d22734253816902e605d4205896b09ea10dc33e82990a361b1a386c67f0aa519f60b9840b086e042436082e9139a129c0ba896b09ea05a433e86c78aa60a9433fc751222919f608481730816145c28c8a5514a2190e303855d069a18be336868a898f15dc34542e9886e05cc205810902ea19f417484c70a2e146c52a8663053110de0b9840b02ea15bc1af870b0e0a296414c846f0c5d0ba60b9840b02ea25ac08486c10ad60d6c250849b094a294c52a8a4d0cc60a643218e1d086e195c3468d7b0cd618fc51a8a3916620ba414e83150e1910de3218e1d02e6296433e8179114e0d7c1a6858b0b5e283415080630e6a04a421b8831034618640c385e10bd207c451246438ade0d7c321467d82e605e4453856f06be107420d8a59149a190e2d4862e898f04240b98175081625ac27a81691002154c4368751021205cc0ba840b12d613d436082710ad60d6c26386310b871a342bb864e898f05cc0ba896b06aa15946af8a5d0d1e190451a829d2229102e2e1856506aa19fc321817902ea042407788950c56272c20e820d02e6170c14c870508161474360827102d22cc435a84f31afe36143098d77098e273415284a7080a200436388530d01190e0bc8175021203bc44a862b1396107410681730b860a64382840b0a3a1b04138856b06b605a41aa85650bc21bb443c887b109a18642c586b90b8a2cc42798801094e2734346863110ea1df443d816902ea13cc366880105d212844d58643138918ae2b7835f0c55170e0ba810901de15bc1af867d0b86272a33ec175021203bc36082710ad615741ad8173069a05dc50f867d101a27343328663135e034c0568cc90de22d12406c17902ea03bc44a899d008a05d42b5817902e615bc2ba857f0c0e016c64c858d072e26fa33ec10901de05d450f899d081605e444a851d0d8215741aa8565069a1a2c4068651139a) (ReplayFast.packedGroup 6 0x5dc4798179113a05a41aa856503421a4c15f856d143e0a64382824104e106860a2812f02ea03644e4817312ee0c340bc889d021215ac1ad816900c204a416181a11336193c14e86150bfa26b462782df068906860ba817901b22274097817312ee05dc479856b0aba0d6c1a681a1015602b405789b713ea0a3414886c709150b0e0ba817901b2227409780610e6221c409489c902e625dc186817711e6203432882c31336068405680af028626dc4fa86eb0ce20a62161c14502ea03644e4817312ee0c340b4829d05860d1416f89ad0cc20532161c175101a05cc382866105310a760bb817501b223cc14b829d136e26b4332814c828b04bc0ba80d9139220340b98977061a05e444e81450a7e072c161829905c6018439882e710e23052173c1cb02ea03644e489af05ca1c1c0b98977061a05dc47981090b7e15ac1ad81690e6604a43be83450d960a94318864f13350b8e0b9817501b225dc0bc889d06be0d340218045134a07d406c817502e625dc0bc889d008e279c02289a5101a0b0c14c81cb025e272408485bf0bc218143628c0713f90b0e0ba817301b225dc0bc889d0aba0d3417189e7058601144d2860d1402235c2fc42c381b205d44d7814502e614fc4e482e50e0e04bc4bb830d02ee23cc0bc889d02d20b0a171c17501b226bc0a281730a7e27241728707025e25dc186817711e605e444e8169008e0b0e47289b70cca09c64cd82a51b1905164d7814503971a4c2ae834d02e605d440689af01b2272434c85e3053105160ba80d913920b94383812f02e625dc186817711e6203408485bf0ad60d6c0b486cf10c621b4437887106c60a5c152829d136e266c4d68665053214a437588010ca2128435f864e825f05d406c89c902e625dc186817711e605e444e880d021216fc0b4835f0a9e152420b841d082628744fe89e70ba6173c4d78997025e1b3c437836305420a944c6899b0b561082097c80d0aba05cc0ba834d0d261a64076c2990c0217e206cc80d021216fc0b980d9187603b40978271028a0cbc16187f51336129c0e589af1aaa100c5ec88688397203406c8c3b01da04bc13881450fea266c253817302ea0c3c14c830b145a0c245228179115a0b8c08485bf0aba05a42b782e713fa10740e589630baa29b427e8437106204a43ea880100c20f141f18043074629cc3068406886f05e40b988ad083a0d7c1a6861b0dc2163c2f08a17032207c20e5c41d03962c9c3c242e782f205d42e785d1008231f2138c17902e6203406c80ed021205d4385870713fa2a442e785d100823112097c17902e6203406c80ed115a04242ae8175069a08140ff820d12c628b44fe85d1025e180c21b412f82f205cc40680d901da22b410689fd021205d410289630ba629b42e88d55135e0b8c2df8271080621b43cb812e828b05cc40680d901da0b8c61d816902ea0d542b281450a82151c24d84a1094e12945418a7d1336299c33189e105320d8c42886931b1218fc2b6414582e6203406c80ed187604242df8175028a0a5c152829d148a266c51b8665053205344d78d550d6a3624201886d10c621c41738521150619ac51086e713f90b9e0bc8173101a036407688ad02d2200420e86eb13fa1944510414d86aa159432081498d7215b20a2c80d01b20b8c61d816917a90366406810902f205cc0b4817506be05dc52b893311920b9c0a6854d0ec2266c38484a701b217f450f8299063605245e386810b1605142108bb4828b05a4406817314ae05e4464817712661d844cd8709094e15341738175021203642fe8a1f05320c6c0a48bc70a5205342df8413008e36341028b030ba226bc27f880110da1b4206cc17712661d844cd84a70e1215341738179119205cc52b880d02d203645e3820d083a05140a440d982e6295c406855d02ea15bc1af834d01b20c6c18b82991652180c263862c81b305dc49987611336129c384854d029a0b9c0bc88c9021216fc0b481750ade0d7c340858b0c5a1e741b180d910de321c02085cf135e1ec627f86d08f3b05dc49987611336129c384814d05ce05e4464817314ae203408485bf02d205d410281ff16062ca454985d30c0626bc5d9829909fe1b4420b852917ed1a0638485bf0f621a045e588550ba20d8c1028b028ec315340a682e702f223240bb880d021216fc2b5835b02d22f443b08c4d0d1a162c2ef8bc70e2216a400a8c6e8ec320345e8854d029a0b9c0bc88c902ee24cc0b98a57021216fc0b481750bfa287c14c87050ec22f1c106814906c6151c250886f177a1b4431f8bca8ec305cc0ba880d021217f450f8a35053115360a682e702ee24cc08485bf067e0a9414e899b16d6153432087c5135d15360bb8933054a266c14b89ab0ad6326a0a6c177126615ac318814d052e0a944d58c9b133505360bc88c9029a2c0c10282e702ee24cc40681690ec215342a384a70512266c3cb8bd106891d860bc88c9029a2c0c102817712661d842a4911c8ec305dc49982e710b1053631882e702f223240bb893302e6295c40681090ad60d6c54989af0e0e13fc06c833d0412083455e8bc70e22174c4cd8bb3094e105c0a687cb0ec2050c3b1cb0701b5036654989af09fe05e4464817314ae04242df855d0ade03645e385d31766105c3b187210f3a01841e28043008a011c1d18b29176a1814203476382f2))) (q (q (ReplayFast.packedGroup 6 0xa6428d81f701b205cc0ba880d0212002c2fe80ed01de287c14c851b02f2229c27a8631025e1b0425387090b7e05a45268145082e1dbc40084cf074a0e9c4298a511a9a07341bf8d5c828b036440680ed01de05cc0ba8109001617f450f82990a3613d409786c1054a129c3848a4f048205cc0bc88a702d2072c52c40ed82e605d44068109001617f450f829901b225ac28e8179112a18c409786c1054a129c38485bf02d203b40a389cb028a0ce410289930ba617444e08a8d166105160ba81690d8205e444a817312d614740a389cb0636051420b8149138a27020a3c20d083a0512076c80d0212002c2fe80d9098613040748d6c8017203406c814701de05d40bc889501da272c20e820d025e1b0415284a7001604fc06d86e90e99002e0bc8175112a1074106800a81db0364406814701de147409786c1094e1c240848169057e03b42a987510d820a94253911481db0364406814701de05d4076898302f2225409786c1054a1c240848173082e104c20d89c1138626fc2e985ad132606841028299063609c40a440ed8212203406c80ef057e05e40ba88950a3a04bc36082a5094e1c242ae817302d20d3414e8417082627044e185cf16620b8c349869701d90b8e077817502f222540b486c10a3a0afc14e84171382173c59885d3132e08242df81490d9e0504161c76310d10afe0ba84f309e22cc42e789c0853b08240a2c1450aa60dd4030414982f205d444a85bf02d2152420b89c10ba6173c4cb8b3106c621bc3674147825e203406c86c1054a129c084817902e605d4453896b09ea051c0a48417083a293c52c82418ba61c744b1414782e6051c5068179114e04bc06c880d021215741a68241082e10744338a4f14b217e42e786b684831b040b98179114e05d44b584f5054a129c38485bf0aba05a41a6867f1066154c28c8a51042629640d08601098d084e2c786a2828f05cc0bc88a7101a04240ba856f06be051c70e820503fe258c51285d3149e105c0a485a10c0618b20a3c0d902e605d44b584f502f2229c097880d0d820a942538709021216fc0b481470532146c0fb8a4d048209c40a48417083a104c5278a5914a2174c2e7821312c62cc451282eb0d9e0c645ce4149901a03640b98175053209c428d896b09ea04bc36084a70e1204242df816906aa1594400886d08060524598427186aa1594349856d193909060b98179114e05a42c585ad048107de20d870c828f03640b9817512d613d40bc88a7025e203436082a5094e1c2408485bf02d2051c0fb858b0b4209063e88a5883ef05cc0bc88a702d215bc1af81f714b218b4433870c83ef05a40e5c41d0e19051e0b9880d01b21b0409781090b7e15741a685430a32145c5288a55028e068452c862f02e605e445382a5094e1784370867f106506862b7835f0c0218b20a3c1730a8616fc2c581470c36168452c414782e61b041528831151e169c526412f81b2203408485bf0ad60d6c0bc817302d205d40bb812f01de13d407888a71206296c0d081cb0f461a343888a4d0b16051c52c84a50e161a8c4188a8f10020a5c28d849f1355072e0d080d9101a04bc077817301e2296c27a81090b7e05d42b7835f0c6217f450f8a5d05322cc428d8c9d05de1b44431887103960cc470e86ed0b56178431641cb8c6204bc40680d901e203bc0b98a5b14ba2cc417784f5021216fc368886b109a218c43881750bfa287c14c8c9d0a3606840bc88a70ad60d6c0e5832f0dd6194432b858b0b56051c30d8a58839718c4097880d01b203c4077817314b6297459882ef09ea04242df86d110de21b40ba85fd143e0a6438281a102d20d8c0e583151355072e382817302ee240c2b5835b02d20d7c1a68a8f06c6293418c85af144a195c0c8857d03e1068606c880d025e03bc0b980f114b604240ba81a10bfa287c52e8299193a32e463941a1901a036409780f102e603bc52d856b06b6170a0a3c41d083629642d48a4c825f036440681470d2a04bc1ad856b0aee1a320a6cbdf00c1051e0b98175139a03cc4bd412f81b215ac1ad86950c9d0366406856b06b605e40ba80d9139222740978209041a26344fe814713361c442d589cf0cad051e06c812f02ea05e444e8209131a07fc4d2833d02e625dc0bb88f306b60d34253814701b602ac05680af136e27d40c886730521051e06c812f14be26bc0ba8179113a08144ca8109101a272410689fd0ba6277c27d83390b7e1d243be81cb0d9d051609f8147012904be0b9817501b225dc0bb88f302f222744e4880d028a0684021813f008a011c4d289e7057e09c419b82df135a05344cd84a701b604240ba80d9028a0684021817312ee05e444e8045134a011c4f382bf139209c416f89ad029a266c40682e1132a17444fe82990482051c097830d0b7e1d1c3a68871109a07dc30d858f14a509c60b98175101a03640a281a1008625dc0bc889d008a269402389e7057e0a643828241028e04fc4e4830d02ee23cc2b5835b02d209c44cd829d07561fb44388b070dd6036c32884a10c9e18fc4f742bf86be0d3430681f483ef05d41af834d0dd61bb432a85e1136e06440fb424182ea03640b989770342203409f814513920c340bb88f302d20d542b28693057e15b450f82990e0a09044cd8271894e0a943d441a1828a04bc0ba80d9139220340b98977061a) (ReplayFast.packedGroup 6 0x1f47a141b18b7206c22a4c4511f2900b60f485b3005901d603a84dd09aa1522016c02d219d22b603e8f88914f132c096489d80f63c1a3ffc46b04d61ffc2e34895a0a6211203ac3bf00ea0ef2448c67908d6305a437c07b1e25219e235886090b7099c8204859858a3ea23b0c5b70ec1215626585b7203d189e3148627043e0874008485380f63ba23b0c3c30ec1214603c8ece906701f47c5480d83d228a23fbc07900f63a6a3fac07900fe3b023f6c07900fe3ada3eacec70afa3b2a3e8c0791d7d1f2e35d863c8f8b01e403d8e9c8f5f01ec77e47a980fe3da23d1c4690fc51e7603d8f0c8f3316cc7d84785817a03cc115477188a22182399c07f0e651dbe1c5854e8ec701e4753476189961fdc3a6c45118791d2603d8ee68d4b04fc352473380f23aa2398c56303411ca61ed8b008e3b1bc435c471780f23aea389c07b1e09174e22885d28e231144682470d8a9e416c68246e988d2114442d854e8dcf1334370c2c50b6a1c5c28e46db801a1b6c00946d18b663f1a0f1c75110dd068e0d181e310651b3607e87590f251b2e33c846d04d61a6a363d09306ed1b0603e8f8c8d7f11b41358ca48d4b11b405e469d89ce0efa34bc13f14e91a5678b85b51e1d1a061e08c6b06ed19fe22a84428ce716d45d446658b1e04fc332467187b62ec22e9c07d0ba506de0db8cfc8cd716cc7e84665a1220132331c4cd0b6a414232ac0791d85190e05b80bd052e4452320c269005118fe03c8eaa8c5f11a482e854e8c2f3e442d98f928c2b01e4751460d871636d2304d00d162d18162d98f368c0701fc798460180f23b122fcc0791d8d178e03c8eac8bbf01e476445d380f23b5a2e7c0791d5d170e2d98fba8b5f1a7435b45ab9f4216862d98fa28b1f11a41bd458d88d235a468243298652058a2a9cd0315e1153e234837887a70f4c1b2454d8262028a2a4c01b074a0d941f683ba80eb0fd41d2403f807201d401f45438b762662093c17502f200e207dc12701f514ce73785b71ce9147635e86a88a37410c21c43c9863a0b721d2c3c90749146633c8c168a2f14c40b044fd82ee05d405041db83b6074c16e43af89960eba263c4c71ced13d673b85b91cf913ce045823489e3119c43044c78b7639ba261c4d9091d13060428475094f115c222449f888e14ac247448b80360fbc1e483ba886f0dec20bc3db11860efa109c38b042510162708ca3080714cc1df43e39eb202ea1e6ca2f075d0f162de8e7c875713242de9050874f0b142669044874b0f341b2437d858a133482a434580360d121b1ce7d0b6a39d21a2c4e1194619bc1e68aee867b028484d80a6867316cc6b743378e161f42198c1710d990cbe2dd8728863305ac62e430d8b6e231a09bc019026d0ac60d582b0840305bc3d741cb841a072a077c20101dd0c261548d5285d71c1c3cc41c5883a1b820e1c1c506b2070a01ec01b00790b9e27f840281b30c8c06c42e3864a35f2170c4b31af50afe1968d7282cf0cb40b3429d857231fa14cc4ad192909c6045844484830c8c67a421388a207de58b846710b507be180850b0b8907361f481e91629072e20e8061040e1b820d0c46d06f1051e57e8770828b14142b6412f841e07ba084c21d0b421082078c1d9030103be2f5861881db062406d82730e4e1d1a06cc6af0a5e17e2005c17302ea2034076829901b2002c07980f1021203bc28c89710a2e190c4ba41098d26287a077c80d01b2002c07880f302e605d407780ed05320c244b4830b13fe2592077c17302ea20340768299025e036400580f102ee03cc47382a5094e05e44488709021216fc2b5855d02d215bc1a681451066051c4b182e1040a03bc2a484f309e225f44b785cf12f2177c30b858b0b1a17844b6868b0293160c1cb40ef90de16fc0b9816902ea154c36780ef12f9051e0ba817902e622440b481470aa6105c20e896f0ba625e20a3c17302ea05220a2c12f101a036400580f102e605dc0ba80f311ce0a940bc88910e1204240b4814712c605140a4c4f309e225f42ea896e828b20340ba817301b2002c0798169025e1c240788179112205dc47382a5028e258c0768299094e04242df855d06b60d7c1a6814512fa03bc389884d0ba225e410686cd0fa2084c20285e10b16258416f868b12ce05ec2c281c0828f0b841028362828b04bc40680d9001603c40b9817702ea03cc47382a5094e05e44488709021216fc0b482e50d9e0d8c436820d040a20044bc8963082e174c4b740ed825e203406c800b01e205cc0bb817501e6239c15284a702f2224438481090b7e05a4352851b061e03b44be84f305ca1b3c436886f10020d8c20b841d040a25bc4bc85d312c503b6005830f01b2146c352812f101a03c40b9817702ea03cc47382a502f2224438481090b7e15ac0b4856f01da13c44b785cf0baa25e44b1820d05c2177c1b1858b0b1a21f44b686ed0dd6179c329839712e20df44ba40ed8212203406c800b01e203cc077830f0a361a94371812f02e605dc0ba88e7054a129c384835b02d20d541a687010aa621c43a886eb0ca21954329896912ea051406d80ab01d905160b9817702ea239c2b5855d091602ac06d40ef82ea05e40b98891082e10744b785cf12f103b614686b90c11002e097870901b22034084817902e605a40ba86c1094e0a9400585fd01da03bc27a88a7143e)) (q (ReplayFast.packedGroup 6 0x2e605c88530b0e15fc19c80011ed23eec79889af10de3eac71389df83b241ec1e78d2a935b41ec07889a58476066c819486f8b763ef2429c0b90fe919ee154828a875f0cb434540b98cf60ebc2c185790afe061c11083390c2a02ac1478f3b08d61d2407580b91e6a3cbc40a838307ea0fdc0b08a431cb920565e98e0281733cdc79985bb01711fde135846b102919ee1d785871e41174e235826b0ba50ebe3fb85790b0e15fc1d78583067226b4133885310de19ec7e5846b141a112c22886631f9119ee07582670b0e0884055828f0afe00044ef846b134a28343ff843d089612f433183bf07ea0fdc0ca81610cf639e24efc267044202ac14783391fa6277c5e98e3093bf03ac05583f507ee05840ca867b1cf521be13385790f3a173c3ff846b141a21bc4e6c44b0cc5214e3fb83390b0615fc2c38579135a099c8408fc708d628343ff844b10a526b64f38f6d1ee63dac05c87ff13ea3dc412e86d303061934324845f1399219e36989ad0bf91fde03c857f0b0e24cc2c183391d8a219c2fc8a1713be09a482087730f222d1c3fb8df490cf0ce476283af07ee2f4c6fa479b8da6193233dc13f03d2288a2fac269208102e6235826b10ce22445678573182e30e422682bd0e86414c33d843d048603cc3cd8b8701710ebe2c18a21075e161c7b382671f6a11ac506844b08a2198c7d942a5854a17d21d7ca21075e16ec2bf85871ede15fc840846b134a1f8c4e74a21875e15fc50e87d0943f12cc32b4a1d8b7617e250bc0791d95283623589a508710ebe50689af075d269613389a4941b161c7b383af0b0e160c19c89e71eda3dcc135846b0fc6414c3c98227047641ec7084a01858a350c821902e821304242ed43af8ae640843e887c509960ebc1b6905093ff01e46fa49fd89d6002a4facf750b723dba4f7c5b91b9d272e7e185b91f7927267d585bd1f85271609f80fc937f26fc7ef49c39f6e16e47d849bf8b7a3eca4dbc34f1fa9265e1628fd490a3066c07847f7847641ea3c4c7f108e11d8e34f8b548e2f16e476646e39d6a09ac7b946718b663f6a31fc229044e0b1476682671ee9181603e87168c0701fc4db45e380f23b322e9c8671872305c22589f48b9f01ec78a45c980f63c5a1b3c07b1df10ce619c871f06721fdc2bc85830b0e15fc3018f3b06ce1724302846b04d640b481286a7209a2744079843c8b9311ac1358f251e4616cc43388911872305c22589f51e4d0d9e00085e30c7e16cc309900b1ae240b4801874f15fa1c643c8904d137e1d8c2e9903d168e0aec162823b13960d9c21d84bd077e19c435c4367889611442e7864b0c9a19dc35d859506ce17222e9c0791d41143e03e8f9686730ce43fb85830b0e180c2df87890b6621f4805902d2006413424489bf0ba601f47cb846b04da355c21e865f097a1b8c433826d08d601f4000844b08a2198c7f48ff515de0ef428786b08ba7180c3c485b30fee161c2bc833910fa402c80189bf000221442e99051097a0efc1ed83f700f201f476889711c9d174e3c485b30c0615e419c900b0e9e112c2e9807900fa2afc12e8ed1039219343098a2a90fb01f47b14789867215fc03e8f928ea311ac4e888fd04da355c32f8141027e050c0c686ed03fa21e43c481ea8beb44543a8887c86730ce43fb85870c0617d42d9902d0f2241342448997135e11ac135886716ee305c6ab8c390896114415d867704761f3c3258f86932f180c2fa85b30fee402c80189bf0e8240148168791067215e44e18269168e410432a87d10476265c4ef49c38b0e24ce03c8eb48beb0ce42c3857f0c0617d4235826b1ede24cc21c89a58fba1f948028795031a2d045a3493384d611ac225845110a73f5c331c25d166d17d62bf85f88673160c2c390810b660ce44d78f728673180c2d987f72016400c4df8afd0e9e15e42c185870002214c49989a50c26270c3319051097a0efc1de83db07ee0f0419c85f50b9207a437186bb0d623a624e1c5830af226942d987410e5e402c3a7836d06d617324d2c0791dbd17362d985cc926701e476c485380f23ae23fbc5830b0e15fc30189a513861fdc4298933139216cc235826b207a40b415d904d09121f3c33e89c4934b180c2bf85870b0627bc3a090050f8a269423588670896114438989af04d6305c5828c3913eb19dc41749a593ea269438949f580f63c0a3ffc4510ffd27be2d989ce93cf01ec77b49e188d6146c5bb45cd8c26173238fc07d1e551bbe37781510e3e21f24efc0791c99273e03d8f1090a301f4428471380fa1c4a4e6c2b70cad272e03c8eb2939301ec77949c580f63bd24e1c07b1de1270603e8f4490a701f442949bf87860eba4dbc0791db507be34181850c9607bc32446c198c20632301c6030b6601fc2bf8fbc8c0701fc30185870d8126be82589a48d831b04408871b1ed226943fa49ad8d6226ae191868a934b099c61c8b410319266e326864713330acc6474997830a349c0e483c11555263635d898c932b2e8c3254993858a3cf24c6c23b0c99260e33b864892ef07a4028497183d20ce2016c13f07ca00b24b7c06b05b90f4e1e883d2827304e416e496d8b7620424b2c5b70f31258e1b28ab908b2110a1f9c3ff07e60d924b0c4e70cdd24ce03d8ee48d9b1b3411548e58b760f9481148d78b763f3a464c5bb0ae5231e27383bc9187) (q (ReplayFast.packedGroup 6 0x24cc2bd86550cae323c36f838b09762fbc49c82c30d91143e1a582d287c715dc50b4367913a27fa19cc25d0c99050619c808d00f23af2046c08d0e2602341ab85a108d20f8c2be85a1028202342c2898d149e1dd43c9850f06ce16ec5844141811a0d5c2d0846902820f8e1f1876f149e1efc3c98845209a202c2e743e38b42023452787750f261e743a48a550af6279a152d11507c505062d08357011a15f42bb8585131a293c3ba879302820e2c37482a50a1f29543a442a5960a2c2431f889d0b661eba0a0c5a1149e1e4c3ba85850ba503ce7cd88a71f410236152808d0282114422585a106ae0ce41b580f3131a293c2a78775108a1efc353904d00fa143c7ca85810e3e3e4c12e85b3167e19343698dd28a1f143c2c485e10ea23d8a079c44b01e6278438f40f388a203ca152c08d02821684152836b0c5e132c41942a586ae0504228808d089616841b5898d149e205c079857700fa3e3c152825d0c96060c33b8c50854b15dc2be89c11c0a16cc44e88c281e701f47ca408d828216844e7808d01e60dac31784cb1f6903ce0a087e5011a03cc1ab85a108a2273c075844b00020dac4c6862f097a0ef42c082a50cd6428c55f825d0ab6192c42b80a88cd73d7c70785b3113a3d72152ce491ffe19bc33540f38b42273c2d08a4f0eea1e4c456408d8b4205044e7844d08a211a41ab8585011a0dac527862f0a9e1e4c26587bf0d4e03cc11580f584ce3d9a046c3570b0a15f43f285a10282273c226844f08a2112c234833900020a9425e83bd1aea0efc1ed858f0f7a1efc80687550d4e1e443a0836b01e608ac046826710f903ce25e80eb01560aec07986b9016e19b437986f50cc208040b18a86811b098c114823b0f76192c07a86670d0a02b41cb8939011a275a43ecf830b6631e2152c2a50b411f962bd85770b4205044e78451089621f43f284cb1ea63fdc4f0c25d0306169432549cf88d2273a43ec1410b4211a443e89cf84d60dac527862f0a9e1e4c3df8b770d4e03cc05e487d8b4215dc00087e5097a0efc1ed858f0f7e1f0c3c8871b11591f962d08141054b0dac31741418b4234143ee900d0ede0504152857b139d0a962d08d050fba40343b781410b0a1f947e58d050fba40340d0838905491f962bd8140854b0d5c34986630d81050e63a836e828316843f289e10b4234143ee883f200a3d641ab86930b1a1c344c683890a1e21f4234826d13a223f432f865d0176050c0a085f10549278668287dd201a1dbc2bb89cf80fa3e3a3f2c5a11a0a1f943ee900d0ede1e5480283570d26174c386898d0712198c456cf7314aa3cea331c58d1a0a1f7441f8f5908d2278413582c10cbe197405d85ed0a4a0a9615286ec8ba715dc7b58a551e6516865288663115a16842c083391ec9168619c8fa71eca0ce47968e231b7e15ec6048f9f03b21ffc7d28fa10b42174a4e6c64d0c8e08ec33b822717f21972456c663067216147b24663867222b419c8663139e15f413383391f4e3cb423587ff141a27347d249cf84ce3cb471189cf135a3e82331c33914b2112c2f184511f49178e13385e31e5a11ac3314a598bc6295e5068f2c939f168452b489d97a60f3c36985d70bba086421045e39f4e15dc7cf451b8a3610e43ee87e5200a1e541118b468b9317b432f435786ae17241ab87130bc60d5c3e246c18ae61f04233837906d621822f1c357067222743a486c1139e293c3ba87930bc629561338a6e8d8316e44c642238476088c360451b88ce146c81746a9830606140d48d368ce305ac0b780b48c7f01ec6fe45e38b02279a1abc3570bc60d5c35484690c7e38cc79e8dcf035615ec0788fcd0b023f5433888e28c7f02ac1ab807d1f321aa47ba8267149e3cf43ba8793031a2d0431f4a4f8f82414c2a7836b1a092636234857310c21f0452746a986ae0ce47d443578d520d5c30285b50b7a0d5c4c684cd00fa33041ed8a548d530d5c354898c94ab3e2c6848e208d532964302435786ae16e452a8a5f0d51295635482c5131a133452a8469087a1f943ca8229047629642da858514cd297e2c085f886af26343548a59099a0b141ab8585142d29662668a588d531aa44c68a5f1265299e79d8fd320f638c2354c98d099a0b1482c8a5f0d5216e42fc8a5d8afa285a354c4cd058a1aa452e4a5f858a133452a846918ee10f4826902d0b7218bc1c58a5f0afa3dca52fcf850aee3dfa52ec98d14ba177c228837d047618540c286e70c0207644ff4a5d858a13342348c77087a3dc479087dd08a240341be854f04760e2c0c18f6b14b706ec6dd4a5988d22c824c6c98d14a301f419c8f88931b263403e80790672294426683391d7a29542be8fa6931b0ce403e8f890672290c03e833914a2263426683391f4a1aa6354905094af26bc796498d899a1f82341c6830c8d14762da851c8d53112c81680c98f220324114898d0d5120b6416826b074d29561358d6094a716d47d04a51858a3e22527c36b0a9d29360dd80f0948b3ea42de8f9a94873ea42dc8fa2946f132c51ad05106da406a19cc4330671287e0ec8abe8ffb132c1d8433980fa287c05c83390afe160c7c88f9708d61c4c3fe8a351f151ff651287fc946b000471089df1e5528be36985fd0d6632b4516c34b0df928ae2dd8ec6944b16ec7c94a218b7a3b3250fc0b90c09214e3248ce9143d) (ReplayFast.packedGroup 6 0xa8c03f8bb7014634fc17d807f01462edc098813500fe05bc0b58003020a03fc3508903121a03a434f856d12250b1e0b7816b0e790a8e11d816f02d6037c39e8ca8823301fc11d809b1a1605b40b58261199a046404e8447097a03dc3aa878f044d046604d8d0b199a01fc11d816f02da05ac130811911ce0b8c11387930eb203dc25e84488233333403f8261013e0bec22384bd1b0604641718444828b006c824411982de05b40b8816b1102009407b90bf0f09026e04d80f9849a338204dc119199a022c13082930576026c222871f014e029423284bd05ea360c06f9011195230c4648409b82320514149831d04c2116c22e8d330136128c14c863505ee1a3c63d907b19c1026e14982bb011633340b7816d02d612f407c87531eb20a8c6488c7b0136028406f8d791951026e22b816f02d205c40b582f501360b64440806d15710a8e8088c7a828b0a4c04582e31a96128c2229011193e2f1406f80a08233022c0a28293058e200c08c80e909461c7c5648d33053215b4151863582da05ac319809b12ce25f431a897a8c6705bc0b590b311fd0516045816f02d6092c128822d1a661e6427281451a7e2ff43ce809f013211144848913053218cc488479d82de05b40b588e712d625f404e8699088a32144bf4799845a022c251871f013e047c091801d19a5116622c84468f0b4124654477f85fe1d421e4c2a707911de636985fd0d6614bc28084ea8b2720fc802900d08ce09a42c98b168edf037c36e473d844e1cf405a475181420294286813a8c83119c32047498e923bd477684c91dd51d267aa84cf099a3d3a38fc08b088d144e289813a8a23144409d471381be033a10fc21f00e51c465b782368e1f089c3c6900d03411c363268647096e0acc32b4393872606ec45d440388060ef2064c2c501911b8e421864a8d8710ac2eb469d85aa0c8408e468184c22b42332c1e91f25080604690e90402177c0108dfe8cc70fdc07a403f826200fa321c57f1e5911360108ee6866f05c419b43318e160cc218cc70506310ac61318fae854b0d6415842658e0e443a131c5b711ad03be20880ee834b008446340f580421a72079c7070d8501460798469040203d40d2838b0ede1c34374862f0f721ef43df844f089a273c26284cb0e321cac35387910f0a098c028808d0006099400b85851d1d09962c28e44834b03d4321820101e60a947148fad0f461f7c80188551b8a09947e240f5840203cc23481a507161dbc3178a4f0f7e132c3c986a701ea1e12321c20101e6190c1c5862f09963cba321c2a51e6508060798469011a198c332838b0ede1c34374862f0f721ef43df844f089a273c26287190e561a9c3c8878504c633ac340805121d21b8a028cd8708d204fc02880b70c860f741008b070b2a1c2c38746e39b1e21cc6f74681811a19ae30280028ccb0a940468003003638a2331c0f308d206941c5876f0c5e1efc35387910f0a099c31fc08d0c290146234813f0cca014405b81ff0402447420e85948c2b000c00d8e108c0b006c70141a581e60a940d28f6a81e703cc2c386050c2a03cc04690110006397c00d8f67099623942bf8f6e8c0b18fc30a86050712099c079808d0006005c331857f0cd6132c45388d7146919ae7d78fb10f3230aa331ce6f0cab229c73a463f811a43a430ac61501e615fc7128e2d099616ec51a46159c2203cc0468003003e15fc1338de5027e38b482087750e862744304c5831c6118160798e03011a43a479784cb146a18062dd85f98afe3cda2f1c185134a0602079cdbf0bc617e47968e23035603c407945f99eca178c7968e23071203ca2f1c5df0036388a2efc08d00050c0610a830103c10bce17982d28bbb1b4c35845d3811a33aa2d0c5b31ce90e2613389ac854b15ec2c585a1034a15dc152858b034a296c0c1823b01561b8c121c243044d0a961b880ab1e5220b44e786c10cc60e243864243949e1e4a0d2c46904ce293c3ba8793031e0634115822703fa0af414d81a50efe1de46a490bb04861c4437487dd07120a922d0c57b0aee16842bc858b1f4e3d947968a0d0896178a2d0c5790b4211442bb8fa714ae3d922d0c5791f49153e12e8f2e8a3706ec0c141418da61772046c141011a1f121abc00113bd05060a0808d0c090b0e1c58f8e84cb06ac078414388ce3cea0a0c14302820994161808d143a16044994265828602343e84141828209940a1808d0b420d9c3e884670fc61f741b586088587023451b87d084cb02340a187d1142e28dc2be8a1c828705040a1851b0b42177c2e983570c62119c328808d0d2624cc32a858104aa17e4360854f0b661b4c0fb844b089e11344e6864704ca0b0a0fbc38b03ed177e0a081430ba6023423385df0caa11441c5885c8ba7146c046857b1265168604686148a3705040a18467011a0d5c134861506ce112c22885df139a1b4c111854f0bf215d432a838b162e1efc3e1879107c71c6c59d422384d240f461c8741200a088a1b3c4670a35050e0a0808d06ae050c30a83e314ba19541c580010bf216841b3860082870504046861507c600040a18a170caa15f41c585a10bf1050e04683e3011a177c2288141011a000430086550716050c21d84bd0cde27fa0a1c7dd0fb640343d9814306ed173e228885c8b4316cc6b885730e32206c3e086810b99153e2d986008587)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15400081df09f904de2e38097891240b202ac097037e05e40b980550c16015a04bc097010e346c6898c9302f205d40bb8c7d03b200ec69483c10b6e30641c38136837f021c0df81d918f906fe001835506be07840bc817500760f042ae856f012e10045af834d03e2346c17a8085037d025e04b857f1a5d0b662ae83550aca0d3416c4097869a178404b835f03e205e40b981771926016c1bf8137801e316a04bc5830ade17841af8137012e15e431641378aba15bc2f08043080e0d7c1a681f102e605dc3ae81bf019a310c13081df019e119411b82fb026e0cd4168835b208233dc67c84c91a0d0d6e3b984891a7619f46a043359a3634842658cce85f715742b284eb05a213a20efc08702f205dc0bd800d18b506fe2ae83550aca0d34041808105b1025e1a6855d0bc21a2c04b856f0086101c1af81f106b605cc0bb8291037e247c51483351635025e1ad835506be0d3404b41bf86b60d34148817902e60f943e38d6519662c9204bc1e919dd021e1af856b06b605e42b78177010e316c007800d012e0e5a09bc17902e622f43e9408786be0d540ee800b02f205d401d801703be006417d835b068215d4043857b097a06fc09b85d70c2215e46318c6d0b7631541cc83b10f92207c2fb81e919250e661ef83e5192d04de3698136868305e40bb800f0b4e0032043c35f06aa077c2ba81dd0aba0d6c04385770af611bc43381bf0d6204de2e8813686670f841bb42fb8aba1594277808685b30b4c4fe412f87d20dea005c3550ade15941af82d503c207741eb85d505f604bc1d983b5000601ec005835b06aa0d7c1a682d905a608c4358818308de21240e3412f85f60b542b2856f07ae04bc000808d077e0ccc1a084e118c90d062ae856500fe13b2199c0eb105504de2b5835b0ade0d02097c2fb0aca15bc16a83d706be0d540f085d50ad615741a6800322460edc00f800b05b21ac423783a1109204bc09b857f0b061a2a097c34d025e314c0bc817306650d062bc8577073216c217dc2d506be0d540ee82fb198e15ac0bc856f02ee097427e851b001e023403f83970172351217dc2fb011a01fc64042fb86be0d540ee8cc702f205dc27e86910019021e005856b0aba05cc1aa856f069a021a16ac02f05f6420c16a856b02ea15940bb84fd0146097423142d5811a348209bcc5f18cd021e16a82d9010e04da199ca27066622e402588a8866705e40b988d485f70bec1aa835f03be0f3c68d42fb8aca15bc1d183d707aa076467142f59a260d6c0b9835506be0d340bb8d2f19de324c65585bb07ca07a442f891f015e28a2171c2b7058f08540e34245835209140c142a3896a034a14cc18319a206120bfc24d02fd0a1e32b8c8f0966111213fc56919fe11642e24279895e12d422241ad835a060a13bce631cce0f7c730425782f61932127c4a90a160d9210fc32501a205820d7c0d102c505a61b9838c82af0dcc1f5413b8aa20d0419985450bce18645f186ec821703fc0b241078216041c0014139863a0a42019c0330a210446217821e820306cc0c040f984ba3382037c06f18f5026e127871080df044465480f91a16020c13e827500de026c68f80df02d204040b7817102d622040018bf32022006c66681651a3214c4265888c81f301bc0888ca902de05b40b4817101f209dc141807901be0404006887f035e04e207cc1111952037c0888ca901f2088409d806f02ae0c9414582570552060c670415782de05b40b588e7004a412209dc16f02e205ac440800d026b0c9433d40f980de0444654816904f20a1403c80df01f23382080c06b0202096c16e4119802e412207cc25d157e060c0508d3d1a6e032e10a8bba80df34cc04d8d1f08a2032c08c80f900dd04660888ca901be026c0b7816d02e2003c43f88890962044e286846280df044465480cb0502020c13e82751a6605a408c80a501420404286811305ba04ec037821b1006004c2b684b115b20d940ab863282270d4c08941198222037c65441138ae208da065c1111952026c03c80df019608ec05280a10a1a044c06784a908c5044e0888ca901be01e4065823b014233841848169064a044c00681b30231044e05081690226046687082dc8227085c10d817c8203320c4b740cb822232a41308d331a16026c68f80df022633b411387930f16414c3918439087611940658d3908ce219468885791a49032e03c80cf04c2342c113878d200a05bc0b6817101960284051887f2242014c64890410afa34b2065c2611a16089c3c587230202032c25e8d33199a133469f86b70d762d52080c10105ea4292089c1111952026c68f826104fe09dc14382831a7234cc03c80df0232044c23385871a21044e0898438823305a422580a501460bec12f82dd0356302410b800c82271f7441f85c70af63492088c09b1a3e0984046800319c231ec0888019049a33340288d0a820b161c676409b99c2098404d8105195204460c1819b035633b433886a70ee60632082c0850136037c05280a108b611746998ce10006032c082832521c204ec80880250056059400681b703664362082c0a1014a05bc0b8816b1102033c01282990ea20c0c31a40cb826231ea04dc23b0136342c0b7816d02d6098408c82a3020a027c47382c719521e14065811102262e0447688f31a7e34c434f88f8820b098404d8d0b0232) (ReplayFast.packedGroup 6 0x2d469f87430e75013e12a8d11016e00c41c8800b1a3e013c68c801f07761cf426c8508809f095468885831a7209b42bf8d2d02de05ac2dd804e816f0954688837f0061013e05a86a7205900c612a8d11009a01bc0058d1f070a160c2bf83db1a7234b41368031192232f412a8d1107fe34e4026816f02d6013c1db84b5096624041d78172809f002c22d8d1e809b0954688800b1a3e1204654846502de05b40b8816b050e02dc63d8d190e7e1a9c027884b0e561d548088ccd192203dc02683a9205909560b8816b18f60a1c68c804f202232441f0804d0e561ef412a8ced0af641d4692425582d631ec62c8ce1009e40446488171050e34641f0804d0e5a1a9c037836d04aa11945688ca887ab01fc808439381be03321b6c17102d60134848837a81ff16f421740f98afe34b2005cc59001632a404680df01fe112c22880a501f234ca07fc00b195201bc56880df08ca03fc68884390fba4034670836d106a004a1b6c1bb117e349207fcce1001632a4046800300de0e4c56880df08ee1214066836d04ba2afc05080ff09d90db669c8d25086605bc0b68d330c1e114433c894f022623da005c08d02da05ac670828718f634644258ccd0996014407b8d0b0eaa002c3ef874d1a650dae1288234867b11441d5428798f6006c027800284ab05bc0b580b504ce421c685404f811a01fc68f403182e205ac0f490412112013a017c4670d360dec60086370061005e2c2802f002e09542bd8dc31b8a084c6e642558b0e36fa017c57b1b8a09540178dcd0b0e36fc1c586910afa3722017c72908b20954017819b002e19e42c38dbf07160f84658859a84ab1ca46ca801b1b8100be3948d95003636bc2bd80f11b8a00bc6e0815b8b6e371a017c02f0b0a3732017c0170ca219e4816875f0e5236bc6ca80170af600042c390a3030606041cd8287047600bc31d836b06da2f5a015c2ff0d41005e6d787290002005c6e5825d08ba03a43bf864d014e0c0c35040179b9636546d78d1d034e1ca4000825504ba2afc00b801b07aa0764013802b005e029c19e80a1089612d423082830e5215ec00085870b020e6c0cb81750c5210c41a0815b01aa11944308ddd11c637523bfc001157e097422e802b014d08de1268237073208d23b2c52b09dd1d7603e800a8e1f09ac38746998b6e1a623a9c5811b911cc633c846d04d61cc233ec3c30cf91ca6001807f011a370a355c38b162d07ce0f9872916b9064e0da8180832309a40e6417f8322064c0bf42339f423e6c7ce8f070ec23e920c8c32b048a083c16e83a1075a1aac00282330322336a3a5c5bb19ad1cf600f874a8e7716e42b94735852e02c406d471385ba0e8466f818480eb006c03a43c985e20f22296c52d083e0d02388c01b07610fce01084e307e5097e153828b068e097a377c22d15e11b7e2de84cf20351aa606f842d8026003421683968d3f0d4c1ac825e8d330f0c60c469187be2ffc464468d87be0c3233ec3e1184d19ee31d8723100d19c622e8bb68c6b2f3405144af895e028a2cfc4e1088d058e19681628adf14842b742898b3e0a22139c295031209ca04ac16f09f202520d1c4190b22068a2a8c529009617cc37740ef81de012c18b8550894b10445ad43eb882217ac07787d707d51246189852702a10d0e14b84a501b5081e86e820f068e07d202fc491040e017a005c00b161d0cfe5e7833f06860532319c2b705b9186622e8cbc8c1b0bbc3d8460b82da13fc5fb82e68b5b08742d68ce68bef16a436f45a78d120d02209c16b0826011c2c7c52705ad058e29e81628ae3059c3fc8d008a13142421283408adf196437541578a3e055a2b6c70b103904ae29180b3025515ae385830f0bce1a642928b108ad33e7c7d086131f45070e34681c3038e085455f456585e20c7c16e455d82962c5a2a8cc4902a110fe21f864c8a8b18346d8421f858a373a0b2c21f02c9144627290fb0f32200a27ec0df0ede009c00644ed8002037c050802b0efd13a647e84d5827e422a266c153019d122e2dc8c2a88df01e438944599b42005c6ca443b86a20abc3a8442f8992408a1a7c34f136e16dc7db440787c23002202c38b06dd100e00080588803122c26a834081370bc416e400b8016026a127c00b049d0fce00584028793002c1e4429980160a621eac00b0d510f4e00583d2879b002c4b143b780160fca03ac00b00e90ec60058404874b002c1d241db8016076a1d6c00b1a6d0e860058d3c8733002c5b7436580163342002c00b00090d7e0058ab886b7002c427435580161d921a6c00b21e10d06005836485bb002c16e433588a20f3216cc01f0e690ac62dd902282f30f841d6417799b2138400083be82eb259415840558296163a020c263075900ee03f80b88017015462d8041001615942b783d707aa0f042b5817902ea0d7c0bb803b00020064007838706820e5c19a82d909fa028c22e823b089615fc65686bb06de1ed43af863d1a690cd66638ce285f716cc2b942d588ba0944326404185aa05e40ba804118f90bd600f8d0e85ab31f40bc81750e7507c62258c0083bf0f942dd87fc837f1efc24485c6824f2a9c56d804b1435015663e801b007705e40ba812705aa00ea020c055008102b62dd83df1665021e0438b7d015e28ea043c0b1015a299202ac08700aa332c62d4173925a24ac329893080ab)) (q (ReplayFast.packedGroup 6 0x1a4c33085830cd2199c2ee81170622135c086852d01d60f5c20680f3183a2fbc6198529093a0c62079c16b05d6262c4eb89e5136a27b44fb89a313f60a5424e8527062617ac07940b7808a001c0e986d30c8e1a142eb85bf0d2619842c186670bba045c18884d7022a043429683d7150a29c44ba8a8b14ca2a2453d840d0e161494058c49d0c15011636986470bae11941888661000e1b4c3238bb701d6085c10a820f03f61a1432885d70b7e18c434985dd0292135c26f810d068214b41aa840d0cd2118424a80b1008a04ac05b83150ade21d443c877d0f3e053c5358a3114ee22bc02485f302ad011624a816b0a4602cc1788b83156e2e3c5918ba5118a2eac1b985f3008a164425240b1892a02c405b816b0a460bc45c78b2307fe2eaa05bc0b712d102c6058812b062a15bc290849510ea21dc3be878708e2053c535837314ed053e27b86c882572a64175897e816312540b5852306260bc40a780b10ece13e4095833b0e0111862308523095a02cc189814f0ed21dac3bd887b0ade2b941398b52895b26cc1758b9688c325cc1758a8085e31c1c27b82f08623001c0e9834b0da6191c1798271062219842ee44598696100a21cc55f0ace0f5a213c6b70d6614bc275855f0ac2140c32b85d70de208643164117822e1094361440384a20bca188c50309d615641eb42f18e061df436442ed82e2125c22c42e1892a1cd2137c5550a06219a12dc0b301dd090614a8189062209ba102c32b0009068e14a81890345080e369821906b60b7435b86b30df21bec37a84d70406159c31186568407169c31641498da61acc2ee85030a62045427541418a0614ac1a04117896e0e5a069c2510f35026e2ee85fd0df6026a003c6d30bb2191c2ce879b04a2001a019c7ad110e22040258882800f050401985dd0a06001c36985d9084e0d04323879b0566195c26f857d0d660bc428740b193d628244be89a713760c542a84007800e02343698647028200cc2ee86b3000e10cc2ec84270976155c28180b109d60f3c31a403382821b4c2ec84270c8e1e6c15980d30a0600ca069c1410da6176421382b30bfa0bc419182dd0c4a1884069866110cd034e2ab84028163137c08683410976028a019c52f06821a2434280330df2188412d82dc806728b431640078da61764323859d000e1adc35986610481001e36986470bb216740a084270f360bc4128800709760ae433089c70bba0d2c281834109be0b4a003c00708ca32f43cd825d05e21b4c32385d90b3a050421382b30b7e1a4c019834b06460b3c19089c70842177432b85030aae13ac1e78d83063a119406980b11d5100ce3cd825105e21b4c32385d90b3a0acc16e8621022e00cc2ee4117822e0b4a058c493096e052405980b1120e2414473804d1225052647580b70a4602bc2308927125224bc382840f0c1502de51f8a3b1492013628f840f0e0e182a019c6610cae155c43340078da61764323879b0566096c1708493000e17742fe832305ba18943308656800f0b842a3854109261e6c12d81410da617642138647056616fc31886930a060d0429785310a56001c60e8a7b183e1b24431859d10e2195c3288288800f109c2498503068214ac29884df0a5a152c2a382b30c621a4c24e84a1000e1b24435886d0e421e5c101804d013200cc48e890b1286222c023820500c101364eb85f70b520522003c2b317de2c344ab85f7009a026400389f9016e237a170c79b04a2096c17082ec86f70a541bf42ed8f360974128825b02821b4c2ec84270c8e0acc2df86310d260dec28183410d1212ec2568685197a0904359811709d6143c1e785e10b0218842ff8d83076e0b74183832105da10e4294c4f909ee27e221cc62908a50bb65a68439183a29ec60f8adf12962c2c0fe82ed0a520a841bf46298fce030c438886d0d922a243628c328a1f143c3164117822e043405142418da6176412085fb145d0dee3cd825b0da6176432382b30bba17f419182dd0c42198434542e182821b4c2ec84270c8e1e6c159855705c2177437d84030c4a0b72170c55702821b4c2ec84270c8e1e6c15984df0a5e1acc2ce86570a1e271a140c3e90b72052c1bd40d98502120c27984a304e203642bb82e089d307a4274460f89c20ee21abc01b06ae000a19ac3c30669142612e80a6896b0e2c501448582624322194c46d04da073202cc0df001d015e02b832900b1118649880b31229116620d8702888726cc4f6865913e510fe03d80a4887305ac0b78908885f0b2c35944038de61bdc32b83590c590ffe18b8550876f08740e043a983fa2e6a1bfc70516210db628f852115b90ae625d82b90cad0c6e54d831506222aa20d7cb5d080606ba171c1e91c990b2679884511e710a2618d86ea850f12cc17082ad0469036657f86750afa0362125c3e90b1905ce12e8abf1a3a0b8c325410593de372207cc24b059103de09880a0817f007c1d840b7840a0a2205ac4e101d101be0ec83d10281013e356843e809b15dc871403185f60fa45b6400b98b201340378ad104aa3444654810504aa3444026806f0016347c018838f0722013c64880b51a16128c57f84bd06be0aec2c18d3f1a7202fc07c40b584aa34440b7816b04ce02d4353877310b603e2027c2551a2200c41c8838f009a002c68f816f02d615fc69685831a7209b4027844306be) (ReplayFast.packedGroup 6 0x1a4c01b804d081a10a402282050096024456a8a15158e2b7c575852700b90246048851f0a462842048c091016e2b6c5798acd154e049c1b983ea81232abc5098a9f15a6096c570404b82d605c44514045809a103402280150aea00dc369879b0c8e0acc341857b0066162c2eb80070b7e18c434986b3000a043418d809106da04540258707014619644c08aad01622aba051c0ed15c9024656a8aed158e2b7c5758ae70276149402ec49d05e1013600a8575006e011436985d70d0609bc3cd8647056615ec01985790d12162c00385bf0c621a4c1a085150a5e137c359855b000a0c6c08a83d703b600d4166805b009a2b5450a8aa115ce33ec0a880ee809b012c13289910cb22602025cafb0cb22ada022c0150aea1b4c2eb868304de1e6c32382b3000e17742fe8867064615640ed83d6806f005436985d7073e1acc2ee81491772327a019c6ef15e20c741454005863e001200ac6d30bae1e6c00382f90c8e0acc2df86310d2600cc32b82b913321c342b385570926011410280a301a600dc1e7817701ea156c02e8015216201342f0868b0696024200ac55b0336005402580af02de036c0a6816301ba147c20782f1035e238206ec9e901ba304a0d7c16f0a3e0bc45028b6109f2012419f416393ee30b406ec0dd03c60b9a0a6c8db13e2308460d8c0508361c1c0a640db8542164420c8ddd1b56374441880511a92036a057c19b002a083420d80af11e225344a8894b12821c2c0a6c51f0c1502be20d8171015e256c4aa81c5128902be20d820902e21c2c2c884191bbe37746d58831089e04a43d0880100c20e3426283e720c1012e2ad804b041a24dc49e8939127624d40b8827280bb085c03982dd003e0cb402e404b82de156c0578289009616041d740378f361b4c32382b3000e159c2af803707ae0c8c0ed40af82de156c144804b065a058c680828b035d012e0258be7119a2f945ed8be9166a298c38584ff015d012e27c804b11a22fac5f88bdd167229a438380af862e02bc209404b8e16053445c88cb1152104418b804b119e05bc28f80af05ad053610582a1144e10740a64289912e27644e989d713b62754139c41d038b147c05b404d852a01344588acd158e2b2c56284ff04e50136026828908361c1c306860b10d621340e28ae70a3e2b5a026c8b51166013445b4295930e261444989891316263c28f840f02e20bc2144cae315d62b6c57984f904e7147c198420d911621fc4438885009a223a051c6d300661e6c323899905720acc32b85d7041a1adc1d980378f36001c3698647056610e401b8cbd014601ec213420d808a1b4c323879b056600cc32b85570646181c34541a3936219644ee415184d62732086c10d0ab5011636986b30bba191c3cd82b30066195c2b3855f1332175c00380450696074c20184e707ad011636986b30bba155c2af879b0c8e0acc1ad8045079e03ce65e84ea808b1e6c00382f9012100ce36985d70f36001c17c86470d0a03cc022803301670f4c04840338f361b4c32380070bae1a140798045034600ca043c495029e218c43887670e4e1fc4375820d010e05ac059815105e211c413983dd1695021e383897f152e021c53c420d8e0e2e444de8087174d068e17c825d011e445c0ee4157841a068a095c14f04ca21ac4f289a3113625d44eb8721009607f420d8060822f0be415982dd060e18c4095811714f6307460d8b9313da05ac383860d04160a541778b9c825704ac14a81570dd627cc5a98c2518460bbc139877b02da15b20abc87510ee1df43bd827313420b9c5a8412b9732290458e83ff1711045e17c82b305ba0c1c318825d03ba00d408b89b304ca2e5a08bc0b3052a22ac4b98a8114fe08343d54115822e2b7c5578a130166045208bc0ed0dd621d443d877d0ed6053c5758ab71436049c56d80b3092103b65768afb15ba2bd44c884950e0e021e208860a80671e6c3698647000e0be415985d70d0a03cc02282dd0dea177435982cf0a5614542c2910d0ab6140c29683210aca0f2418386510b7e18c4349803301da045408b86eb15da246c57d8add15ea126c0b78086822f21d443b877d160e053c575891905c22ada08acae514262a7c1ff8ad281db194434981150542045c09580db0e8e21c43758a4b01da28ca095c49b094229ea08bc2a1022e04ac1448877160e036c24d84a1180504ae1508c0b16962e4424d80ec822f0a8408b812b009605443b48b070ef6036c139849b09422e4a095c9a916ce2d4c5b187070942104404a411785120ffc43b8b0701b6126c2508b4c822b045447388e911de0ffc47d411582ae0454490895307fe242208ac16d09f204540958117092a25641ff892282af05b44a38949123e24a44a282ef0bd207f41bd412b882225741ff8924822f0bc418c895e822b045448540338f361b4c323800705f20acc2eb868501e6011416e86f50bba14ac2c185590a061614019803507ad0456489890f120e104405b408788220bc2019c0070f360be4369864705660b74359832107921774281852d0aca0454019808704ae03c41eb40878382045c00a8545010d04563cd86d30c8e0acc3598565000e0be416e832100b6097472e40f3878e0f2c1a084dd0de61772022c6d30c8e011433086b2816f12541784045816e01140038215041e074c36986470d0a19442eb85bf0c62))) (q (q (ReplayFast.packedGroup 6 0x197a0b7c19305b905b60d381a905b905ae25482a28093105402441698daa19220b1c2150c65057623387d8809b01347f84157871615720a8c26d08da06fc45f414f8b7a20420a6c80f112a171a085c0df00b2004c10d805303820d24157810b014105260d0826d0e8a1a920a0c55f0c6904ee2de8e24825711945ae412988ce15cc8298d568113008404483b0824f07a426a885a824b1304354411b8042139c0924117827a0e4a08ac5b7078615cc3db836e821b006408d40978cf2025c32d406180c20b741238275046903e61fd834081ef264c77340f387f20d02077c71b12d903b63c6822681bb132c47240db89922c82069c4d106810346324864d09660ab2062c00101a1030e6ff8e21058a38ca05bc07d046d02ce1c58405170a0de2058c451080d02be172856a81471de4003409b88be1b8a04ac2b70385024604483f2810f1374200408180f603da039c0810999018603e80f880bf14f41d7405d84aa344202dc081019d01367708f1d00a23fea025c4a9095d005628f8014809313ec38585c117ee1b3a023c2e31d8d00d61af8448802b125c1b9840f0f121c02003c6d30c8e001c00a8219006a16742104035800e00543cd82f90da6191c159821905ba080c023861d0df217742be86571332157c2ab8034808f001c00a879b05f21b4c32382b304320b74101859d0c5a15842ac85670cae1bd433385dd006b0be412e8cbd03ba2f4c27540158da61e6c32380150d0615d42eb8689006a024435b86b30dfa0d2c00382f9016500de29a89aa806b00542ba86d30d0600dc01a80458bba14d44334035806e1b4c323879b0566001c17c85d7002a1a24341804d0096001401a857b0aea00cc2d185790b4a01142c585bf0c621a4c0a0852b0d5e04342068487091e10cc5db84410156017c02d80a3009213e402380c500ba114c3f787eb06ea213403988e107522d8202ec4a1093a24f2024cbe918422e5c46e815716a1011e0b6863109f2011c105805d1062030c229849d167a01244694047952a2fc44708b6118820c5c023849d0e0a163a02dc0ab0b7e13fc173886310d221ac3b387270f022134030807300b6114c2a0849d11a22ce46a78a6880b7301453f8b9500b6236a030c0ab0b7e031419082dd03f6186c179822100c22d3c1208b9480c3114c250849d1275017e055863100be03141908d4705ba010c0fd806113d2281450389d9113e27c447a8525093a13dc19f40618c36209c418882910e204a43be8061029e021c051406180c22262043ca0913760c5429285e70dd9017e318805f010e028c4508a050092269a043c6c9029e14fc4f889e3134203bc4b9405f90c621ac3b3884d00be01ce105861a80bf27a44dc8979113e016e0238490806f1b4c323879b0566001c17c85d7002a1a24341804d0096001401a857b0aea00cc2c585bf0c621a4c02f8073081a15641e383d110ce1abc086803700b6110c0a7886b109a03cc1ad81fb0c36281c4dc865913ed016e36985d70c8e00543448683009a012c3cd82b3000e0be400280350aea01cc1e3855910ce017c2df8631012900de36985d70c8e00543448683009a012c3cd82b3000e0be401a8575006e016c2bd85790b7e18c4043409585d603ac079408784ca391c70f8e3d1be207a41f4899e80e71b4c323879b0566001c17c85d7002a1a24341804d0096001401a805f0af615d401985a30b4a01142df86310d260d0428a8073012a14bc26e810d07ae076c0e983070136045c043812a813709943838443029e13dc095886b0efa068c426841905da227a04ac6d30bae191c00a86890d0601343cd82b3000e0d042ee809b0df6074c1eb86d30bae191c00a86890d060134025879b000e0be407a825105a501ce2ba839f0a62177201ac429042e00d4039834105ba0f5c0ae8c3480bf1e6c36986470566001c00280150d0615ec2ba80330b46175c344804d0096169402285bf012a028a024c5eb0092017a051cbe1171e2d2446c81571825025600a86d30c8e168c2eb86890d06013402585a5008a162c04a8bf111c230b46108b61093a103c104804902d21ce403040958da61e6c32382b3002a1a0c2bd85750066168c2bc85d70d12013402585a5008a162c2df809511a6237c46288c106e606242f58f78812b082c02e88310f42104404a8b5116b22cf424a8168812b17ac02481ca81231adc29786b280bb104430d404d8aea09ba025c41f0a5a0d342ee40458da6191c00a86890d06162c2eb879b000e0be415985bf0c621a4c02285790aea15ec2d1803304de013435985dd000a04340a0852b081a10a424780ab0096031419082dd03f601740488ae315f62b3455b898f12321c1424e829715b6149404a4091829e18344c4405d90d221ac583884d0c362b2c48b8343156501362c585bf0d260e7c10285350f060d042478bb7081a10a4055855b0097012c29f804d10521df43648adb0a4e286a026c04d0a4e22cc3518ad6809b28643d28a0a8097012c4c38ac511662b5c5698adb09fe127419b404b809a012c5798aa701de286a026ca13153e03bc570404b8096053c1788863093a1d9c5078a9d1a9e22c2022c0150da6191c2d186d30c8e005434486830bae001c3cd82b30aea09bc02283c701ea0d0426e809b08b217f2022c6d30f36191c15980150d0615ec2ba80330b16175c00385bf0c62) (ReplayFast.packedGroup 6 0xaf4160829f0dfd07f66538517089100967958587026a15fc0128e5d1c061c547738ea303fa3c8209ac1351b41033e2c380ce826b04d46d780d1002e033c6de82eb1b4e36a409383f085d7005c6dd41358e2a3652068c58301a204d413a858701a204d46dd82eb17e636f46d4821f1b9a373c13485bd20490bae6cd8d9d0b7a088c6cb423796262d0461c413581a236bc2c38025810a12041ba8ad10c3204d401240d181a2393411b80d10b0e397c1e282eb0e2a0dec7438e891cb209b4267812d16262144741437b878a26ba175c9af1bcd00ae03f802b000508de72e80d181a23aec06882370b0e3ad438a82eb1dc63a7c2de84cf205a04b43c8840285d7288476684251d3908de0688df4829f09a42f140d186f6034417585871ec63e647cb871504da16f40a78b131e0a1d6c0cd84cf138a03c4096823685d73884068c37b01a210dc175443980fe1dfc001443787460e241a789ae85d70bac719402b80fe1174074825d0056029a20ac45d02e50bae2de89ae81a3105406885871ee5034613580d1086e1c5417544378b0e3842213c0171b250dee1bd8ea2884b0b1481e437b9e5615fc1bd44158b0e3dd21bdc4151e7a380c38a8ee7027e0b1426780d10f9a09ac1f28f5e81a304fc16284cf0d99033e042872509b612045c080cf088a15e41bd80e1013a0b1a019c03301a1108615488511bed0b1e0c182c7030910760f4874b065e1f2409e900516fe080a185c5f51d8d032e0c180cb03090b7e129818285370f944bb41fd824e3cda0f5c1fd06160b7c14d81ea88233ab42088eb2883716ec2de8fda883316f47f044158b7616f47b044138b7a3cf2208c3e5036307a40d8440f8b7a3dd2203c6e5012d100e5338e31047608a438a82c51e290e4e2de8fcc86ff16f47cc41af89fa0602041c57f035d01ae041806a850f01f414340e38aae038a01fc019007d0dae15a843a861f01ec2a6406181060182027c08b009d043603d810c854f01e41c9423f80fa0daa019c2a7006508f62679022826f09a461c9025026e025c589823f047a0c3c290819d06fd10061a18f2e87ff3d1c0418eb087f7046471043f584c203121f9c44b1ad50fc62bf8dc887df208477341eb900a07aa1f5c0df00e50f9e8088e2087bb40447134395837e13041ca81a287af06fc0d1439580d20e5402c40378d6200dc35b43cda02237d21d9c5751d8d0ec62be8fa2875f160c7da43a989be20e2058c46701610e7e0a5815c873b16ec61542b187be0ac21c6c3e503d213545fd404f81d218643b68251009d049e1f2812686a715d47c941c1824a10ec0e083530d3e1d421bdc7250902037c1ba84db02c90dd6240846e86df0f94274436da03a2e2a1acc13f0d7d0d561f48126869b1acc282868e82f316dc0bc406b81be0e740358060868b15fc71642a98b760aa21a1c31905e6380a0b8c5ed0be205c203ac01b0afe160c17b8074867f01ec891402f84d200ba19dc39106a9045e1f481e915f21b1c1308116866f17e4796433184d2160c79d432d8ae60c8e82987c108ce10da18ec2f91e810c6e2bb8f3a8633380c17c8f30862f15f479d43158aea3cda189c1451d8103ee225843501f50c462d98e2c860f007c83b430387d225c217ec26d0d49038e23b80e3019d0bee2d9881085f3023487441dd971a3e9a0e1c0511d7902d605a860f19460e0c0ee40b5816a15fc0d78001038506be66c81af08f611cc0bb41c380fe0ec203ac4e100ea0d14337899d0aae070a17bc4e105ee0efc6ba838307ea0f3217bc4730cfd0bce03f871083871a2c1a383230b5d06be2cf8cd909c2421423d81c30a161adc0d786b085e30eac78b42ef836e15fc78342ed9df6160478d41f188ce07c400342a38b760a8a143c6d3000e0a1c809410b8216000a0e9c1d30e810bae2c38ef685cf12f439242d78b760b5a0d1c0850345073623381cc85ab022c16a80e90eda0b9c17b8cfe821f07a408742e785aa03a430c86d90ec90b8622e800685af0f7c2b990230f822bda169caa30ae50ade2358bec85670f8414082afa222408a156c3df10110aae1308c38855307a455d42a387be0152150c45d191506de2dd8f10821706dc1c98ad10a6e042a06dc5bd08ce036a0bcc3c302f10a5e2328ad0851709b4589425f88a213c2014c46904ce00a20deccaf162d01ae03581bd001906de02c88bb04360aa40e0405395a211bc192828b04a613b40db402588de037c8248ad1064a003412f828b00a602841ac80250db50a56298846e800b06ac604800503310a26126828885231414277428989e60e64149401389e60a4c18e829105520aac0094275890209ce2c3826f95a211bc1928cf1051509961f2830c84b7294c7d442559bf638ec2368e4684830b1472b40cf82ca033a11bcf91132e3c3a10bc5dd0a72219a108c4510cf50836181851281e70ee41f780f284170b1411440f987e203e2104ce6f03d23d9a101c08520d107ee81790351719078e25884ab04e107760008cd883b7192c0ed8646838b07147c441db85fa17120e9d00511f9072e2128396838b216478341c395de00dc55840fb81f6029a0d7c57f035d01de02b807704220d2c5b841bf89a62b220d7c47f006d06a669385030e79068e1a0835f08fa11220c9c2fb07d22ffa0c4cfbb0b6a3f0a069c4d901a505de1e583c7068105c613688fd165a)) (q (ReplayFast.packedGroup 6 0xf9a01cc00100ca076483d80930071014e03680358afe015c01a8013001602e48088053014716ec7164053801602e400190110b0e160c02884cb01d615cc829843d00a637d2041c0a3000e1b4c11d885280af15fc02b80358026002c05c800b07b9004e00980350afe289451b40778b6e3e4201ac06d0027160c07580130106002c05c800300ee00d42bc8a370afe0372029c46500a503762dd823b099609747ec8fd71f8e02d6228883a8147001c1f980a281571e541f140838b0600d42c380130caa020c2bf88a7015609a41318236815703747fe4083914e3db201ac58301d6004c00580b90006161c0558083006a178c0ec80228107020c01a40ab801601d40058035046e020e1348fc080ef41ec01140758b6e3eea036c00b1f19004e2bf801300af132c51a85bb1e6d00d60058f6880273cc4005c00b00ae00d2005c013010a002a02bc2890026160c13a40138b06004c144805680c704ec71940578026022c005c00b008b4044701403580ea002a009c5790afe004a015c3931f5900962098f2e8027004c005807f07cd004e009800b08661fd41e640138b0e004c0058f6f1e6e37244d7802507ee33ac693873d088200d2012c175071238b2009c0570b0e018c0098f731e2a3f842dc8044802700ac2c38063001609ac009806d004a00b600f9082804b00947db802d1e11004e0098f7480c702d4031806d1e5e26bc0ba83891c4901d61ea8d9480db16ec00583d5135e380a031c00b00fe4044708402b8056015e87a800a8057015c015817505c2009202bc00b003e0fdc39e81a907760bdc26c80570852034c2398455070a0e4425b807717a6076a015c02b01d2117430c899b08f60a42015c0631e76002c03f90110055018e135800b00fe06fc22e90110c6a30e415c882e808b099c5d440258bc216ec4e140138b723dac7b984071ee1002e0e9800b002600940778e570afe004c73b80131cd6002c0098025010a120466c8e7d0b720b14812902d04c21d5c101813d05ce03f2012c583004a004c0418e56804b004c73580130afe39dc0098025008a0b142dc80631caa40f47254063858a03ac031806d1cd101160098e7d008a002a012c013030e009201ac38509b20cea009c5830026161c01a8075001602ac0778f05001603bc2bf8ef71e2e3c540728f1081df138c39240138b0603bc0058013010a43a413a8d9481df01d407582db0afe161c01a828f1d76065475a8ecb1d8e3b3413481e9058a2c62055c0831d3900d62c1807f006a049c718403580fe15fc03a8587010602ac77b8f17006a3c42055c13f01de002c03a85870156033e8748e20815702ac147808305b609ac09380cf01860afc0b0815f16e62dec2ab83490ca618643278b78824f43a400540ef80ea002c0558083194e161c14790e91bfe04fc067c2db0186436c51c40838122002a03ac00b0b060116022807f09c2336404183830771011600584e100ea15fc00982f7000233642cf8045006e19140c183010309002e093800b075e15fc0098289001603bc0678f8b04d23edc2458fb0819f004c14480ce83a70a2400940cf8026002c0fe81d3019e3b3a0e9c0ef04d2074a0fec00b1f1603bc13681d38026002c7d890410ee640143c88741044e05d411d907b1c4900962c38e5e8027009400981b7811619aa09cc1211c1100962bf8024826b07a42dc8aba824f002c73740ef801603462c38f66804b3cac2c38013004a0dc419b8e5d1e7a3c8403f81e901a2448c77340e584d2122a068c2c5066240e2036c5b904821cda031c5b9159d00d6136848a805b0b14567402580fe0094270859f19b2421423d8037049e0fb41dc845d010500960058e0900ea004e797800b8016380c2bf801300170a240054013804a004c6cf8dad0b061c54773802d0e4a12f420e8db6805b36b46d28db706de36e2012c0170027002c144857f0b0e004c00587151a960dd42c180250e3e128c5648457006a11ec1c0834100da003a012cee7097a009472e813f005a0cbc79b40358116039404e823502720a4a016c8e51e49009675a8e4d08223ac2009c00b0e2a352c1ba8583037e161c016847308f60d041c78013049a002c38a8d4b06ea160c0df8587005a11ec2398341071e004c036800f013a009438f402d8116160c1388457006a0e3c0368013013a003a012c57909b612f438a83a30016161c2bf8d4b06ea160c239838307020d7c009806d048e00441db843107820f4c0ba901a8017160c09a857f004a09d42c3800b005a37dc71c8e1304da379c1ce8e36805b002c09a802504ea161c2bc857f0e2a39ac0168eb51daa0f94210830d1da500b65128f630cca074c7f68ff31e3200b41c688511fdd002e09a802504ea161c2bf800b00c637846f18ded0b7626ba05ed04b0be9018e0688135004a09d42c3800b00c500ae0158abe80c701fc001857f0746008c5c0867108ca018c2bc8e291c5a38bc2dd85191c61002e09a802504ea161c14780d10afe0e8c00584c71c9a26bc72f400b80fe1c540fe857f032a002c74e81b7135e3bda005c4390af215fc00580639d6a3b2c76380ef0615002e09f857f0016018c7b981271fb1018e0df807f04d6288c0318449197a136c22b8341071e0e1451d841f06d228f2031c26b08ca11cc23d8d0d017a0d045238f59081a01b4384878d114a2ddc11381ff00c6) (ReplayFast.packedGroup 6 0xea408641138026364207fcee7099602ca07bc84b1dce132c2bf80b381ee408a027c0b31e7a013c16483aa81ef0f9479b40b3809e02cc7a88025011a114409c80f681673ce479e802f1e5a15fc02b902d209a11446a1844d0bbd00be027802f1e6101b60a58332805f0394790802f00da03fc15883e102ba044c1f0839f016505761d1824f022707c479d40b3861a3d72036c40100d9022e13485930d561e343ee87bf022640ba036c37101ca0ac40458f2f00da380c3378bd3097a0f6c128406d81663cec196802100d900be0278f3101ca3c840728263005e0abc03582b11e723cac79d857508ce057479987bf0cf24134244865d0fc60fba157c06b06e20aba017c26308020f841588f39005e3cea131c04f1e62098c027831884c73cbc07fc3e101fe3cf20a4c04f1e6103de3a490508117098c02a406d81ee40f2027c00b1e5a022c1a182b1009e0394035800b1e423cec79783e10aea3ccc1c583330f861c6c5c68e03033636bc38a8ee706b201b2027c08b01ca01ac0058f211e763cbc79585750a223ccc773838b066605243dc8ea3009e1c6479c8b57033604946d742b388ae18d2045c08b056315f4035408b9e76022c14f802500d615d41598f3307160524136cea3028a380a045c08b053e3cac79e8f3b04d209b479782b11e6a19cc159c0911dcd0ac603585751e6620241ed88148117039403582210116002c20982ae81170884072806b0016022c157c57500a90a7e0728f208117022c0e9429b8ab2123a14bc00b1d790a4e20c8fb485233b342da8ec4851f3f4c2d98fd88503014c6e042758b0e39b2139c6d11f8909c61f0880884db0f844048f3304c715d40354251a0c23cea127c24d1e5d02ce0598f3c849b16dc79a41698cae05a2051c0a31c49091e71585b51c65021e00d8087077a0efc1fc83a4848300dc22587ca843739dc73782ad1ce5044e24482bb022501d603a8faa80ef01dc7c54203944a3e2a0ffc5a11ced07f62e18fbc83f315247c641db9f3216d47c841bd837a3e5a0e9c3e1055e0b4a0dbcbf31d7d06c67f085b51fa506a671985b91c5900fe01f821b090905de2ba8fb882cb16047c9416180160c720afc00b1e5901a60df81a300d201620abc7171d8d019626884d90982019207cc0f91f2505367ef85b91fad03760fc80dc828f184c2e5413f99d63e2a09dc6d7085d04a623384f1187218dc40941278af63ee2090c3111c55044e23387ce821f371c2d98dc88217161471840e58b0e039207ed0b109d903962c080e481f70dfc7c540f98b723e62075c41b138503960358f2c81bb3f3c2da8fda81b3021406e40d58bea40d45a340c1899e0ac205ec08519d501ae035807f00d60234798406b9e6e03941b880c1017a1444773806b1e76036475180451cba352c1f480eb027e065c2c28f21032a2032035c04501d63cbc2dd8e5d07d214444048daf1e6615ec79083291d4641240358022817b039406080eb1e5e02f42dd83df01a902f607280c11e5603ac79785bb07be3cec0228e5d10123ccc2bd80bd1e4103ae3888e028183015c79e80c11d46011472e80eb1e760fa406ac80901a903ae236828081833cf402b80e50182036479d80451cba0fa44048f330af606c479040c19e7a015c07280eb1e5e03041598e5c818303ac79780e50182037425e82b081833cbc1ef8f2b1e7a3cec06087fb1dcd03ae79e8f2b00ae33ac72e83e910123ccc0758f210636024e2fa8147012503ae6758e5d00ae0fa407540ef81be120c06e846f09b20592072cf371e6203bc75184690a860392077cf3101ca16ec6d780ef1e4203e42a1846501be2b44237807304c204f472e904121120a6a07cca371dcd03be07285bb07be03ae2bd88091e6503963358f2e81bb120c22440d58aee3cca068c4cb204502e6134867281270fa4087405580aa024c7a483431e9a16e419b40939e5e01547958093036e02e47988f33071615f479d84670d5621743df844b091208fc1288261132902e604981b71e623ccc164838b10ba119c18b40b38b6a3cd2049c34300af3cf42dc8f3680ab015c32180571e5e024c059857d000215cc02a832307fd02ce1a1857d1e7615741c381571eb604a47778db50042042c75580558ae6414c234841700a9024e7958f331e62022c404808307b60f0430283ba810715cc3e087b70165015e7978f331e563cdc796830700ad013e02782d480db04947514065803e03e40bb83ba80af39741f4880880a716f46e7401380a6004c005808d1f19004e029805700a6004c782405782423882029c05300263c2403d81211c49014e00580b900a6015c032812100da16ec00580b902420d12036c81101561822032c01300a6015c1b882ef1022160c0558f1480af004c773800b0172048470140538b0e014c00580b902423842029c58700263bda019c07b014a044c8664013802600cc7c5403584c20a5a019c06d00ca00d400980531e5e00cc7d98583006a01440098ebf1f6a015c1394033801602e479780530b16014475f818701d600cc4e18fb70afa0b147da902f04d228043c983a70eb2153c07d4033801615fc2c1817501061b4c25e8033006e1ac402f80d480db019400983af0afe3ec43a09005001602e42fa8e6f20223892032c01301a1015e13484650299014e2bc8fac806b004c0058faa802700d40098053011a)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc5898abb0afa098402081291f7100560588015157e347412e8215003e00a41528f9d0b5602342be809b00e900a600f8015016200a414f4075810e07841a88168805334740cd8abf039209747cf8fa10e82402c397874f005215f42b440298b96165c35d8982803f005412e80b1029234740cd801f00520e2c045807503fa3f0462587f50136021c713408b811602341478fd3013616dc7da80871c6100a67dc81531f95007e0f2857d003e07fc0fe838b005205d40c5812083cb15f413941499a3a066c1108b13102226bc1308269029215f40a58ecb11c606ce2328ad11b9905263a0872f00823ef47dd84b51f71010655d81e51626098404681291f8e07a47398ceb008104a63a0872f023b20241c588e30b3211942f587d501a32b446e440418e8240347d68ec3146e07cc7864015808200540d982a4802b01040588015100e1c8c7cf8fa51f3a388c7d3889119aa36fc75e823b028a037c0408232808302c400a804101a2086c100812901163b0c0a28e2881a301d4086808b01a101060588015029202c400a80410bc21d0480686930239097e08a84350259047602e811d1f823ee409b8fbe823b0474068cfcb1fba3f4c7da838b01a105260a4821b9f823ee47df81510626389a0a4c741201a0804094811d84d20472094cecb028a38c208ec6ab02523f22023cfcb1cf609c47da4041802a047405880152016400c12f80a6802b086c0a4857d0436011c14e801502323e741008ebc802b086c328900b200601747d28fa11f3a34547cd8451022e0f0c4308115097e01044d78014853b388c10dc047043615f400fc17503fa007c10090491d8e16cc762421b808e02c42be821b023226bc1e68263811a3b0210dc1cd003e41240e7c9af1be907367168e25055a38a20a4c57d0b55011e0a480470367388c17c8f9c829315f4023812a821b3eb42db8fc481a3114408a40a7843605241f0817910123f12023c0b1008e15f405380d103fa07fc100818b0336060c0c08cdb0476094c1d686f501c2358c3c6900d0219062e0b8818b0eea1f04086c2731aa204320b8c1e9021b051476340d18afa029c408879501a226bc2be8abb039a43a2053c121135e029c0cd82af1b29029e0ae8aba808f15f4053817510221e5402380d18336060c0c0823b04a604341d64047816205d44088795135e029c55d8b1304c2034402381cf0201011e6788047030a08ec12c82dd021b1bd40b84047875a075437a80e106420a9c02340e1869a1ae2068c175162609844088795030e370c0688131021a0aec114823b03060b1c61b90cd01c2427a086c019205a413408683d9097a414421e844b08ca0c3c14e85710ce903460ba8741200a03445fd8dc1146e3c42053c57d016206cc0538cf104c506ce0ba89af03360abc0ba8da11b8209c46e240a7816205d44088795135e061c55d81cd04c60abc0d980a705ba078437a8185047605c2053c347014d0abe14c8df484c736840ba900b2006098c0bc8e2a814f096466d8185058e032c1808365014e028407384630a021ada0e6c079011a0b8c30141719ac62d920a9c26906ce119c055844b108e2652058c0b11a3a09740a986d30b4a19220a9c0b11a3a06ec12e85770aea1694325844b055e37341b382c882570af47cd40b18aea02c2089c40b037605143b740b1825602c47ce8fa51f4602340898ceb1f35044e04685bb0ee226bc3f084651d7a12f42658f07003a044c039412b816215dc0958fbd1f8209a40a9801f20923b044d7846d02e2002458a87bf0bde2caa0a9cfc104d20b0443782368257023416f8ceb058216ec11b8a3704c2099c1348fdd1e2a3b2c0958770823b0b240468ceb058205d451b88110e8226bc11b80ab201a3b2c1308fd91e2a04ac49f411382a60d7408e82cf0132044a058c0b10aee097c0e682e99f4e09a42f182e783b2388a0e6c577039a39e473882bf1cf507360e682e91f7a3f041948ec105ce370a174c20108a20d9c7658dcd05cf06ec1ab8298839b3f747df8fd704d2073212fc2af04be07fc1118e7a84bf0b2412f82df9fae0afc7ec42c99f8207f4111425f83d20fa410082e91d960a3c55d8dcd0336051414c40b1859202c47d185bb0aee0a7a058c2c90aee02c473c8e71098e097c73d40b185aa16ec4378fd701623f6216ac3e10e822da4806836906650b267cd857705833ed47d98fab057f11441b342bd9cda3e8c1328fa0857309a46788fa51f3e02ac2f188470742171c232846b1d7a2b44192846e855f16ac14f42a59f4216dc7cd429f84463e9a14cc76f030105260a48fae81a339bc73b8e5707be0342136cfb106aa3afa131cdd91bb60c0c6eb416f874205ba128c9af1d7908fe2bb85b083e341945fd41df935e3b020dccebb07f639aa0b0cc3d1a863eda0aece2d03d237920a5cfcb01563e3a0a4cfad1f360c0c7d841398eea1e4c52a41178b6e0cd2089c057053103fe15280e481670e8c009405783720b7a027c079022d00be72e8149053e00bc79680570afe013c1a180b301ef004c6d740b3868618ac11f82d104c23b9c79b8f2f2082423c0ef4057809e15fc02b80b301ee03fc100826c81ff058470240f7802636ca059c23f1e7a09842458f3680af15fc02b8f3d099202ca027c02f1e5a013c1a18f2f0c0203dc02783430226380c027857f01fe2fcc16890fb14c2) (ReplayFast.packedGroup 6 0x2c0c3801d1f123e8c7cd85bb0ae626bc8108ebd0052162406c84bd0e96388c08c8e6c8053002c75e85bb0e8240142bb8fa70bea39b41ca8dbe803b005400e800b030e00cc2c480290406025c03f804f2022028a027c4c7009e16ec051838903b2372451585e32092037c24183f4809f3c247d68fb104da0e2c0278dc080530054019807f00521d0480680a105ae3eb46a88e6e806700742bb803300d2080a04bc715014501a604b85bb00d23f6204bcfb500d3053c0ec80a28067005403f801d0066102c0dd81d900d20e5401882d71f2626bc763406980fe028414c82d700633e2c4d78ebe803b00540058175003a1d04805872f0e9e00c47c48f9f1f463e6c7d0812b135e0f0c75e8dbf0b9a13041c38068806305d42b99021001600c487a80a6806305d403f8031005340440e6401d82ea0054005801d1f1204ac4d78ebd02320e546ca401d82ea00540148741201a015c00e809b176e2e041ad845708ca06d41bc8181070e086411f401d802a00a40df807f012e2ba404d8bb709ca027c35a8123023e00740b380d900bd026e0ba801510221e543a0900500fe00cc0189011072a37d452a8e20806301fc0ba8741200a028404d826100623ebc0e98e74806301fc05080310d1a39ba018c07f0066074c0188f8b1e121194568826c8137061c0c79041013639d2050ce7703a63ec204dc68d0411025e03f851b0067372416b8dc0805311744f04015816e00a400a8f8c805302dc014801500663e446de803b002500ce0198f051b7a025619f80128067023445380cf1f1500a605b80151f1200a40198015012a3e3c1c586911f2638841c5907b01e209740cd8f950afa06f204ac0950aea28947c98a370546150c7828ebb08ca0fac6de40959cd60b542ba8a24805300cc00a8f89002a00a47c8801f1f1d00a600a83a300ee3e446de851b04ba3e540fc8028810f39ac0bc8f90806700cc00a80419f1600ee1ab8e20806700cc00a808d027d00ce00a8033011a39ac7c58f911f1e3e241c583031f2615f47cb84670b9e3e54710825d0136021a019c0151cd63e447c485771f2e119c0188352802b005401d8033044202cc6e1403b802a00cc020803b21d23eaa045d0e9002501067138033802a00cc020803b2022160c04581d901e2066c0a78e7b05524202045c583044202cc03ac15b1b8e373481e88a7025a0aec4118da880830054019822101663652019c015008200cc01d90e9040237d2020c01504420102019c015044201e40018033003601060098dc08067005403c80031c4a33ac2bf91231b2a160c0718033047638c471680d51bc900ce06f807909da0294050850d198900a63b8811506e60c3200fc38b0b6e097c4714015803e3e740c380b1002a00a4020801f1f4e0ae46df4029803e005405881871f3a02340148abf1a3a0974369809b03a2075c324868702c6025437a86b307320c841ad82a703863c1a014c01f002a00a475e83891c4500a600f8015005200cc7cd83571c4500ce2dd83b080533e747d2808d0ee211946df802915a208ec155401f802a02c400f803280b701e467880df00b500ce0c3804100663f047dc8fbf0716389c078819b00e72e3440c8b5680b7061483d80a1014a075c1d087510a1a118c254815500b500ce0c3804100660e2c039823b00ea022c38786e91fb9022e76582bf1d9101d6019838b00ea07642f1826104d23f740d985ce80eb38c415f8e2e80e70e2c2df81830336190453340339f920afc7e5401f802a02c40c3801f157e347412e86d3000e07640eb864908be058c04a86f50bba1acc25e82bb07320c841538e2718ee37d200fc01f002a02c4019825300ea01cc76083891c4d01ce7dc807900e6066c0c08dc3074222ec3548285097101ce2be8fbd10de01cc7d58ceb1ce101d611d80750116099c121408b9bea15f40ec80f114563afc5e983cf021101d61298075033603c40c083a1050a15f4716819b011a16ec0458ceb02b20a9c6e0408b8532365203ac23b206609842be80751fae3f1c228838b10ba119406840758afa01d408c85bb007a131c0398fac807b2f4c01e84230cdd01d6046807519d6028a03ace291bca01ce0f88d508067005483d8e27002a060c0cd907b003e02c401980751be900ce046907b0306061c01482c706120dac15a90cd006602942b3855708f215f40b58073018a040c20483bf014501d6133818d0eea1dcc3a190530f2211a405d8d05087a08ac06b844b097a0aec05486b7087e0832024c159019900a60c281d720f633c406f83a1014202943a88155050a14340b58462803f061c0588015003e01042df869300ba00a2020cd1d04ba1b4c003864908be214c04a402984421d044088807135e4034802872f0f2a052c3d98723117e20241c5851f005208ec020819f033a01247e08fbf04d219e404b8639044a02bc2ca404988ca119c1138ecb0d023732020c38b171a166c2cc8fc11fba1264114845116aa101417280488053060c0cd8b8d14cd007e00a80b100ba007c11d825d04a6204440389af0f2a1c8c014819b03020e846b186f50d661aec02088e308ca01d47608dc3050a2b4203ac22716aa09847648ad11b9501067e48b551f7100a63a0872f0ca22c4c55d857d04c20474403872310221e547e48fb91f8e11445aa82110452079c43082e521d5007e0c1819b0ca2)) (q (ReplayFast.packedGroup 6 0x1fc2718018807b36f4025802107aa00f2025c05b00d200f400a828100ea008403f801500ee099c2f1808107fa0bd416c87a7078e156c069804b094d020600a810480ef01fc0ab83fd05ea0b641e383cb01a6115c3d382790c6901d600a824680d300f40108015017a0a0202dc03d1b2a046402d40358042002c1284033957e03a4019803503ae360a02dc9af1b4d014e0cb8430809f00ec22e8abf1a3a03a430c803304ae0bfc2958d830a0e33fc1ab84ee807b36f4010800b1b7e00540278053002a008402d804f1b52002c6ca80750afa03ac01e80dc809f061c0108069082a005402d8081009e3652034c05b004201fc00a8069157e03a430c803305fe14ac6c1850721d213ba034c05b00d2008400580151b2a01dc0408dbe80ef0e8c00a85bd069e15dc03b8fe0810336841f08da9047a373a034c05b1b2a0054027857700d201d66e0801506ae06c41348dcf0ce6371a034c69506ae3c22027c9af20162b0401080151b8236a46e78dcb1b4e087c1ab903d1b8e3734027851c80b7365438a802080b30f84811403f80fe0b5a01dc0e9020e00ca01ac25d019600ca010c0b700423e340108035002a00ec0c483571c4d00ee01080351c4e05140ef402180762afc00a80590042076c0ec8e208043097455f8035002a080401f8021052207646fa403f806a080401f8da680b300ec68e819b006a016402d8ebb011a2aec1458f970afa19946758e6a80b72afc12e80211b79016601a805904020054766808d1a3a066c4088ceb1c9a04d405587d480b300d455f825d004200fe0a28d948043412401084ec807700d400a803f1f3207e40468059209a40b401d81da80b3350c8918f04807f00fc17c8034807f00fc01a8015011a08040348d95048e37d4675904901be016c14c8021216232d408880590b5a10ac2bf839715860502034c015006a02347198e2f205a41342288d43224637fa01fc0151c6600d401f85b91b2a08040468ceb02260eca01fc0151c6600fc11d8096807f40b43c8875f045238bc3b187e0806b00d43ae80691f5600d455f803f03b23eec1e18f8d002a3f0c1a780a880d3005401a8abf007e07640348f8b1f323e44264812c80d3005401a8abf007e07641a78069205a413468e821504ba061c4d78075011a020415a81c70116037c7628ec3003e3af2040c081014a112c61e82f080eb40b4826801500621f446e080df01020294784844b02c101a600a8035157e00fc0ec825d03de34740cd80691f163e647cb8f91013e229c75d8bf31e0901a600a8035157e00fc0ec825d03de146c1a7807504463ed201fce271c42389401a8069007e16f468e8abf042a09740c3808d0756112c05282b5038e037c0e74069806a097404b403f802a38ca01ac0b700d2005401a803f13923e34056907b04760e244088ec10f2a082c05340ad807e3e347d5803500d23eec1e18fab002a2724054c9af0dbe3b04053cbf31e1500fe01a8069014e02a426485bd007e1f847ca403fa0f608ec07881d9099216f41c487e11d9215cc4088c3920a61e541308bed041611947898ad116ba00fa054c5bd09921f840968fd0814f00d403480a11f663e2c22880a720f608ec1be8f0900d20e240db40a79f1611440468015069e3ebc37390511e1212f400c403580d2028400a8fc31f6e3f7c22880a71faa03c40cd907b0476076400a8f99011a0e247668dcf0116102c7d48fcd071640cc01a885c814f023408b8761097a3c5c00cc13100321a741ec40a184b207540c2409f86da0ada034ce2f1c4e0054719833d1c4900761c580ac802b005403f801d0e2201a404dc00b1c4501a60348015003a01fc27081870e22336414484650b3e115c22580bf037e002c710809b0b1203cc1e08e29117e4464202409b89c215f406c866d1bea1ae413382bb02ba40e2034c015003a01fc388800b1c46005400e807f017e13840748cd908ca1c4414485750aee01a401b86bb0b3e112c6f28097047618f441b900d025e38b204bc51b1b2901a67ca8fd71fba064473c401d802a0a2400e404f897a0362019c07f08ba142200ec015003a002c0278f89002a002c2ba857d1f4e061c0198fa50bc21a4c03482e9054901de0ec814e80d3002c7cf805d026d013e00a801d0aea061c2be8033009e01a47c580771f2a3e3c7cb81510716025c3dc83330371025e38c8b5710a23882034c0150aea061c2be803300d22e0423280970b6e026c04f88be81371c5471440979f5a3ecc7da88bf0cf209a42b14069830e00542ba857d006601a42db809b0142061c019807f012e028c0a781d91b2a38bc001815100520f32051d0111c61025e04b8fca814304347e88fd302a23b1408c8e2a813715f404d85331cf6053c0ec8de4813700542ba857d00d216dc04d838b0666027e3df87c30f221c6c52a809f167615f40df8ecb1c6213040d181d90c3e0f442ed409f8f861c6c3df879116763f4a04dcfcb021a025e13485e303b238a2034c1870066002c7d68fb31f6a05441348ebf1b82178c824812502f613b2027c187002a00742ba857d0066178403f8693009e3e2c7ca8f8f1f2e074c0a881b8809f061c019807f0016017402781d300d239cc73c8137008d01a64d7807f046e09a471881190799013e7d68fb3026e3ed2019c07f08ba186412e864b02e61ddc6474029801603f4092401d802a) (ReplayFast.packedGroup 6 0x43c0d580010c2e001400185851812161c0c1828f0b56006c0cc820f03ea0cac18f808d0d7213840fe401b8476098411387930646420c0fe400581ca000400d80ff01ca06ac2c28cdd1812081c0f0819906960a641464001835609142c28d670052000413d82490076060c1168004805306ac6b3800319ba060c1178231033205fc0704021805600e42c08009005a174c0fe40098072039401c8581007200ac05b800906ae3652004c1ab1a3a15ec0d58c0903a2348c0c1823b0b0a33742c38357004200a419f8cf10066012c0048063064e1ae425e8077009a0e2c7dc8ec31e1a01447c7404d80d201746758263011a1c3c7c64009867e08ec2c28199040a07b435c876f097a123403b806900120e2c7fc8edd05da01447f5400980123f047658f1500a23e5a004c04d08da00242f290611f1901de7d38f9f1f4a02d47ce406980ba0134387862f1f190136034804d1dba084c76d40699c9a031c760405d9f8218bc76540298b0e022401440218356060c2c28c090af6161c1ab8021012200a68418029004601fc216809d197a130c2234021829a161c52180f90356060c11d85850042272c8918ceb08a213d402481570fee01441258f1e805700e402e802b00ee03940d58d5880c70c2414183a08057018c034807701ca15ec2c385bb035633746048cf10b0216140788d1d033200cc7d1802b144a3f1c7eb81ed098e1dbc1f086cb145501de2dd875280df05b41d0884080d3018c2dd875301ca161c13085bb035615ec0c1818119e216042c28d1d1f8e08ec0e883a101d63e8c0158fd707920a0c5788a2b0d7611b431c883d0b8d017601c805d00c716040ba405d807216146e0805d0b0e3e6a02ec5811f6a017403e80eb1f6a017413d80e5048a0e84604405d9f62080c07281ab030608ec0048ebf0fa2012660481d1035603c42bd8cf100921c4a004c26b001203b2024c1ab0532037c141804880970f2400240398072011630a808d0f5100e602280551ece16dc7b6840f008a002c7b285751ed60e2c01c8e5f06661ee438c8e11005e15d47b5804b01e215f47b8819b16ae3dca01ccf670b6e3db46dd8e11202200e479040459ede16cc7b685bb1ece27d40228f6909c219bc70840459ede02342dd86151ecd010e00a804500b633941b8805d00d61784017804300c63cec134903d18722c4c3a0900503d6063a031c05b002a0ac202dc073002a08841d180f6808b00542dd80450bf201ca022c0150746093c022805b002a01ac798857505c20c5c00a8f3900fe3ccc1c58371005e08840c387311b5e3a8c87a901101be0702022c015005e0234022405b87460054012405580de0054798806f002a15f4046805500c6383a02ac06f0afe01cc046806f002a01a42bf85750b02119c02d807707161aac42e87bf08961e44244808104762d1c02a8413000e0932040c0150c9619dc32e826104d208d4795407780de15d403ac0151e65016e03780150aea1574046805a80e70054796406f8afe16047b2806f00e6160431f406f8b023d9c039857d0b0201a42ba8f731ed607dc06d844b1eea001c00f8f6c80d301a403780738b023da2037c06900de16047b885750b023dac2be858104263dca037c58100d215fc7b2406980d2005479c406980d201bc04680150afe00bc03990111c0d01ce00a857d0716050c2e7406f80d215fc2be80151e9600540178e0b1eae40440a8873280d305dc00a85751c1a023400a8063a02200ba02fc8091c310026236900d107e1724004405b805e0e2c8088e0c80971b4c00381d900de176422a85fb06be1772023c085202100f601c90108077154c11c4035859a09f43f4403385ba0e8408040319ca611b474a402b9f6a16ec7ec4021811a272a00cc6b900be047a00ac02105120064010800b1f12006400a8021007a00c401980fb00fe40443a0900d005603c40dd8f8b1cd60b0c199402b803200540108031006603ec2b9902100fe40440154033804200c403f90e880630064710402b810e3e2a011c0e700fe157c1594019803200f4011802b004201fc808800b002a291440889af0e363af48248bf3035e00d40cd81dc8057008c00c8021002a00cc018834f01d626fc078907b03b215f42ba819b196a0a4c0158611171a20645d7403381420974074804b20f633fa018c033004201fc0119011003226bc01881d31c9900ce01e802100fe008c8088019209206bc0cd81bb0065008e010800b1c46005400c8063039e006401e80150046018c00a802121ea00d440887950e36008403f8b3b014500d606c8c8b09060a545e14023807a00848248019002a008c14c803b033606ec019802b01d626fc1c5857d00e60a4a019cb1304c209a45688483008d0066010800b002a00640198357028a096c01a40338042002c7118019804201fc00a803301420d5c13f80190097117419c4019802a0084050801905b605141ab807f19d6012c2be805b135e04e41b181b10d2a1d0c17e405b9d8a3b3474e80b91d95012e0108357002a01fc050827f030e065406e89af1c9a3b147668ec91d3a05c435e82c5165d00ce010804b01d2138c019404b8096008403f8ceb00d2016c2ba8df51c5e38c40a88e2880b7005402d8e4d1d9a3b1c0498eca80d300542be8df500b706a44d7404b807a008403f8ceb002a0a64048819b01de030c0fd8e308033))) (q (q (ReplayFast.packedGroup 6 0x4c2bd806b1b76001470880470085001600280e5001a000c018400f956a32f426d848e801b00142c28005001a003c718801701ca2cfc11d8024801b002c71180510041000e0d580030af6002c59f8c090b0a009c008800d009602741cb829b197900860108005001e002c0148e231f363e8c01981971cda0f9401881ab0af61c5407885691e0e016c31386968063005c00240298b020012010c0e5000b00840028009802a057a002c00f001200840188005005100c600a84e3005e0b640354029802a3cf400a80291dcd008602280098042002c7b2809b00160024007822100de212c0e24021804200c40198e5f00ae3d9a018ce1100430884010400f801e3afc0288df4801f003c2c08585052e002c01f838b00761a440368255006600c201fc00f0b0215ec14b803f1db9003e007822101ca0e8c03040718af600d60d5803480d300cc708406180423c8202dcca70a2e2a9202cc0551cbd006e00d808a80af006c03b4053803601d2028c01b21d1012e00d82788093006c67540038036000a021c1bb035e412201ec06104ed00de00a8f66806b002c0924033a022006e046807f003500b60228f668037006c7b480151e6100a6162806e803716142c38f9d1f82049c00d846d00750096236870f00960e1c06b8c108043005479780431e55006e03c802c80270054035400f802a3ad2003c38b06ee0f6c0038e1f1e522f4c01e800e800f0e2c1bc846506ee1aac2368eb50fda000c0038e17173e43a40104007800e43a4808800f9ece0ccc72f40079c020a241374001804a00a40008f71006625840098007034a03d41ed83b508a2163400740018002009401480330aee03d4273801a805315ec0004013800e00940008081002615ec7b14013800215ec009401b8aea085a009c025006603d41ed80010aee02247be801300f6015c043811b003604f40b786bf02aa3ada009c02501ca00cc0448f68800f00940484001800200a401b80350cc6001c040801306e2016c6d940378102001c7954035806a00a600083710121001e0008371002a0242000c007010200047b2801506863cfc02d8f4880030094003803312c203d41ed8000804b02040048019802a3caa003c07b000e03d40d283c701ca161c01290a319d60d6c08d853b0b021022003c0e500322afc0e88085000d006604080e50b0a212c0c38069005200dc00b8b3f0356160487986dd013201440248019097a024402c8082806f0394012808480531614072802500d20394425800b170216042728bb708b600a401b847500921fec0d185d50ba20e6c038805280d303946048016805312342728bb7214600a422b835b011e123a012c1d1004900ce4258f67012200cc70b8b8108ca01f487a8e5e806738040488f67084e01746788e1f0066386c2a182a300aa11946f983eb1cbd00ce378813b00660b3c359871d0da612f40348f708123212c0488081012a109a048c0911ec9001e8518029000e1b4c12e845f0af6192435986f50cad024604882e701c9024642580e518123662047c6fb0d71021e16582cf02dd0216851835a8107390c7208e451c6a37e43ff8e3e81030b445e0884b1c05017e0058f648003000402f405980020162036c00100d901f600082d280ef00040e940758002020a039c001101101be000873680d300043f040678002408a031c001205901860308f7707ca3de2030c3e907c23dea02ec0010d81015600082d480a3039413a837100a236840d58b3f181203c42c286dd013a037c0478cbd01ce127a028c00104ea039400b857b035603c42c285730f8237ac6f886ab1bd100a685183a10051013e0008572809b00bc02680150b02397a026c03900aa0144026868d1d2d013602a8051005e013473c804f099e1b82027c04f00723a240608e8480ab015473c800100ba03a425e845d007240b400080c91cf9015602a802e80bb013c735405580aa01fc8748dec80ab00e473e804f1cd60004403881b05f61e5400a8e5f041608ec0d680550392061202ac0010d7a172c3098e7280a3000402780391d023a4474682c500aa39e435e8b1f100e00bc3c8881b002a082c72f823b00a205f40d681c9028e3a2a02ac001009e3a0402680e51cbe1cdc81e8e5105423a3a027c0351cbe02dc072404d8072013a025c26b0fe500e60058e6d0072161401c857b007201340258055007e3a4a02ac00101ca002c2c5880911c60f7c00b803103560492025c001009600e4072800b1d1e15cc2bd8da30f823a2c0d5812507160684728405181ca06ac6d1404d8b0200e2025c00b1cda00e42bd807f19b21194739803b8002238a01cce5f006b0054017402d80fe098a015c0731ec900a60378180804b069c0c0402187c23d9a00dc6d703ae09640998304801f41246f94005802a0d0a000c001002a003c00285bb06290016000801508020012007c001000a00541a18f2f001e000400a85bb066d003e0008005002a01ac00d8daf0afa01d41b88015005e3cac1a1824f1e7600847518035050e018406f8f3900ce084c006800f1e6208540f181cb06c2380a010c01506863cec03a824f02a20a1c79c401b80020014004c0150686010c797400580020054012800500020054016802e800b001402a89ca800b000400a808d0cd60154075400180720024000858101b9000601c85810072008407280090056) (ReplayFast.packedGroup 4 0x3e1ea80150716397c0c98f6e80130f0c00e400580d60a24035800700123e44002806b006a005a004c007002a3db2003c00f0b02003c2be8011001e15d47b580090042013c3e08006801f0024007828900d500861758011802a004a004c00900be0394144800f801600440078021002a3d92010c01102bd003e0728011001e002c7d48f8900423c1c0318791041608ec83d8e228043002c00880199096388a008c011003200140728071002d004600c801100c200dc0108005008e00a2010c01500b10046008802f002a0112008c0050022019416c40199e56010400c8f63004200647b183df02c900860398824801f004c05b80130002002c0108025006216140d58b3f01e201c4011842d013a003a018c013002a00c41ab80331ece00e400a800b00ae3d92018c013005300547084027802a3d8a012c021002600542bd85770aea293428d823b05c23dc4031875f004a2a941208ab4804b005400584bd09c23d9c033803d1c2a00447094021804a0bcc0108012804b004c00a800b004a16047b38f65002a015c72f80331b2500960128013002e005400585891ec600347b24025802600542c285770042076407890a9038e08742ed83d11ec6001426083d6804300542134013805e00cc7014011801a004400585888023004c2c28068801b)) (q (ReplayFast.packedGroup 3 0x34740d58dbe8003000c0028f9b1f3a001c7d2845100c6413461e8f0700020eac7d44007943e388a001c007005e0054001800b1eca001c72f80570059001e0198007002a380a003c0331c22000e2c0800700d60a240018009000e00340134007800e00262bd8002800f002c01540038006002c00380331c45001e001800b1f46000c0058e6d000e3e841328f9b000b0144711400380060024002800f00a23eb2007c0330cfa39ca004ce290007000c1c580051c5a064c0298de507860124712400380d6001400783d50716000c5f9805100123c240268193006a376a004c38b0d3200240268e5a800700140078003002d) (q (ReplayFast.packedGroup 2 0x7c7e94007802a000c002800100ba042c70840058b0e004c00a80051c22006c6dd4005802600547088013002a1d747b8804f20a6000c42580511dee1d347b3400380063cc400a8f69000a000c0038e7100aa3eac0288e26800f000c0198e26800b161c000cf2d000600140008007003208ca003c0151eca) (ReplayFast.packedGroup 1 0x9801505d6004c0038033002a000c002800100ba002472f8055008a00da004c0050002000c2bd81ab00a203c42c28fb51f96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31001 : (runProg 6 (evenMask 217) (s31001,get4 s31001 0) p31001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h115
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s31001 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1210 32),Z5185,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,Z5816,Z2024,Z2024⟩,⟨Z2821,(R (R Z6946 u6 6) u18 18),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z4734,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1402,Z5296,Z1402,Z1402⟩,⟨Z2230,(R Z6074 u6 6),Z2230,Z2230⟩,⟨Z3078,Z7120,Z3078,Z3078⟩⟩,⟨⟨Z647,Z4925,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5453,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z6436,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3262,Z7420,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5076,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u115 Z1799 115),Z5669,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6692,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3515,Z7624,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3821,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R u112 Z2064 112),Z5848,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2870,(R (R (R Z6971 u6 6) u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4766,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1430 32),Z5334,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6162,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3119,(R Z7307 u18 18),Z3119,Z3119⟩⟩,⟨⟨Z668,Z4972,Z668,Z668⟩,⟨(R u96 Z1601 96),Z5529,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R (R (R Z7489 u18 18) u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5108,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R Z1870 u98 98),Z5697,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u115 Z2661 115),(R (R (R Z6736 u4 4) u21 21) u85 85),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3579,(R (R Z7655 u21 21) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3854,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1330 u10 10),Z5251,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2122,Z5871,Z2122,Z2122⟩,⟨Z2985,(R Z7010 u6 6),Z2985,Z2985⟩⟩,⟨⟨Z541,Z4824,Z541,Z541⟩,⟨Z1478,Z5370,Z1478,Z1478⟩,⟨Z2302,Z6280,Z2302,Z2302⟩,⟨Z3166,(R (R Z7336 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z736,Z5029,Z736,Z736⟩,⟨(R u32 Z1639 32),Z5560,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2457 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,(R Z7515 u18 18),Z3427,Z3427⟩⟩,⟨⟨Z1037,Z5139,Z1037,Z1037⟩,⟨Z1924,Z5740,Z1924,Z1924⟩,⟨Z2748,(R (R (R Z6821 u4 4) u21 21) u85 85),Z2748,Z2748⟩,⟨Z3649,(R (R Z7671 u21 21) u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z3871,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1360,Z5269,Z1360,Z1360⟩,⟨(R u74 Z2181 74),(R Z5996 u4 4),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u115 Z3030 115),Z7098,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R u74 Z594 74),Z4899,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1521 32),Z5399,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,(R (R (R Z6353 u18 18) u21 21) u85 85),Z2338,Z2338⟩,⟨Z3210,Z7392,Z3210,Z3210⟩⟩,⟨⟨Z772,Z5057,Z772,Z772⟩,⟨(R u96 Z1656 96),Z5582,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z6608,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,(R Z7563 u18 18),Z3454,Z3454⟩⟩,⟨⟨(R Z1145 u85 85),Z5164,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1990,Z5766,Z1990,Z1990⟩,⟨Z2787,(R Z6885 u6 6),Z2787,Z2787⟩,⟨Z3703,(R (R Z7687 u21 21) u85 85),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3767,Z186,Z186⟩,⟨(R u32 Z1218 32),Z5192,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,Z5825,Z2028,Z2028⟩,⟨(R u115 Z2831 115),(R (R Z6951 u6 6) u18 18),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u65 Z450 65),Z4744,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,Z5301,Z1407,Z1407⟩,⟨Z2237,(R Z6092 u6 6),Z2237,Z2237⟩,⟨Z3092,Z7127,Z3092,Z3092⟩⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨(R u32 Z1573 32),Z5487,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6448,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7426 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z941,Z5081,Z941,Z941⟩,⟨(R u34 Z1820 34),Z5680,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u115 Z2626 115),Z6708,(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3540,(R (R Z7634 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z277,Z3827,Z277,Z277⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5227,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5856,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2888,(R (R (R Z6976 u6 6) u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4774,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1444 96),Z5339,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3130 u57 57),(R Z7313 u18 18),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4994,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u96 Z1606 96),Z5537,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R Z7499 u18 18),Z3384,Z3384⟩⟩,⟨⟨Z1017,Z5114,Z1017,Z1017⟩,⟨Z1885,Z5706,Z1885,Z1885⟩,⟨Z2671,(R (R (R Z6781 u4 4) u21 21) u85 85),Z2671,Z2671⟩,⟨Z3616,(R (R Z7659 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z310,Z3858,Z310,Z310⟩,⟨Z1338,Z5256,Z1338,Z1338⟩,⟨(R (R Z2135 u97 97) u121 121),Z5934,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7034 u6 6),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z554,Z4854,Z554,Z554⟩,⟨Z1499,Z5377,Z1499,Z1499⟩,⟨Z2312,Z6290,Z2312,Z2312⟩,⟨Z3179,(R (R Z7340 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z740,Z5035,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5564,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z6516,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,(R Z7531 u18 18),Z3433,Z3433⟩⟩,⟨⟨Z1095,Z5143,Z1095,Z1095⟩,⟨Z1954,Z5744,Z1954,Z1954⟩,⟨(R Z2755 u50 50),(R (R (R Z6825 u4 4) u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3663,(R (R Z7675 u21 21) u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z386,Z3876,Z386,Z386⟩,⟨Z1375,Z5273,Z1375,Z1375⟩,⟨Z2204,(R Z6008 u4 4),Z2204,Z2204⟩,⟨(R u115 Z3034 115),Z7105,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z616,Z4907,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5405,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R Z6384 u18 18),Z2342,Z2342⟩,⟨Z3233,(R Z7400 u18 18),Z3233,Z3233⟩⟩,⟨⟨Z777,Z5061,Z777,Z777⟩,⟨(R u34 (R u2 Z1725 2) 34),Z5597,(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,⟨(R u112 Z2482 112),Z6640,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3463,(R (R Z7571 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z1167,Z5168,Z1167,Z1167⟩,⟨Z1996,Z5772,Z1996,Z1996⟩,⟨Z2796,(R Z6894 u6 6),Z2796,Z2796⟩,⟨Z3710,Z7709,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3774,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5200,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5832,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R (R (R Z6959 u6 6) u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z489 74),Z4751,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1411,Z5305,Z1411,Z1411⟩,⟨Z2241,(R (R Z6121 u21 21) u85 85),Z2241,Z2241⟩,⟨Z3104,Z7151,Z3104,Z3104⟩⟩,⟨⟨Z658,Z4934,Z658,Z658⟩,⟨(R u32 Z1577 32),Z5502,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7430 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z967,Z5087,Z967,Z967⟩,⟨Z1853,Z5686,Z1853,Z1853⟩,⟨Z2647,(R (R (R Z6717 u4 4) u6 6) u18 18),Z2647,Z2647⟩,⟨Z3559,(R (R Z7638 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z287,Z3831,Z287,Z287⟩,⟨Z1286,Z5233,Z1286,Z1286⟩,⟨Z2079,Z5861,Z2079,Z2079⟩,⟨Z2946,(R (R (R Z6980 u6 6) u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4789,Z522,Z522⟩,⟨(R u96 Z1451 96),Z5357,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z6260,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7318 u18 18),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5001,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1629 32),Z5541,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3392,(R (R (R Z7505 u18 18) u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z1025,Z5128,Z1025,Z1025⟩,⟨(R (R Z1897 u5 5) u33 33),Z5714,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),(R (R Z6797 u4 4) u18 18),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3620,(R (R Z7663 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3862,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u74 Z1343 74),Z5260,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u34 Z2144 34),(R (R Z5956 u4 4) u6 6),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2999,Z7060,Z2999,Z2999⟩⟩,⟨⟨(R Z562 u67 67),Z4864,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1511,Z5389,Z1511,Z1511⟩,⟨Z2326,(R (R Z6304 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3184,Z7347,Z3184,Z3184⟩⟩,⟨⟨Z749,Z5040,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5570,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2469 48),Z6576,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3439,(R Z7543 u18 18),Z3439,Z3439⟩⟩,⟨⟨Z1134,Z5147,Z1134,Z1134⟩,⟨Z1966,Z5749,Z1966,Z1966⟩,⟨Z2775,(R Z6833 u4 4),Z2775,Z2775⟩,⟨Z3672,(R (R Z7679 u21 21) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z400,Z3880,Z400,Z400⟩,⟨Z1383,Z5286,Z1383,Z1383⟩,⟨Z2214,(R Z6022 u4 4),Z2214,Z2214⟩,⟨Z3044,(R (R Z7111 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z628,Z4914,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5412,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3248,(R Z7407 u18 18),Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5065,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z6660,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3501,(R (R Z7575 u21 21) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R Z1196 u85 85),Z5174,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2007,Z5784,Z2007,Z2007⟩,⟨Z2803,(R Z6899 u6 6),Z2803,Z2803⟩,⟨Z3716,Z7727,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1242 96),Z5204,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z5837,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2865,(R Z6965 u6 6),Z2865,Z2865⟩⟩,⟨⟨(R u74 Z497 74),Z4761,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1420 32),Z5312,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6146,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7172,Z3109,Z3109⟩⟩,⟨⟨Z664,Z4950,Z664,Z664⟩,⟨(R u32 Z1581 32),Z5521,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3324,Z7442,Z3324,Z3324⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5101,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1866 u98 98),Z5692,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6722 u4 4) u6 6),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3566,(R (R Z7642 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3847,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5247,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5866,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6990 u6 6),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z535 u9 9),Z4816,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z6272,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7330,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z714 74),Z5015,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1633 32),Z5547,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,(R (R (R Z7509 u18 18) u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1030,Z5134,Z1030,Z1030⟩,⟨(R (R Z1918 u97 97) u117 117),Z5730,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2692 49),(R (R Z6804 u4 4) u18 18),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3642,(R (R Z7667 u21 21) u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3867,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u74 Z1350 74),Z5264,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2168,(R (R (R Z5981 u4 4) u21 21) u85 85),Z2168,Z2168⟩,⟨Z3018,Z7071,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u10 10),Z4881,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1516 u85 85),Z5394,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2332,Z6336,Z2332,Z2332⟩,⟨Z3201,Z7375,Z3201,Z3201⟩⟩,⟨⟨Z767,Z5046,Z767,Z767⟩,⟨(R u96 Z1652 96),Z5575,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z6588,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3447,(R Z7551 u18 18),Z3447,Z3447⟩⟩,⟨⟨Z1140,Z5153,Z1140,Z1140⟩,⟨(R Z1976 u98 98),Z5760,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6858 u4 4),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3684,(R (R Z7683 u21 21) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z3884,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1396,Z5291,Z1396,Z1396⟩,⟨Z2225,(R Z6044 u6 6),Z2225,Z2225⟩,⟨Z3054,(R (R Z7115 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R Z642 u5 5),Z4919,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u96 Z1556 96),Z5416,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),Z6422,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,Z7415,Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5069,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5660,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6672,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3509,Z7601,Z3509,Z3509⟩⟩,⟨⟨(R Z1200 u85 85),Z5181,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,Z5801,Z2017,Z2017⟩,⟨(R Z2813 u51 51),(R Z6924 u6 6),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3758,Z7819,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3763,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1212 32),Z5186,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z5817,Z2025,Z2025⟩,⟨Z2822,(R (R (R (R Z6947 u6 6) u18 18) u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),Z4737,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2231,(R Z6076 u6 6),Z2231,Z2231⟩,⟨Z3080,Z7123,Z3080,Z3080⟩⟩,⟨⟨Z648,Z4926,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5459,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),Z6440,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7421,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5077,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u115 Z1808 115),Z5670,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6696,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3528,Z7627,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3823,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1255,Z5223,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z5849,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2878,(R (R (R Z6973 u6 6) u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4768,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1431 32),Z5336,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6168,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3120,(R (R (R Z7308 u18 18) u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z669,Z4973,Z669,Z669⟩,⟨(R u96 Z1602 96),Z5530,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7495 u18 18),Z3337,Z3337⟩⟩,⟨⟨(R Z1014 u4 4),Z5109,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1871,Z5702,Z1871,Z1871⟩,⟨(R u115 Z2662 115),(R Z6740 u4 4),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3613,(R (R Z7656 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z300,Z3855,Z300,Z300⟩,⟨(R (R Z1333 u10 10) u18 18),Z5252,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5872,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2988,(R Z7013 u6 6),Z2988,Z2988⟩⟩,⟨⟨Z542,Z4843,Z542,Z542⟩,⟨Z1482,Z5372,Z1482,Z1482⟩,⟨Z2305,Z6282,Z2305,Z2305⟩,⟨Z3168,(R (R Z7337 u21 21) u85 85),Z3168,Z3168⟩⟩,⟨⟨Z737,Z5030,Z737,Z737⟩,⟨(R u32 Z1640 32),Z5561,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2458 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3428,(R Z7517 u18 18),Z3428,Z3428⟩⟩,⟨⟨Z1038,Z5140,Z1038,Z1038⟩,⟨(R u34 Z1930 34),Z5741,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2749,(R (R (R Z6822 u4 4) u21 21) u85 85),Z2749,Z2749⟩,⟨Z3651,(R (R Z7672 u21 21) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z3873,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1363,Z5270,Z1363,Z1363⟩,⟨(R Z2183 u98 98),(R Z5998 u4 4),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3031,Z7099,Z3031,Z3031⟩⟩,⟨⟨Z600,Z4900,Z600,Z600⟩,⟨(R u32 Z1522 32),Z5401,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,(R (R (R Z6354 u18 18) u21 21) u85 85),Z2339,Z2339⟩,⟨Z3211,Z7397,Z3211,Z3211⟩⟩,⟨⟨Z773,Z5058,Z773,Z773⟩,⟨(R u96 Z1657 96),Z5583,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z6616,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,(R (R Z7567 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1147,Z5165,Z1147,Z1147⟩,⟨Z1992,Z5767,Z1992,Z1992⟩,⟨Z2789,(R Z6888 u6 6),Z2789,Z2789⟩,⟨Z3704,Z7697,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3769,Z187,Z187⟩,⟨(R u32 Z1219 32),Z5194,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2029,Z5827,Z2029,Z2029⟩,⟨(R u115 Z2832 115),(R (R Z6952 u6 6) u18 18),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u65 Z452 65),Z4745,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,Z5302,Z1408,Z1408⟩,⟨Z2238,Z6112,Z2238,Z2238⟩,⟨Z3099,Z7146,Z3099,Z3099⟩⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨(R u32 Z1574 32),Z5488,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7427 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5082,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u34 Z1821 34),Z5681,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2628,Z6710,Z2628,Z2628⟩,⟨Z3553,(R (R Z7635 u21 21) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z281,Z3828,Z281,Z281⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5229,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5857,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2890,(R (R (R Z6977 u6 6) u21 21) u85 85),Z2890,Z2890⟩⟩,⟨⟨Z512,Z4777,Z512,Z512⟩,⟨(R u96 Z1445 96),Z5352,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),(R Z7314 u18 18),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4996,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),Z5538,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R (R (R Z7501 u18 18) u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1018,Z5116,Z1018,Z1018⟩,⟨(R (R Z1893 u5 5) u33 33),Z5707,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2672,(R Z6787 u4 4),Z2672,Z2672⟩,⟨Z3617,(R (R Z7660 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z320,Z3859,Z320,Z320⟩,⟨(R u74 Z1339 74),Z5257,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2136,Z5942,Z2136,Z2136⟩,⟨(R (R Z2996 u114 114) u121 121),Z7055,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z557,Z4860,Z557,Z557⟩,⟨Z1502,Z5378,Z1502,Z1502⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3180,(R (R Z7341 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z741,Z5036,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5565,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),Z6528,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,(R Z7532 u18 18),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z5144,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1958,Z5745,Z1958,Z1958⟩,⟨(R Z2756 u50 50),(R (R (R Z6826 u4 4) u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3665,(R (R Z7676 u21 21) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z391,Z3877,Z391,Z391⟩,⟨Z1376,Z5275,Z1376,Z1376⟩,⟨Z2205,(R Z6012 u4 4),Z2205,Z2205⟩,⟨Z3035,(R (R Z7107 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z618,Z4909,Z618,Z618⟩,⟨(R u32 Z1533 32),Z5406,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2343,(R Z6392 u18 18),Z2343,Z2343⟩,⟨Z3234,(R Z7403 u18 18),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5062,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 (R u2 Z1727 2) 34),Z5603,(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,⟨(R u112 Z2483 112),Z6648,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,(R (R Z7572 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R Z1172 u21 21),Z5170,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2002,Z5775,Z2002,Z2002⟩,⟨Z2797,(R Z6895 u6 6),Z2797,Z2797⟩,⟨Z3712,Z7719,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3793,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5201,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5833,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2841,(R Z6960 u6 6),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z491 74),Z4752,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨Z2242,(R (R Z6122 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3105,Z7159,Z3105,Z3105⟩⟩,⟨⟨Z659,Z4935,Z659,Z659⟩,⟨(R u32 Z1578 32),Z5505,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7431 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u115 Z969 115),Z5091,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1854,Z5687,Z1854,Z1854⟩,⟨Z2648,(R (R Z6718 u4 4) u6 6),Z2648,Z2648⟩,⟨Z3560,(R (R Z7639 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z288,Z3832,Z288,Z288⟩,⟨(R (R Z1302 u81 81) u121 121),Z5234,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨Z2958,(R (R (R Z6981 u6 6) u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z531,Z4791,Z531,Z531⟩,⟨(R u96 Z1452 96),Z5359,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z6262,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7319 u18 18),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5007,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1630 32),Z5543,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,(R (R (R Z7506 u18 18) u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1027,Z5131,Z1027,Z1027⟩,⟨Z1899,Z5720,Z1899,Z1899⟩,⟨(R u49 Z2682 49),(R (R Z6798 u4 4) u18 18),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,(R (R Z7664 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z328,Z3863,Z328,Z328⟩,⟨(R u74 Z1347 74),Z5261,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),(R Z5958 u4 4),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3005,Z7064,Z3005,Z3005⟩⟩,⟨⟨(R Z563 u67 67),Z4866,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1513 u85 85),Z5390,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2327,Z6308,Z2327,Z2327⟩,⟨Z3189,Z7348,Z3189,Z3189⟩⟩,⟨⟨Z761,Z5041,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5571,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6580,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3443,(R Z7544 u18 18),Z3443,Z3443⟩⟩,⟨⟨Z1137,Z5149,Z1137,Z1137⟩,⟨Z1970,Z5751,Z1970,Z1970⟩,⟨Z2776,(R Z6834 u4 4),Z2776,Z2776⟩,⟨Z3675,(R (R Z7680 u21 21) u85 85),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z403,Z3881,Z403,Z403⟩,⟨Z1385,Z5287,Z1385,Z1385⟩,⟨Z2217,(R Z6026 u4 4),Z2217,Z2217⟩,⟨(R u115 Z3045 115),(R (R Z7112 u21 21) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z634,Z4916,Z634,Z634⟩,⟨(R u96 Z1547 96),Z5413,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z6408,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3249,(R Z7409 u18 18),Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5066,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5657,Z1770,Z1770⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6664,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3503,(R (R Z7576 u21 21) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R Z1197 u85 85),Z5177,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2010,Z5785,Z2010,Z2010⟩,⟨Z2807,(R Z6919 u6 6),Z2807,Z2807⟩,⟨Z3719,Z7728,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1244 96),Z5206,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z5839,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,(R Z6967 u6 6),Z2866,Z2866⟩⟩,⟨⟨(R u74 Z498 74),Z4762,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1424 32),Z5328,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z6148,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3113,(R Z7293 u18 18),Z3113,Z3113⟩⟩,⟨⟨Z665,Z4951,Z665,Z665⟩,⟨(R u32 Z1582 32),Z5524,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,Z7475,Z3328,Z3328⟩⟩,⟨⟨Z989,Z5103,Z989,Z989⟩,⟨(R Z1867 u98 98),Z5694,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6729 u4 4) u6 6),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3569,(R (R Z7652 u21 21) u85 85),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3848,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5868,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7005 u6 6),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4820,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z6274,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,(R (R Z7332 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z721,Z5017,Z721,Z721⟩,⟨(R u32 Z1635 32),Z5548,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2436 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,(R (R (R Z7510 u18 18) u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z1031,Z5136,Z1031,Z1031⟩,⟨(R (R Z1920 u97 97) u117 117),Z5731,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2693 49),(R (R (R Z6806 u4 4) u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3644,(R (R Z7668 u21 21) u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3868,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u74 Z1352 74),Z5265,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),(R (R (R Z5982 u4 4) u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7078,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z590 u4 4),Z4885,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1517 u85 85),Z5395,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2333,Z6340,Z2333,Z2333⟩,⟨Z3206,Z7379,Z3206,Z3206⟩⟩,⟨⟨Z769,Z5052,Z769,Z769⟩,⟨(R u96 Z1653 96),Z5576,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6596,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3449,(R Z7556 u18 18),Z3449,Z3449⟩⟩,⟨⟨Z1141,Z5155,Z1141,Z1141⟩,⟨Z1977,Z5761,Z1977,Z1977⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6859 u4 4),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3697,(R (R Z7684 u21 21) u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z3885,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1397,Z5292,Z1397,Z1397⟩,⟨Z2226,(R (R (R Z6053 u6 6) u21 21) u85 85),Z2226,Z2226⟩,⟨Z3061,(R (R Z7116 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4920,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5417,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),Z6424,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3253,Z7417,Z3253,Z3253⟩⟩,⟨⟨Z920,Z5070,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5662,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6680,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3510,Z7608,Z3510,Z3510⟩⟩,⟨⟨Z1201,Z5182,Z1201,Z1201⟩,⟨Z2018,Z5808,Z2018,Z2018⟩,⟨(R u115 Z2818 115),(R Z6928 u6 6),(R u115 Z2818 115),(R u115 Z2818 115)⟩,⟨Z3759,Z7827,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z3764,Z184,Z184⟩,⟨(R u32 Z1215 32),Z5188,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2026,Z5819,Z2026,Z2026⟩,⟨Z2823,(R (R Z6948 u6 6) u18 18),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z447 65),Z4741,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,Z5299,Z1405,Z1405⟩,⟨Z2235,(R Z6084 u6 6),Z2235,Z2235⟩,⟨Z3081,Z7124,Z3081,Z3081⟩⟩,⟨⟨Z650,Z4927,Z650,Z650⟩,⟨Z1570,Z5463,Z1570,Z1570⟩,⟨(R u112 Z2377 112),Z6444,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7423 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5078,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5671,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6698,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3533,Z7628,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z275,Z3824,Z275,Z275⟩,⟨(R (R Z1275 u9 9) u17 17),Z5224,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2067 112),Z5852,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2879,(R (R (R Z6974 u6 6) u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4772,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1432 32),Z5337,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z6240 u18 18),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,(R Z7311 u18 18),Z3121,Z3121⟩⟩,⟨⟨Z670,Z4975,Z670,Z670⟩,⟨(R u96 Z1604 96),Z5531,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),(R (R Z6469 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7497 u18 18),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5110,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1873,Z5703,Z1873,Z1873⟩,⟨(R u115 Z2663 115),(R (R Z6765 u4 4) u18 18),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3614,(R (R Z7657 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z308,Z3856,Z308,Z308⟩,⟨Z1335,Z5253,Z1335,Z1335⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z5879 u6 6),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z2991,(R Z7014 u6 6),Z2991,Z2991⟩⟩,⟨⟨Z545,Z4847,Z545,Z545⟩,⟨Z1485,Z5374,Z1485,Z1485⟩,⟨Z2308,Z6284,Z2308,Z2308⟩,⟨Z3175,(R (R Z7338 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z738,Z5032,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5562,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2460 48),Z6506,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3430,(R Z7518 u18 18),Z3430,Z3430⟩⟩,⟨⟨Z1039,Z5141,Z1039,Z1039⟩,⟨(R Z1948 u6 6),Z5742,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2750,(R (R (R Z6823 u4 4) u21 21) u85 85),Z2750,Z2750⟩,⟨Z3658,(R (R Z7673 u21 21) u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z1364,Z5271,Z1364,Z1364⟩,⟨Z2189,(R Z6002 u4 4),Z2189,Z2189⟩,⟨Z3032,Z7100,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z605 74),Z4903,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1523 32),Z5402,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,(R (R (R Z6355 u18 18) u21 21) u85 85),Z2340,Z2340⟩,⟨Z3222,(R Z7398 u18 18),Z3222,Z3222⟩⟩,⟨⟨Z774,Z5059,Z774,Z774⟩,⟨(R u96 Z1658 96),Z5585,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z6622,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,(R (R Z7569 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z1148,Z5166,Z1148,Z1148⟩,⟨Z1993,Z5768,Z1993,Z1993⟩,⟨Z2790,(R (R (R Z6889 u6 6) u21 21) u85 85),Z2790,Z2790⟩,⟨Z3706,Z7701,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3771,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5197,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨Z2833,(R (R Z6953 u6 6) u18 18),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z486 74),Z4746,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨Z2239,Z6118,Z2239,Z2239⟩,⟨Z3101,Z7148,Z3101,Z3101⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨(R u32 Z1575 32),Z5497,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7428 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5083,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u4 4),Z5683,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2645,Z6712,Z2645,Z2645⟩,⟨Z3555,(R (R Z7636 u21 21) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z282,Z3829,Z282,Z282⟩,⟨Z1281,Z5230,Z1281,Z1281⟩,⟨(R u112 Z2074 112),Z5858,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,(R (R (R Z6978 u6 6) u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z518,Z4779,Z518,Z518⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R Z7316 u18 18),Z3141,Z3141⟩⟩,⟨⟨(R Z695 u6 6),Z4999,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1608 96),Z5539,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R Z6477 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3386,(R (R (R Z7503 u18 18) u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z1019,Z5122,Z1019,Z1019⟩,⟨(R (R Z1894 u5 5) u33 33),Z5712,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2673,(R (R Z6793 u4 4) u18 18),Z2673,Z2673⟩,⟨Z3618,(R (R Z7661 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3860,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u74 Z1341 74),Z5258,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u34 Z2138 34),Z5943,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7056 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z559 u67 67),Z4861,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1505,Z5380,Z1505,Z1505⟩,⟨Z2314,(R (R Z6301 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3181,(R (R Z7342 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z743,Z5038,Z743,Z743⟩,⟨(R u96 Z1646 96),Z5566,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),Z6532,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R Z7538 u18 18),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5145,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨(R Z2757 u50 50),(R (R (R Z6827 u4 4) u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3666,(R (R Z7677 u21 21) u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z392,Z3878,Z392,Z392⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨Z2209,(R Z6014 u4 4),Z2209,Z2209⟩,⟨(R u115 Z3042 115),(R (R Z7109 u21 21) u85 85),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z621,Z4910,Z621,Z621⟩,⟨(R u32 Z1534 32),Z5407,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2344,(R (R Z6401 u21 21) u85 85),Z2344,Z2344⟩,⟨Z3235,(R Z7404 u18 18),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5063,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u34 (R u2 Z1730 2) 34),Z5624,(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,⟨(R u112 Z2484 112),Z6650,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3467,(R (R Z7573 u21 21) u85 85),Z3467,Z3467⟩⟩,⟨⟨Z1191,Z5172,Z1191,Z1191⟩,⟨Z2004,Z5776,Z2004,Z2004⟩,⟨Z2801,(R Z6897 u6 6),Z2801,Z2801⟩,⟨Z3713,Z7721,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z3794,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z5202,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z5834,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2862,(R Z6962 u6 6),Z2862,Z2862⟩⟩,⟨⟨(R u74 Z492 74),Z4757,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1418 32),Z5308,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,Z7168,Z3107,Z3107⟩⟩,⟨⟨Z660,Z4936,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5508,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,(R (R Z6459 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3320,(R (R Z7432 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u115 Z971 115),Z5097,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1863,Z5689,Z1863,Z1863⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R (R Z6719 u4 4) u6 6) u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3561,(R (R Z7640 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z289,Z3842,Z289,Z289⟩,⟨(R (R Z1304 u81 81) u121 121),Z5236,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2084,Z5863,Z2084,Z2084⟩,⟨Z2959,(R Z6984 u6 6),Z2959,Z2959⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4793,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5360,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z6268,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3155 u117 117),(R (R Z7320 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z704 74),Z5013,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1631 32),Z5544,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R (R (R Z7507 u18 18) u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1028,Z5132,Z1028,Z1028⟩,⟨Z1901,Z5727,Z1901,Z1901⟩,⟨(R u49 Z2686 49),(R (R Z6800 u4 4) u18 18),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3637,(R (R Z7665 u21 21) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3864,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1348,Z5262,Z1348,Z1348⟩,⟨Z2165,(R Z5978 u4 4),Z2165,Z2165⟩,⟨Z3006,Z7066,Z3006,Z3006⟩⟩,⟨⟨(R Z564 u67 67),Z4875,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1514 u85 85),Z5391,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2329,Z6320,Z2329,Z2329⟩,⟨Z3191,Z7349,Z3191,Z3191⟩⟩,⟨⟨Z762,Z5043,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5573,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z6582,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3445,(R Z7545 u18 18),Z3445,Z3445⟩⟩,⟨⟨Z1138,Z5150,Z1138,Z1138⟩,⟨(R Z1971 u98 98),Z5752,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2780,(R Z6849 u4 4),Z2780,Z2780⟩,⟨Z3677,(R (R Z7681 u21 21) u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z404,Z3882,Z404,Z404⟩,⟨Z1389,Z5288,Z1389,Z1389⟩,⟨Z2219,(R Z6032 u6 6),Z2219,Z2219⟩,⟨(R Z3048 u121 121),(R (R Z7113 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4917,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5414,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6416,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3250,(R Z7410 u18 18),Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5067,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5658,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6668,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3505,(R (R Z7577 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R Z1198 u85 85),Z5178,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2014,Z5787,Z2014,Z2014⟩,⟨(R Z2808 u51 51),(R (R (R Z6920 u6 6) u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3724,Z7731,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),Z5211,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z5841,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2867,(R Z6968 u6 6),Z2867,Z2867⟩⟩,⟨⟨(R u74 Z501 74),Z4763,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1425 32),Z5330,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z6156,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3114,(R (R Z7295 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨Z666,Z4960,Z666,Z666⟩,⟨(R u96 Z1599 96),Z5525,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,Z7483,Z3331,Z3331⟩⟩,⟨⟨Z996,Z5104,Z996,Z996⟩,⟨(R Z1868 u98 98),Z5695,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u115 Z2659 115),(R (R Z6730 u4 4) u6 6),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3572,(R (R Z7653 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3850,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1311,Z5249,Z1311,Z1311⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5869,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7007 u6 6),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4821,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1472,Z5368,Z1472,Z1472⟩,⟨Z2295,Z6276,Z2295,Z2295⟩,⟨Z3163,(R (R Z7334 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z724,Z5019,Z724,Z724⟩,⟨(R u32 Z1636 32),Z5549,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,(R (R (R Z7511 u18 18) u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z1034,Z5137,Z1034,Z1034⟩,⟨(R (R Z1922 u97 97) u117 117),Z5733,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2698 49),(R (R (R Z6818 u4 4) u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3645,(R (R Z7669 u21 21) u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3869,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u74 Z1353 74),Z5266,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2172 74),(R (R (R Z5984 u4 4) u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7083 u18 18) u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4887,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R Z1518 u85 85),Z5396,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2335,Z6344,Z2335,Z2335⟩,⟨Z3207,Z7384,Z3207,Z3207⟩⟩,⟨⟨Z770,Z5053,Z770,Z770⟩,⟨(R u96 Z1654 96),Z5580,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6598,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3451,(R Z7559 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R Z1142 u85 85),Z5156,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1984,Z5764,Z1984,Z1984⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6863 u4 4),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3699,(R (R Z7685 u21 21) u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z3886,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1398,Z5293,Z1398,Z1398⟩,⟨Z2228,(R (R (R Z6054 u6 6) u21 21) u85 85),Z2228,Z2228⟩,⟨Z3075,(R (R Z7117 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4923,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5430,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),Z6428,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3260,Z7418,Z3260,Z3260⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5071,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1796,Z5666,Z1796,Z1796⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6684,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3512,Z7616,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1206 32),Z5183,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z5813,Z2019,Z2019⟩,⟨(R u115 Z2819 115),(R Z6933 u6 6),(R u115 Z2819 115),(R u115 Z2819 115)⟩,⟨Z3760,Z7844,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,Z3765,Z185,Z185⟩,⟨(R u32 Z1216 32),Z5189,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,Z5824,Z2027,Z2027⟩,⟨(R u115 Z2830 115),(R (R Z6950 u6 6) u18 18),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u65 Z449 65),Z4743,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1406,Z5300,Z1406,Z1406⟩,⟨Z2236,(R Z6090 u6 6),Z2236,Z2236⟩,⟨Z3082,Z7126,Z3082,Z3082⟩⟩,⟨⟨Z651,Z4929,Z651,Z651⟩,⟨Z1572,Z5480,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z6446,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7425 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z936,Z5080,Z936,Z936⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6704,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3536,Z7631,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z276,Z3826,Z276,Z276⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5225,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5855,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2887,(R (R (R Z6975 u6 6) u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4773,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1440 96),Z5338,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6244,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3125,(R Z7312 u18 18),Z3125,Z3125⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u96 Z1605 96),Z5534,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R Z7498 u18 18),Z3341,Z3341⟩⟩,⟨⟨Z1016,Z5113,Z1016,Z1016⟩,⟨Z1879,Z5704,Z1879,Z1879⟩,⟨(R u115 Z2664 115),(R (R (R Z6767 u4 4) u21 21) u85 85),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3615,(R (R Z7658 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z309,Z3857,Z309,Z309⟩,⟨(R u74 Z1336 74),Z5255,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2134 u97 97) u121 121),Z5883,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7032 u6 6),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z548,Z4848,Z548,Z548⟩,⟨Z1498,Z5376,Z1498,Z1498⟩,⟨Z2311,Z6288,Z2311,Z2311⟩,⟨Z3176,(R (R Z7339 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z739,Z5034,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5563,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6512,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3432,(R Z7520 u18 18),Z3432,Z3432⟩⟩,⟨⟨Z1040,Z5142,Z1040,Z1040⟩,⟨Z1953,Z5743,Z1953,Z1953⟩,⟨Z2754,(R (R (R Z6824 u4 4) u21 21) u85 85),Z2754,Z2754⟩,⟨Z3660,(R (R Z7674 u21 21) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z385,Z3875,Z385,Z385⟩,⟨Z1374,Z5272,Z1374,Z1374⟩,⟨Z2203,(R Z6006 u4 4),Z2203,Z2203⟩,⟨(R u115 Z3033 115),Z7103,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R u74 Z606 74),Z4904,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),Z5404,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,(R Z6380 u18 18),Z2341,Z2341⟩,⟨Z3228,(R (R (R Z7399 u18 18) u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨Z775,Z5060,Z775,Z775⟩,⟨(R u34 Z1723 34),Z5586,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2481 112),Z6632,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,(R (R Z7570 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z1155,Z5167,Z1155,Z1155⟩,⟨Z1995,Z5770,Z1995,Z1995⟩,⟨Z2795,(R Z6890 u6 6),Z2795,Z2795⟩,⟨Z3707,Z7708,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3773,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5198,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5831,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2837 u117 117),(R (R Z6957 u6 6) u18 18),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z488 74),Z4749,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1410,Z5304,Z1410,Z1410⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨Z3103,Z7150,Z3103,Z3103⟩⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨(R u32 Z1576 32),Z5501,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7429 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5086,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z5685,Z1851,Z1851⟩,⟨Z2646,(R (R Z6713 u4 4) u6 6),Z2646,Z2646⟩,⟨Z3557,(R (R Z7637 u21 21) u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z283,Z3830,Z283,Z283⟩,⟨Z1283,Z5231,Z1283,Z1283⟩,⟨(R u112 Z2076 112),Z5859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2892,(R (R (R Z6979 u6 6) u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z519,Z4782,Z519,Z519⟩,⟨(R u96 Z1450 96),Z5356,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z6252,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,(R Z7317 u18 18),Z3147,Z3147⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5000,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1628 32),Z5540,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,(R (R (R Z7504 u18 18) u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z1021,Z5127,Z1021,Z1021⟩,⟨(R (R Z1896 u5 5) u33 33),Z5713,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2674,(R (R (R (R Z6794 u4 4) u18 18) u21 21) u85 85),Z2674,Z2674⟩,⟨Z3619,(R (R Z7662 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3861,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1342,Z5259,Z1342,Z1342⟩,⟨(R u34 Z2141 34),Z5951,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2998 u114 114),Z7057,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z560 u67 67),Z4862,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1508,Z5381,Z1508,Z1508⟩,⟨Z2315,(R (R Z6302 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3182,Z7345,Z3182,Z3182⟩⟩,⟨⟨Z747,Z5039,Z747,Z747⟩,⟨(R u96 Z1647 96),Z5568,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),Z6572,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3437,(R Z7539 u18 18),Z3437,Z3437⟩⟩,⟨⟨Z1133,Z5146,Z1133,Z1133⟩,⟨Z1960,Z5747,Z1960,Z1960⟩,⟨Z2774,(R (R (R Z6828 u4 4) u21 21) u85 85),Z2774,Z2774⟩,⟨Z3668,(R (R Z7678 u21 21) u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z398,Z3879,Z398,Z398⟩,⟨Z1381,Z5284,Z1381,Z1381⟩,⟨Z2212,(R Z6018 u4 4),Z2212,Z2212⟩,⟨(R u115 Z3043 115),(R (R Z7110 u21 21) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z622,Z4913,Z622,Z622⟩,⟨(R u32 Z1535 32),Z5409,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,(R (R Z6402 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3236,(R Z7405 u18 18),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5649,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2485 112),Z6656,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,(R (R Z7574 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R Z1195 u85 85),Z5173,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2006,Z5777,Z2006,Z2006⟩,⟨Z2802,(R Z6898 u6 6),Z2802,Z2802⟩,⟨Z3715,Z7725,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z5203,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z5836,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2864,(R Z6964 u6 6),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z495 74),Z4758,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1419 32),Z5309,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6134,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z7169,Z3108,Z3108⟩⟩,⟨⟨Z663,Z4948,Z663,Z663⟩,⟨(R u32 Z1580 32),Z5513,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,(R (R Z7433 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u115 Z980 115),Z5100,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R Z1865 u98 98),Z5691,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6720 u4 4) u6 6),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3564,(R (R Z7641 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z293,Z3843,Z293,Z293⟩,⟨(R (R Z1305 u81 81) u121 121),Z5242,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5865,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2962,(R Z6988 u6 6),Z2962,Z2962⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4797,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5361,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6270,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7325,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z706,Z5014,Z706,Z706⟩,⟨(R u32 Z1632 32),Z5545,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R (R (R Z7508 u18 18) u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1029,Z5133,Z1029,Z1029⟩,⟨Z1906,Z5728,Z1906,Z1906⟩,⟨(R u49 Z2687 49),(R (R Z6802 u4 4) u18 18),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3639,(R (R Z7666 u21 21) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3866,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u74 Z1349 74),Z5263,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2166 74),(R Z5980 u4 4),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,(R (R Z7070 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z565,Z4878,Z565,Z565⟩,⟨Z1515,Z5393,Z1515,Z1515⟩,⟨Z2331,Z6328,Z2331,Z2331⟩,⟨Z3193,Z7350,Z3193,Z3193⟩⟩,⟨⟨Z763,Z5045,Z763,Z763⟩,⟨(R u96 Z1651 96),Z5574,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6584,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3446,(R Z7550 u18 18),Z3446,Z3446⟩⟩,⟨⟨Z1139,Z5151,Z1139,Z1139⟩,⟨(R Z1972 u98 98),Z5758,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6857 u4 4),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3680,(R (R Z7682 u21 21) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z405,Z3883,Z405,Z405⟩,⟨Z1394,Z5290,Z1394,Z1394⟩,⟨Z2224,(R Z6042 u6 6),Z2224,Z2224⟩,⟨Z3052,(R (R Z7114 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4918,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5415,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),Z6418,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3251,(R (R Z7411 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5659,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6670,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3506,Z7597,Z3506,Z3506⟩⟩,⟨⟨Z1199,Z5179,Z1199,Z1199⟩,⟨Z2016,Z5788,Z2016,Z2016⟩,⟨(R Z2810 u51 51),(R Z6921 u6 6),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3756,Z7815,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),Z5217,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z5842,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2869,(R Z6969 u6 6),Z2869,Z2869⟩⟩,⟨⟨(R u74 Z504 74),Z4764,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z5333,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6160,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z7305,Z3115,Z3115⟩⟩,⟨⟨Z667,Z4971,Z667,Z667⟩,⟨(R u96 Z1600 96),Z5526,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,Z7484,Z3333,Z3333⟩⟩,⟨⟨Z998,Z5107,Z998,Z998⟩,⟨Z1869,Z5696,Z1869,Z1869⟩,⟨(R u115 Z2660 115),(R (R Z6734 u4 4) u18 18),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3575,(R (R Z7654 u21 21) u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3852,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1314,Z5250,Z1314,Z1314⟩,⟨Z2110,Z5870,Z2110,Z2110⟩,⟨Z2984,(R Z7009 u6 6),Z2984,Z2984⟩⟩,⟨⟨Z539,Z4822,Z539,Z539⟩,⟨Z1476,Z5369,Z1476,Z1476⟩,⟨Z2300,Z6278,Z2300,Z2300⟩,⟨Z3165,(R (R Z7335 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z735,Z5028,Z735,Z735⟩,⟨(R u32 Z1638 32),Z5558,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3425,(R Z7513 u18 18),Z3425,Z3425⟩⟩,⟨⟨Z1036,Z5138,Z1036,Z1036⟩,⟨(R (R Z1923 u97 97) u117 117),Z5738,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2734,(R (R (R Z6820 u4 4) u21 21) u85 85),Z2734,Z2734⟩,⟨Z3647,(R (R Z7670 u21 21) u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z3870,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨(R u74 Z2178 74),(R Z5994 u4 4),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4892,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1520 32),Z5397,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2337,Z6348,Z2337,Z2337⟩,⟨Z3208,Z7386,Z3208,Z3208⟩⟩,⟨⟨Z771,Z5056,Z771,Z771⟩,⟨(R u96 Z1655 96),Z5581,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6600,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,(R Z7562 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R Z1143 u85 85),Z5160,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1989,Z5765,Z1989,Z1989⟩,⟨(R Z2786 u114 114),(R Z6872 u4 4),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3701,(R (R Z7686 u21 21) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4733,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1400,Z5294,Z1400,Z1400⟩,⟨Z2229,(R (R (R Z6056 u6 6) u21 21) u85 85),Z2229,Z2229⟩,⟨Z3077,Z7119,Z3077,Z3077⟩⟩,⟨⟨Z646,Z4924,Z646,Z646⟩,⟨(R u96 Z1559 96),Z5448,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z6432,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,Z7419,Z3261,Z3261⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5072,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u115 Z1797 115),Z5668,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6686,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3514,Z7619,Z3514,Z3514⟩⟩,⟨⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z5815,Z2021,Z2021⟩,⟨(R u115 Z2820 115),(R (R (R Z6934 u6 6) u21 21) u85 85),(R u115 Z2820 115),(R u115 Z2820 115)⟩,⟨Z3761,Z7849,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31001 ok31001)
