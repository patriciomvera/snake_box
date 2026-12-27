import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s33605 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 819750800968704134) (lf 7379535391378320605224) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023060679) (lf 1107976778603741222) (lf 127008023060679) (lf 127008023060679)) (node (lf 23757471850) (lf 90170288537626) (lf 23757471850) (lf 23757471850))) (node (node (lf 42334217707533) (lf 927848737299611694) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 9372026949020989390894) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849485) (lf 8559928836122088685576) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174915757) (lf 7453376409769309945894) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252833928) (lf 8043681215233716191248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292327) (lf 725157614459142152) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 1107962482066096140) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371723990) (lf 134153975529546) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 85837127663781805736280084) (lf 7527172387765978988572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 10805690382) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 8560172033800502018062) (lf 120410684874907) (lf 120410684874907)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 9150566937645734903848) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 11409825834) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 9002893898167406329882) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 6420151563962208682000) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 9150666024534118629430) (lf 105015105872015) (lf 105015105872015)) (node (lf 6375989263) (lf 6272586614173472079880) (lf 6375989263) (lf 6375989263)) (node (lf 8523472943) (lf 7453367404769078444074) (lf 8523472943) (lf 8523472943))) (node (node (lf 12282175623) (lf 8043483061248158040088) (lf 12282175623) (lf 12282175623)) (node (lf 12416639157) (lf 1157552656710696968) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364932) (lf 7748398199865981878284) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854497302812360888)) (node (node (lf 12819095707) (lf 8043555122140730982430) (lf 12819095707) (lf 12819095707)) (node (lf 1564857) (lf 141303619682324) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 747682203089190932) (lf 14832853197) (lf 14832853197)) (lf 3490079))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 7379508373079091216430) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 1157552660871446598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551554600) (lf 9076897047244492931098) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113809185431687) (lf 7895918111459421437968) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702697) (lf 9150548940839411433544) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 9002776794681489833992) (lf 7583965263) (lf 7583965263)) (node (lf 64329148440629) (lf 9076743933653255077930) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 84628054252200188107194376) (lf 8043681219631762702360) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015911211163) (lf 1157533965281181708) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650899) (lf 9003056020057410568204) (lf 16577650899) (lf 16577650899)) (lf 140754602934462)) (node (node (lf 1351717) (lf 8043681222930297585694) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 747687708901818404) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 945847186716147732) (lf 14967070935) (lf 14967070935)) (lf 3244331))) (node (node (node (lf 7379454317793767399558) (lf 3473789) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 9298077843139431333934) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 15570575464) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150666052579047833768) (lf 127554355527716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361898509) (lf 7379481334988652527632) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950966136852) (lf 9372026966613175435342) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948497) (lf 127552476479496) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 134153572876356) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 6641602571436743295004) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 1157515273717448718) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 8559982882616152113166) (lf 16711885015) (lf 16711885015)) (lf 3449251)) (node (node (lf 1026915284316102788) (lf 7527046293573482151976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747289221) (lf 11007172644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 13153894420) (lf 1827037) (lf 1827037)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 8043681228427855724584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466157489772093634) (lf 882798996258062378) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 8560036932408750424090) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 954870335869190202) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637770743847) (lf 9371864822732938641460) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432077) (lf 738665108095533064) (lf 14027432077) (lf 14027432077)) (node (lf 1135039063198040236) (lf 7748542329347709157414) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 150638596145172) (lf 7600977371862391160848) (lf 150638596145172) (lf 150638596145172)) (node (lf 16577388711) (lf 738678858701897736) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400632852) (lf 8559982881516640485388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050110474928310) (lf 127557442535506) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 121506572230797) (lf 8855419025868775440412) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325175) (lf 91270269943828) (lf 17114325175) (lf 17114325175)) (node (lf 999920078253801626) (lf 9076689875064563744782) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 7527055302971760164908) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125705) (lf 909834887673495620) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 8560181047596826542106) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 5829873768000938803216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855780697969082510) (lf 8043699252721969889338) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 122609439695047) (lf 9002704737087451774984) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161841) (lf 7453376411968333201450) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429708423) (lf 6346436649659320827928) (lf 14429708423) (lf 14429708423)) (node (lf 12416622761) (lf 17248092168) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 7748515293456293724172) (lf 65426781003847) (lf 65426781003847)) (lf 1711438235534524476)) (node (node (lf 14966579343) (lf 7895990176750040891422) (lf 14966579343) (lf 14966579343)) (node (lf 1548473) (lf 738678859909857306) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1044919782924828692) (lf 16980353237) (lf 16980353237)) (lf 3309861))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342130966965354539) (lf 7600878309163263246382) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033081294923) (lf 13288874054) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 7748380198661611896868) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124955787) (lf 6420223621556246741008) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 9371873843126332932172) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 107761266884616) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 134151828045866) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454280) (lf 6346391615862070296604) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 1044923633632083980) (lf 4094124061) (lf 4094124061)) (node (lf 16577650887) (lf 693632409685622798) (lf 16577650887) (lf 16577650887)) (lf 1056889)) (node (node (lf 160532187643941) (lf 8043708244528061857822) (lf 160532187643941) (lf 160532187643941)) (node (lf 46734412161093) (lf 882795697723179044) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 11140382740) (lf 14967038159) (lf 14967038159)) (lf 3506477))) (node (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 8855364992568851546158) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 16510099574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 876587) (lf 7305676356389798494246) (lf 876587) (lf 876587))) (node (node (lf 82209907429036952849072140) (lf 7895990169053459496976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 9372026969911710318676) (lf 16443220149) (lf 16443220149)) (node (lf 6107603027) (lf 6272532573176966791180) (lf 6107603027) (lf 6107603027)) (node (lf 66528440148023) (lf 111063962566726) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194820747) (lf 6862972507520915324956) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091053) (lf 1157518572252381198) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 90169483231246) (lf 14564368537) (lf 14564368537)) (lf 3383707)) (node (node (lf 30239724216359) (lf 7600842277067709333544) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 882796797234806822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826977) (lf 945866977925742612) (lf 1826977) (lf 1826977)) (lf 3293509)))) (node (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9371846801737359360040) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 909820594022334506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 7305676349792728727578) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743109) (lf 927853686511222860) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637770711055) (lf 9371846809433940754486) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738445) (lf 891787497707831304) (lf 14832738445) (lf 14832738445)) (node (lf 1135039062795190444) (lf 9002956955159259398182) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 5704491029) (lf 7896134284241535614992) (lf 5704491029) (lf 5704491029)) (node (lf 16577388711) (lf 765700456466169864) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 90169349013516) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445145505848) (lf 134155988795496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224588) (lf 9372026939125384740892) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516157) (lf 107762944606228) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 9076707889463073259534) (lf 6241869853) (lf 6241869853)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 8855220876281263800364) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 1157552660737228868) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108013067185733798) (lf 111061009776666) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 43432789811215) (lf 7600761199080276983824) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719377) (lf 9371927876426256826426) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728646) (lf 7305658325498614562824) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132506789224625) (lf 9076689890457726533674) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117658348617862) (lf 6641602569237720039448) (lf 117658348617862) (lf 117658348617862)) (node (lf 16711622825) (lf 738678858970333196) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 7748524300655548481548) (lf 135804250415303) (lf 135804250415303)) (lf 16980549821)) (node (node (lf 270367) (lf 7379508364282998194206) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 891801247240732698) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 891802890870751252) (lf 16980353181) (lf 16980353181)) (lf 3227943))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 102815948431499) (lf 7600896323561772761134) (lf 102815948431499) (lf 102815948431499)) (node (lf 1486246157188956235) (lf 1157559258209747018) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803273) (lf 9076563786369625047076) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600770206283894702214) (lf 8043537100045640073232) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 9372062994310682837068) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 7748542312855034740744) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 9002920942854914785348) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 7600770212876601507868) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 1157559254048997388) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 909805195020632078) (lf 5973401625) (lf 5973401625)) (lf 2105593)) (node (node (lf 99517145063557) (lf 8043735266125826129950) (lf 99517145063557) (lf 99517145063557)) (node (lf 178126521434181) (lf 909817295487451172) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 945849385739436052) (lf 14966972575) (lf 14966972575)) (lf 3350935))) (node (node (node (lf 13624270987) (lf 981891930814890000) (lf 13624270987) (lf 13624270987)) (node (lf 12684992683) (lf 9150539919346505515054) (lf 12684992683) (lf 12684992683)) (node (lf 12249052440094493409292) (lf 6272523563778688778248) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15772246187) (lf 9076563787469136674854) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 7600869285471334072336) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098981675520925860) (lf 9372026973210245202010) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7718264915) (lf 693631310173995020) (lf 7718264915) (lf 7718264915)) (node (lf 69826975031351) (lf 127556637229126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981871590655615114) (lf 7895990175650529263644) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 909815644944941070) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 7231889366900686536718) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3195149)) (node (node (lf 161631833538599) (lf 9150368779262130241576) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 909818394999078950) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 1044950569250865172) (lf 1810593) (lf 1810593)) (lf 3227975)))) (node (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 9150512894450206359592) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 1044928582843695146) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 9076563780872066908186) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1117009268907638868) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 9371873831031705026614) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 1098953083653881864) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751503) (lf 9076897053841562697766) (lf 8523751503) (lf 8523751503))) (node (node (lf 46732801155093) (lf 9371873810140984098832) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 1157533965012746248) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 91268860657676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775456441)) (node (node (lf 10551960982613844549658) (lf 8043537107742221467678) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 499761) (lf 115459526115348) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 9003056021156922195982) (lf 8389369933) (lf 8389369933)) (lf 3359007))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 7527172396562072010796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 909835987185123398) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 115459056353306) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014783430656015) (lf 6420178585559972954128) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3288670225) (lf 9150512912042392404040) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 7305676339897124077576) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986896979) (lf 9076707904856236048426) (lf 7986896979) (lf 7986896979))) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 765700456734605324) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068499) (lf 8560235083095773691916) (lf 135804653068499) (lf 135804653068499)) (lf 8523800671)) (node (node (lf 1319071) (lf 9371765731446508404766) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 1044923634571608090) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 765703198936973332) (lf 8523604055) (lf 8523604055)) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654346) (lf 8855337970971087274030) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129207314784459) (lf 1157559258746617938) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063176) (lf 108862657576996) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574514024582) (lf 7600833256674315042832) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1523892) (lf 9150548944137946316878) (lf 1523892) (lf 1523892)) (node (lf 16174948557) (lf 9002956938666584981512) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748852) (lf 9076743947946906239044) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3959676955) (lf 6420223628153316507676) (lf 3959676955) (lf 3959676955)) (node (lf 12685107381) (lf 88520215658510) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 9529622542) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 125906229502117) (lf 9298140884738121613342) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 1044925284308811812) (lf 112713432342661) (lf 112713432342661)) (node (lf 761945) (lf 11408850964) (lf 761945) (lf 761945)) (lf 3473729))) (node (node (node (lf 7453250302387237781643) (lf 927848736225869854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686285) (lf 9371909855430677545006) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849541) (lf 5682236760618164142088) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772262573) (lf 7748515307749944885286) (lf 15772262573) (lf 15772262573))) (node (node (lf 114910844559497) (lf 7896044212248988041232) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639143) (lf 93469293944874) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 891789696731086860) (lf 117661972979906) (lf 117661972979906)) (node (lf 140204444672183) (lf 9002956974950468698186) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15944730714125) (lf 9371765730346996776988) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 1157552657113350158) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 8560054940210190172174) (lf 121510733439131) (lf 121510733439131)) (lf 3244303)) (node (node (lf 127005875314855) (lf 7600878305864728363048) (lf 127005875314855) (lf 127005875314855)) (node (lf 179226167328839) (lf 1044926383820439590) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 1108013059601661972) (lf 2105553) (lf 2105553)) (lf 3195211))))) (node (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 1035927981531660455) (lf 7600959370658021179432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127007083520135) (lf 1157560355305472038) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 7231871359099246788634) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 954870335063883822) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 9372062977818008420398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980237) (lf 9076437670186895654920) (lf 13758980237) (lf 13758980237)) (node (lf 15369609389) (lf 7748524314949199642662) (lf 15369609389) (lf 15369609389))) (node (node (lf 221205) (lf 9150485859658302554128) (lf 221205) (lf 221205)) (node (lf 1564855) (lf 1157503178686709768) (lf 1564855) (lf 1564855)) (node (lf 46734814781461) (lf 9395404812) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371723958) (lf 135253487173706) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85837127663781805736280076) (lf 7822320292945868685340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 17248141326) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253867210) (lf 107761669537806) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490065))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 9150666016837537234984) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 17248370730) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 9076680874462378754074) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 7379382255796850196496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 9372026953419035902006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 7305604282303086018568) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043382935598) (lf 7748515309948968140842) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 14429659271) (lf 7379409281792660979736) (lf 14429659271) (lf 14429659271)) (node (lf 12416639145) (lf 1157559253780561928) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716100) (lf 8560054939110678544396) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9445854497302812229816)) (node (node (lf 14966579355) (lf 6715398556030482104350) (lf 14966579355) (lf 14966579355)) (node (lf 1564849) (lf 135250735710228) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 765696601867108372) (lf 16980353243) (lf 16980353243)) (lf 3178789))) (node (node (node (lf 110512261111943) (lf 3178869) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342104577880981547) (lf 7600869301964008489006) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8560262142083443769480) (lf 1098987171535028294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361843598065704) (lf 134150754304026) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113810124972175) (lf 8043492064049366286352) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 9372026963314640552008) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 9076563770976462258184) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 115460130095146) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393353) (lf 9371864807339775852568) (lf 12416393353) (lf 12416393353)) (node (lf 12550758555) (lf 909815644810723340) (lf 12550758555) (lf 12550758555)) (node (lf 135804653068487) (lf 127552744914956) (lf 135804653068487) (lf 135804653068487)) (lf 2105473)) (node (node (lf 1315079681447624741) (lf 7600977379558972555294) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1663171) (lf 1157516374705487908) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 1044926379994693652) (lf 14967070927) (lf 14967070927)) (lf 3309867))) (node (node (node (lf 7379454317793767399556) (lf 3506557) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 9371864819434403758126) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 17248878696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052578913616040) (lf 134151425392676) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 26939175854089) (lf 7527055287578597376016) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622757) (lf 9372062995410194464846) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 134149546344456) (lf 1728595) (lf 1728595)) (node (lf 66528440377431) (lf 135253084520516) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 102814874558603) (lf 7379472334386467536924) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058205) (lf 747686058359308302) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 9002704740385986658318) (lf 14564384921) (lf 14564384921)) (lf 3482023)) (node (node (lf 1026919682362613892) (lf 8043555127638289121320) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172896167502018) (lf 17248321572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827033) (lf 909835981346619412) (lf 1827033) (lf 1827033)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 8855337967672552390696) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1157532867782803498) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 9076545766473557393434) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 927851487487967304) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 9372026952319524274228) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 747672307484491784) (lf 14832738501) (lf 14832738501)) (node (lf 1080992568731861164) (lf 8560199068592405823526) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1946361877) (lf 7896125277042280857616) (lf 1946361877) (lf 1946361877)) (node (lf 2023607) (lf 1157515273314795528) (lf 2023607) (lf 2023607)) (node (lf 119311307530437) (lf 9002704739286475030540) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 9076897078030818508882) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228684) (lf 9150566931048665137180) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819226783) (lf 141298384551956) (lf 12819226783) (lf 12819226783)) (node (lf 990912328639266970) (lf 108861181181966) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473689))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 7600842279266732589100) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 1157536168062566468) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 9002902905366661087258) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582788) (lf 6198808649475800924176) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 9371864826031473524794) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 9076491713382424199176) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 7748524317148222898218) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14429905055) (lf 6420223625954293252120) (lf 14429905055) (lf 14429905055)) (node (lf 12416622745) (lf 725157614727577612) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 9002893890470824935436) (lf 119311441748167) (lf 119311441748167)) (lf 1711438235534327868)) (node (node (lf 14966841503) (lf 8043564129339985739806) (lf 14966841503) (lf 14966841503)) (node (lf 1548465) (lf 747686059164614682) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1107970178647539732) (lf 14832803997) (lf 14832803997)) (lf 3326245))) (node (node (node (lf 92919001325701) (lf 3277175) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966965370923) (lf 7896026214343152943150) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 58829174317131) (lf 17248600134) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915945) (lf 9076545771971115532324) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198697611) (lf 7379454313390888255504) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686381) (lf 9371900864724097204300) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 7748524298456525225992) (lf 5436416017) (lf 5436416017)) (node (lf 13724918087124272185396) (lf 135251339690026) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1269787) (lf 6420178592157042720796) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1157552656979132428) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 765690004797292558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056881)) (node (node (lf 160532187676709) (lf 8855364983772758523934) (lf 160532187676709) (lf 160532187676709)) (node (lf 1459212463857270853) (lf 1157532867380150308) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 882798990016725012) (lf 17114587351) (lf 17114587351)) (lf 3506485))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 11879686315) (lf 9150512897748741242926) (lf 11879686315) (lf 11879686315)) (node (lf 1679437) (lf 17248993398) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 7453250308979743342630) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849072136) (lf 8855220860888101011472) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 9372062998708729348180) (lf 16443154597) (lf 16443154597)) (node (lf 7718215763) (lf 7748272099076415275020) (lf 7718215763) (lf 7718215763)) (node (lf 69826975260759) (lf 8560235114981610897478) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 120409073901723) (lf 7379481341585722294300) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 882794047180668942) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 7231871352502177021966) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 1324087980348211239) (lf 7822203205952626606120) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670172895966150788) (lf 1157532867514368038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810649) (lf 1044946171204288532) (lf 1810649) (lf 1810649)) (lf 3342661)))) (node (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 9371864816135868874792) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1157536166317735978) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 7748398207562563272730) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 954875284275494988) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154436111) (lf 9371864823832450269238) (lf 3154436111) (lf 3154436111)) (node (lf 8117504253868195217548) (lf 909801896485748744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751531) (lf 9076743931454231822374) (lf 8523751531) (lf 8523751531))) (node (node (lf 5704687637) (lf 8855364976076177129488) (lf 5704687637) (lf 5704687637)) (node (lf 3825655833) (lf 882794046778015752) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 7305658327697637818380) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955257345633878072) (lf 135255500439656) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 6346436652957855711262) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 108862456250388) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 111060204470286) (lf 6241820749) (lf 6241820749)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289417) (lf 9371729710346070769708) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502109321) (lf 1157559257807093828) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 8560235090792355086362) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 7895909104260166680592) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703087) (lf 9372026955618059157562) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 7748380183268449107976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011328954544) (lf 108863060230186) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117659959279768) (lf 7822194189957278826520) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622809) (lf 1157515273583230988) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 9002902897670079692812) (lf 14564384967) (lf 14564384967)) (lf 139104664395965)) (node (node (lf 270365) (lf 8043591150937750011934) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 909815645750247450) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 1044925280483049492) (lf 6376087639) (lf 6376087639)) (lf 3260711))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 8855274920576303972398) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486246157188972619) (lf 1157560357721391178) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803241) (lf 93469494558756) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 6420241635954756255760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856885) (lf 9372081008709192351820) (lf 12550856885) (lf 12550856885)) (node (lf 16174948559) (lf 8560199052099731406856) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 9076707919149887209540) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 8043492070646436053020) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 1157560353560641548) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 945833992576466958) (lf 8120901717) (lf 8120901717)) (lf 2105585)) (node (node (lf 125906229469349) (lf 8043744273325080887326) (lf 125906229469349) (lf 125906229469349)) (node (lf 178126521466949) (lf 1157536165915082788) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 1044928579017981972) (lf 17114587295) (lf 17114587295)) (lf 3375425))) (node (node (node (lf 11476885643) (lf 954870333587488792) (lf 11476885643) (lf 11476885643)) (node (lf 11611234445) (lf 9298113871936450363438) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 7748263089678137262088) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175161517) (lf 93469628776486) (lf 16175161517) (lf 16175161517))) (node (node (lf 114908697059469) (lf 7379517363785671557136) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 9372063014101892137072) (lf 1499191) (lf 1499191)) (node (lf 12470512453668972429395) (lf 747674506507747340) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798732086666477846582) (lf 134153707094086) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 981886983952629915) (lf 8855220867485170778140) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 1157536164438687758) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 7305676343195658960910) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 100617059377319) (lf 9371729708147047514152) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 1157536166049300518) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 1108000964973576212) (lf 1777873) (lf 1777873)) (lf 3293511)))) (node (node (node (node (lf 882795696314450053) (lf 3162467) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168335525) (lf 8855392010868080934952) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 1157552658992398378) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876165) (lf 93468823470106) (lf 1876165) (lf 1876165))) (node (node (lf 112710479093893) (lf 1144046259834699888) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015105904807) (lf 9371900852629469298742) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302214671) (lf 1107960283042840584) (lf 5302214671) (lf 5302214671)) (node (lf 8523751471) (lf 134151559610406) (lf 8523751471) (lf 8523751471))) (node (node (lf 46732801187861) (lf 9372026932528314974224) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 909815644542287880) (lf 3825541145) (lf 3825541145)) (node (lf 990910679573217476) (lf 7231889365801174908940) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905641238745)) (node (node (lf 86441664369572614550798350) (lf 6420241643651337650206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 141301337702420) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 127552879132686) (lf 6241755165) (lf 6241755165)) (lf 3408159))) (node (node (node (lf 1188989885655154697) (lf 3441009) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8560118009301034123400) (lf 8855364991469339918380) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 1157536168196784198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 9003056027753991962650) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014783430770703) (lf 7379409277394614468624) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7583703081) (lf 9371873840927309676616) (lf 7583703081) (lf 7583703081)) (node (lf 999912930287337614) (lf 7453250292487068925960) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 111062083518506) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 9371765728147973521432) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 882794047046451212) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038163) (lf 9002956940865608237068) (lf 14967038163) (lf 14967038163)) (lf 14093889002893308837950)) (node (node (lf 1319069) (lf 8043618172535514284062) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 1157559254988521498) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 882796790993436692) (lf 6376054815) (lf 6376054815)) (lf 3457321))) (node (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438154) (lf 9150485876150976970798) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410282221707) (lf 17248698450) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052579048063144) (lf 111061680865316) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 7895981161854204739600) (lf 1187857) (lf 1187857)) (node (lf 1523894) (lf 9371909873022863589454) (lf 1523894) (lf 1523894)) (node (lf 14027432081) (lf 9076743914961557405704) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 115461874925636) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6107160603) (lf 7379454319987958022172) (lf 6107160603) (lf 6107160603)) (node (lf 12685107373) (lf 725164211931660302) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 7231817309306648477710) (lf 8120901657) (lf 8120901657)) (lf 3318163)) (node (node (lf 125905692565637) (lf 9371927861033094037534) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 1157552658589745188) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 909834881834975252) (lf 761937) (lf 761937)) (lf 3506497))) (node (node (node (lf 1155085) (lf 981891931754414110) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 8855419035764380090414) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980293) (lf 7231763262812585050120) (lf 13758980293) (lf 13758980293)) (node (lf 16175112365) (lf 9002893904764476096550) (lf 16175112365) (lf 16175112365))) (node (node (lf 7674566190327676371080) (lf 7527172381168909221904) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515703) (lf 141303619682337) (lf 1515703) (lf 1515703)) (node (lf 119860996235458) (lf 945832893064839180) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905775308983) (lf 115462277578826) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 7896044218846057807900) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 1098966829294845966) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 93468018163726) (lf 121510733373595) (lf 121510733373595)) (lf 3293455)) (node (node (lf 127004935774343) (lf 8855256902879259574312) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 1157552658723962918) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 15570108436) (lf 1712289) (lf 1712289)) (lf 3244363))))) (node (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 7822320299542938452008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 11141390374) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925349) (lf 7305658335394219212826) (lf 1925349) (lf 1925349))) (node (node (lf 1207006484530069517) (lf 1144021519950659638) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1433647) (lf 9371765743541136310324) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 78074452492296) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 9076689888258703278118) (lf 16980222125) (lf 16980222125))) (node (node (lf 679957) (lf 9298059812248247402512) (lf 679957) (lf 679957)) (node (lf 16577454263) (lf 88519813005320) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 7305604284502109274124) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371592886) (lf 9003056058540317540434) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127663781805736230924) (lf 8043699236229295472668) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 88521021014036) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 7748524301755060109326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391763))) (node (node (node (lf 1171591) (lf 3342691) (lf 1171591) (lf 1171591)) (node (lf 128105521160359) (lf 9372026945722454507560) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 891820489163980868) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 107762474844186) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 7600743184681767469072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780697969082534) (lf 9372062982216054931510) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 114912858300559) (lf 7748326140072920563720) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386739964330030) (lf 9002893906963499352106) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 14429905049) (lf 7895918115857467949080) (lf 14429905049) (lf 14429905049)) (node (lf 12416639129) (lf 1157560353292206088) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 93467883945996) (lf 1761367) (lf 1761367)) (lf 9445854497302006923448)) (node (node (lf 122606218076303) (lf 7379481342685233922078) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 1318932) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 882790193923571732) (lf 14832853149) (lf 14832853149)) (lf 3195173))) (node (node (node (lf 84122371432581) (lf 3342709) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380318609451) (lf 7822230230848925761582) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8560262142083443753096) (lf 1157559257941311558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 135250265948186) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198713999) (lf 8855148803294062952464) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 9298276015816687157320) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 93467615510536) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 9003056036550084984874) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877001) (lf 7896134288639582126104) (lf 14563877001) (lf 14563877001)) (node (lf 855787295844155546) (lf 945844441829752844) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967038151) (lf 134149814779916) (lf 14967038151) (lf 14967038151)) (lf 1056895)) (node (node (lf 1315079681447624741) (lf 8043699237328807100446) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728707) (lf 765702107411333156) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 1098969576328445972) (lf 17114587355) (lf 17114587355)) (lf 3326251))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 11068316686594672459788) (lf 7896134300734210031662) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634004080183119200394) (lf 1157560360539963508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 135250937036836) (lf 1925227) (lf 1925227))) (node (node (lf 82208726765350394861289480) (lf 7600842263873569800208) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443187381) (lf 9372081009808703979598) (lf 16443187381) (lf 16443187381)) (node (lf 63227757764691) (lf 135249057988616) (lf 63227757764691) (lf 63227757764691)) (node (lf 69827109511255) (lf 7748542346939895201862) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 1157516373229092878) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 9076491716680959082510) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 1026919682631049348) (lf 6715398561528040243240) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7822338331541218279556) (lf 765703206922960934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827025) (lf 945864778902454292) (lf 1827025) (lf 1827025)) (lf 3227973)))) (node (node (node (node (lf 106661890015364) (lf 3539285) (lf 106661890015364) (lf 106661890015364)) (node (lf 22542605918217) (lf 9150485872852442087464) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 891806195512819754) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 91269800181786) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 1080973874818842696) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468903) (lf 8855337975369133785142) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 765686706262409224) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063197843628) (lf 111061815083046) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 5704458261) (lf 9371864802941729341456) (lf 5704458261) (lf 5704458261)) (node (lf 12819292327) (lf 747686057956655112) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771155) (lf 9076491715581447454732) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440393833) (lf 134154512400466) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224602) (lf 9298140883638609985564) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325167) (lf 93469293232148) (lf 17114325167) (lf 17114325167)) (node (lf 999919527894007962) (lf 7748542316153569624078) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490073))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 7822203208151649861676) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 945863684692525124) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 9076689881661633511450) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 6420169578360718196752) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 9150566947541339553850) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122609439694991) (lf 84671522357256) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175145169) (lf 8560181056392919564330) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429905031) (lf 7379454317788934766616) (lf 14429905031) (lf 14429905031)) (node (lf 16711622837) (lf 88520081440780) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 9076680866765797359628) (lf 135804250415315) (lf 135804250415315)) (lf 14020102025498824769596)) (node (node (lf 8191210140627843104910) (lf 8855220868584682405918) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 765700457674129434) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 10334978068) (lf 16980353229) (lf 16980353229)) (lf 3162407))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816082665643) (lf 9150404811357684154414) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486237360290627659) (lf 1044946175029739594) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108608430249) (lf 91270471270436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198828687) (lf 7527028265980833103888) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 9371927886321861476428) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 9076689871766028861448) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 108864805060676) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080612379) (lf 6862900449926877265948) (lf 2080612379) (lf 2080612379)) (node (lf 4094074925) (lf 1098955282677243916) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 882783596853755918) (lf 5973401685) (lf 5973401685)) (lf 2105599)) (node (node (lf 99517413531813) (lf 9150512888952648220702) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 891802896977936420) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 891806189405683732) (lf 14967038111) (lf 14967038111)) (lf 3359031))) (node (node (node (lf 10403045515) (lf 900827137522073616) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 9298086850338686091310) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 630578715964833800) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925323) (lf 7748398214159633039398) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849055752) (lf 9371729694952907980816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 9150666042126304673878) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 8559928838321111941132) (lf 6107619411) (lf 6107619411)) (node (lf 69826975260727) (lf 115462009143366) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 120409073868939) (lf 7527055294175667142684) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341815) (lf 891801246435426318) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 7748380186566983991310) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 161631296618535) (lf 7895990182247599030312) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 891803996489564198) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 1098989367538040852) (lf 1810641) (lf 1810641)) (lf 3162439)))) (node (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 7896134297435675148328) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259987013) (lf 945849391041364010) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8560054946807259938842) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 954876383787122766) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510375) (lf 7896134305132256542774) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 945830694041583624) (lf 1695823) (lf 1695823)) (node (lf 7584178255) (lf 115459861659686) (lf 7584178255) (lf 7584178255))) (node (node (lf 29139004497941) (lf 9150512881256066826256) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 1157532865501102088) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 7748380185467472363532) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 135256305746036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551816850933027127310) (lf 7379454321087469649950) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 516145) (lf 141300532297748) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 8560235084195285319694) (lf 8389369941) (lf 8389369941)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160329) (lf 7822230229749414133804) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 1157560357318737988) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 9002956948562189631514) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 6198817656675055681552) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288702993) (lf 9371864833728054919240) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 9076545756577952743432) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7986913395) (lf 7748542331546732412970) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959230598) (lf 7895981166252251250712) (lf 117659959230598) (lf 117659959230598)) (node (lf 1531963) (lf 747686058225090572) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 108861046964236) (lf 16577667287) (lf 16577667287)) (lf 1153060609204125884)) (node (node (lf 270361) (lf 7379517371482252951582) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 945844442769276954) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 1107975676205760532) (lf 6376087583) (lf 6376087583)) (lf 3309863))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082649227) (lf 9371783754641110941742) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416455883) (lf 17248632906) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 7305793448880598712356) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842271574581174410) (lf 7379472327789397770256) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12483739828) (lf 8043744299713359953998) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 111059801817096) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 111063828348996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6107144219) (lf 9371657643955939688476) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 10805673996) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 1044913185855012878) (lf 5973385241) (lf 5973385241)) (lf 3187075)) (node (node (lf 125905424130181) (lf 8855419026968287068190) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747322053) (lf 945846092506480676) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 1098971775351734292) (lf 778333) (lf 778333)) (lf 3408193))) (node (node (node (lf 13624369291) (lf 954870333855924252) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 8855401021365870575662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 8559919828922833928200) (lf 14027432139) (lf 14027432139)) (node (lf 16980467917) (lf 7305793449980110340134) (lf 16980467917) (lf 16980467917))) (node (node (lf 114908697059465) (lf 9371765723749927010320) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396149973103861798) (lf 9372081028500401651824) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 120410953392339) (lf 765688905285664780) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798705064518622036022) (lf 135253218738246) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 981886983818403978) (lf 9371729701549977747484) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309039) (lf 945844441963970574) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 7453250295785603809294) (lf 50033349713947) (lf 50033349713947)) (lf 3293453)) (node (node (lf 96218610196615) (lf 7379508369780556333096) (lf 96218610196615) (lf 96218610196615)) (node (lf 179225630408775) (lf 945847192018108454) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 14093533204) (lf 2105561) (lf 2105561)) (lf 3342663)))) (node (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 8855401018067335692328) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 1157559256062263338) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876133) (lf 7748515301152875118618) (lf 1876133) (lf 1876133))) (node (node (lf 112711552835717) (lf 6198790635077291409424) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 9371909859828724056118) (lf 96218744414351) (lf 96218744414351)) (node (lf 6375989319) (lf 9126969352) (lf 6375989319) (lf 6375989319)) (node (lf 7583948847) (lf 135251071254566) (lf 7583948847) (lf 7583948847))) (node (node (lf 12282224793) (lf 6346382606463792283672) (lf 12282224793) (lf 12282224793)) (node (lf 8120639529) (lf 945844441561317384) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269854716114) (lf 7305676342096147333132) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905641238713)) (node (node (lf 10551960982613844549646) (lf 6862963501421172195358) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 127554154201108) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (lf 3440927))) (node (node (node (lf 1188989886728896521) (lf 3457393) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118009301034107016) (lf 9371873825534146887724) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 945864784204152902) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098120) (lf 9076843004048964386842) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 96216999387275) (lf 7526983229984559317008) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703057) (lf 8855392028460266979400) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 7748398197666958622728) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 8560235099588448108586) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330573028833030774804) (lf 7379535382582227583000) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325099) (lf 1157532865769537548) (lf 12819325099) (lf 12819325099)) (node (lf 135804116164807) (lf 9076743917160580661260) (lf 135804116164807) (lf 135804116164807)) (lf 140754603131070)) (node (node (lf 1319065) (lf 9371783745845017919518) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 10805788698) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 891803990382395412) (lf 6375989279) (lf 6375989279)) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204810) (lf 9371846805035894243374) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314800843) (lf 1157559260223012968) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855486620552901755048) (lf 115459727441956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 9150666037728258162766) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 115457848393736) (lf 16174948553) (lf 16174948553)) (node (lf 1117027413064843444) (lf 9003056050843736145988) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 50031738740763) (lf 8043537106642709839900) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1157509776159227918) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 7305604285601620901902) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 810742502202318980) (lf 9372026940224896368670) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111478853765) (lf 1157559255659610148) (lf 117111478853765) (lf 117111478853765)) (node (lf 729169) (lf 945863679390810132) (lf 729169) (lf 729169)) (lf 3522881))) (node (node (node (lf 24740957921293) (lf 954870334661230632) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992677) (lf 9371927869829187059758) (lf 12684992677) (lf 12684992677)) (node (lf 112713566560397) (lf 7453124191697502322696) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517069) (lf 9076680881059448520742) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252850316) (lf 7600959357463881646096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577405111) (lf 725156514947497992) (lf 16577405111) (lf 16577405111)) (node (lf 119861130453186) (lf 1044912086343385100) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204310192311) (lf 9003056054142271029322) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025421) (lf 8043618171436002656284) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 1157559254183215118) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 7305793436785970806798) (lf 122610245066955) (lf 122610245066955)) (lf 3408145)) (node (node (lf 127005875364007) (lf 9150404808059149271080) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 1098969579348983846) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 16375513108) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293515))))) (node (node (node (node (node (lf 1138823) (lf 3277139) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999046) (lf 7896107275837910876200) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486173319) (lf 17248337958) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876163) (lf 7748380193164053757978) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 900827140340645946) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719399) (lf 7822320306140008218676) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 693629111150739464) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063198040268) (lf 108862791794726) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 679963) (lf 9371846788543219826704) (lf 679963) (lf 679963)) (node (lf 1499303) (lf 725164211529007112) (lf 1499303) (lf 1499303)) (node (lf 64327135043605) (lf 7748326142271943819276) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117028512710705334) (lf 9076843034835289964626) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914386186381) (lf 9371864809538799108124) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292319) (lf 90170758299668) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867162) (lf 8560181040999756775438) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 9372062974519473537064) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 1157533969039278148) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 7748524308352129875994) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582794) (lf 7895891089861657165840) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792729753094504590) (lf 9372080996614564446262) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912858267791) (lf 8559982879317617229832) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 107763548586026) (lf 1974385) (lf 1974385))) (node (node (lf 12282224775) (lf 8043492068447412797464) (lf 12282224775) (lf 12282224775)) (node (lf 16711622839) (lf 10805641224) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 7453367388276404027404) (lf 52232641470535) (lf 52232641470535)) (lf 9445854496202495295672)) (node (node (lf 12819095695) (lf 7600842271570151194654) (lf 12819095695) (lf 12819095695)) (node (lf 2105535) (lf 2105364) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 891797393312530452) (lf 14832804045) (lf 14832804045)) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3211639) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342130966160048171) (lf 7379517380278345973806) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1663051) (lf 1157560357452955718) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 7305658340891777351716) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911371) (lf 6346436645261274316816) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686313) (lf 9372062992111659581512) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 7748515291257270468616) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 127554758180906) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119309428007049) (lf 9372026936926361485336) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 1157540562351046668) (lf 1548349) (lf 1548349)) (node (lf 16577716439) (lf 135249326424076) (lf 16577716439) (lf 16577716439)) (lf 1056893)) (node (node (lf 160531650773029) (lf 7896134291938117009438) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 1157518573728776228) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1107976775717404692) (lf 14967070879) (lf 14967070879)) (lf 3457325))) (node (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 8043708253324154880046) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058123378647646346) (lf 17248977012) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 876619) (lf 7231889380094826070054) (lf 876619) (lf 876619))) (node (node (lf 82209907356971112272592904) (lf 7822203192758487072784) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 9150666041026793046100) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 639588114242846732) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511223) (lf 8560199086184591867974) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102815008776331) (lf 7822194192156302082076) (lf 102815008776331) (lf 102815008776331)) (node (lf 12684992669) (lf 765700456868823054) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 84671925010446) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 1368103) (lf 7379481348182792060968) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1157518573862993958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105567) (lf 13288128532) (lf 2105567) (lf 2105567)) (lf 3260741)))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 9298059825442386935848) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 1157533967294447658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128658297356482) (lf 7231889373497756303386) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 86321394720901) (lf 1144024269602144328) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468879) (lf 9150485880549023481910) (lf 3154468879) (lf 3154468879)) (node (lf 13758931085) (lf 882780298318872584) (lf 13758931085) (lf 13758931085)) (node (lf 1135035764260307116) (lf 8560235097389424853030) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 3557007381) (lf 7822347307946563190800) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322663) (lf 1157516372826439688) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785989) (lf 84671790792716) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 135254024044626) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 9371927859933582409756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 141298653020180) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 8560199055398266290190) (lf 8389369947) (lf 8389369947)) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 7895990184446622285868) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 1044942876494856260) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 108861986488346) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 7379400270195359711248) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 9298140900131284402234) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 7231871349203642138632) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175145137) (lf 9002902914162754109482) (lf 16175145137) (lf 16175145137))) (node (node (lf 100066162573446) (lf 6420241640352802766872) (lf 100066162573446) (lf 100066162573446)) (node (lf 12416524441) (lf 725164211797442572) (lf 12416524441) (lf 12416524441)) (node (lf 14564384979) (lf 107761535320076) (lf 14564384979) (lf 14564384979)) (lf 16980549853)) (node (node (lf 1318945) (lf 9371729702649489375262) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 882794047985975322) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 747687700647411732) (lf 14832738461) (lf 14832738461)) (lf 3211559))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218878664843) (lf 9371765740242601426990) (lf 96218878664843) (lf 96218878664843)) (node (lf 1486246156383649867) (lf 1157552661139882058) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 128108474212521) (lf 7453250307880231714852) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6420178585566483398790) (lf 7895963147455695224848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 9372026965513663807564) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 108860778528776) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 7748542345840383574084) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 7379409283991684235292) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 1098966829160628236) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 891790796242714638) (lf 8120901719) (lf 8120901719)) (lf 2105597)) (node (node (lf 95119098552453) (lf 9371873817837565493278) (lf 95119098552453) (lf 95119098552453)) (node (lf 178125984563269) (lf 1157533966891794468) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 909820588183601172) (lf 17114587343) (lf 17114587343)) (lf 3506487))) (node (node (node (lf 11476787339) (lf 927848735286345744) (lf 11476787339) (lf 11476787339)) (node (lf 11611234469) (lf 9371873826633658515502) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 5682227753418909384712) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925291) (lf 8560054953404329705510) (lf 1925291) (lf 1925291))) (node (node (lf 79724190736521) (lf 7379508356586416799760) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 9372026971011221946454) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718232147) (lf 78074720927756) (lf 7718232147) (lf 7718232147)) (node (lf 65428660084791) (lf 9003056051943247773766) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 837756402579759242) (lf 7600842270470639566876) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341807) (lf 1157533965415399438) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 91268994875406) (lf 16711884953) (lf 16711884953)) (lf 3293449)) (node (node (lf 161631833489447) (lf 8855220874082240544808) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 1157533967026012198) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 13556596756) (lf 2105565) (lf 2105565)) (lf 3211591)))) (node (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 8855364989270316662824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 40136939708425) (lf 1157540564364312618) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9002776804577094483994) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 981897981551394894) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 9150512902146787754038) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302214727) (lf 1044909887320129544) (lf 5302214727) (lf 5302214727)) (node (lf 7584178223) (lf 9003056034351061729318) (lf 7584178223) (lf 7584178223))) (node (node (lf 46731190542357) (lf 9298086833846011674640) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 891801246032773128) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 9076545758776975998988) (lf 134705007206597) (lf 134705007206597)) (lf 136905775456473)) (node (node (lf 10551960966121102983182) (lf 7895963155152276619294) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 499769) (lf 111061479538708) (lf 499769) (lf 499769)) (node (lf 6241820701) (lf 115458251046926) (lf 6241820701) (lf 6241820701)) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 9371765739143089799212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 17248583748) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 9076743924857162055706) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1215997190170869775) (lf 6346391609265000529936) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703085) (lf 8855365006862502707272) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728590) (lf 91268592222216) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7852679251) (lf 8560199070791429079082) (lf 7852679251) (lf 7852679251))) (node (node (lf 117659959279750) (lf 7600842268271616311320) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107371) (lf 1157516373094875148) (lf 12685107371) (lf 12685107371)) (node (lf 122609976631495) (lf 111060070252556) (lf 122609976631495) (lf 122609976631495)) (lf 2089087)) (node (node (lf 270353) (lf 8043600158137004769310) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 1157540563290570778) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 11006148628) (lf 6376054863) (lf 6376054863)) (lf 3326247))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 7600959373956556062766) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455051) (lf 1157552661676752978) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835670185) (lf 107763145932836) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174406) (lf 7527046280379342618640) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1491124) (lf 8855401038958056620110) (lf 1491124) (lf 1491124)) (node (lf 14027432137) (lf 8560235080896750436360) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748884) (lf 8560235113882099269700) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 50031738724379) (lf 6346436651858344083484) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 17248124940) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 1107963581577723918) (lf 8120901705) (lf 8120901705)) (lf 3219847)) (node (node (lf 99517413499013) (lf 9150566932148176764958) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 1157540563961659428) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 1107978974740693012) (lf 778329) (lf 778329)) (lf 3440961))) (node (node (node (lf 13624500363) (lf 900827138461597726) (lf 13624500363) (lf 13624500363)) (node (lf 11879686309) (lf 9150548926545760272430) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082829) (lf 639585915219591176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980467885) (lf 7453367402570055188518) (lf 16980467885) (lf 16980467885))) (node (node (lf 97316510998665) (lf 7600896307069098344464) (lf 97316510998665) (lf 97316510998665)) (node (lf 1396180759832100919) (lf 88520082333708) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 981902380739748034) (lf 882782497342128140) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672215) (lf 8560235117180634153034) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952621706) (lf 7379508363183486566428) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309023) (lf 1044923633766301710) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 7748398200965493506062) (lf 121510733439179) (lf 121510733439179)) (lf 3211535)) (node (node (lf 127005338443943) (lf 7379517376979811090472) (lf 127005338443943) (lf 127005338443943)) (node (lf 179226167279687) (lf 1157540564095877158) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 1099005860212703252) (lf 1777825) (lf 1777825)) (lf 3162443)))) (node (node (node (node (lf 1122439) (lf 3228003) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 9150548923247225389096) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 1157560355573907498) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 8560172040397571784730) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 6346364587667236257808) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105904783) (lf 9371927874227233570870) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302181903) (lf 6125012661583527231496) (lf 5302181903) (lf 5302181903)) (node (lf 7181295663) (lf 7305793452179133595690) (lf 7181295663) (lf 7181295663))) (node (node (lf 14429708441) (lf 7379400274593406222360) (lf 14429708441) (lf 14429708441)) (node (lf 8120639513) (lf 1044923633363648520) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070630109380) (lf 7453250294686092181516) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136904835801273)) (node (node (lf 10671579279) (lf 7527046288075924013086) (lf 10671579279) (lf 10671579279)) (node (lf 1564861) (lf 141302814277652) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 135249460641806) (lf 14832853205) (lf 14832853205)) (lf 3473695))) (node (node (node (lf 1188989886728962057) (lf 3482023) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1400875) (lf 9372026947921477763116) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1044943976006484038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098088) (lf 127553684439066) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 96216999387271) (lf 7600770206279531741200) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 8855401035659521736776) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 8560054936911655288840) (lf 5436465229) (lf 5436465229)) (node (lf 66528306159669) (lf 9002956957358282653738) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10330573028833030774792) (lf 7822320290746845429784) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 891801246301208588) (lf 12819325083) (lf 12819325083)) (node (lf 14430134471) (lf 115458116829196) (lf 14430134471) (lf 14430134471)) (lf 1153061708849987774)) (node (node (lf 1319057) (lf 7600959365160463040542) (lf 1319057) (lf 1319057)) (node (lf 1614019) (lf 17248239642) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 909818389160312852) (lf 8523603999) (lf 8523603999)) (lf 3195179))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944579064422538) (lf 9150503890549486485550) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410416439435) (lf 1157560359734657128) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150634525732254580904) (lf 9003056033251550101540) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854093) (lf 6862972500923845558288) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 9298239990318203011150) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 9003056017858387312648) (lf 14027399313) (lf 14027399313)) (node (lf 1135041811574325428) (lf 127556503011396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6107389979) (lf 6420241642551826022428) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 738678859104550926) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 7748326143371455447054) (lf 14564384969) (lf 14564384969)) (lf 3416479)) (node (node (lf 1026919682631073957) (lf 6420241649148895789096) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907571875973) (lf 1157560355171254308) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194915959185433296928) (lf 1044942872669356052) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 954870334929666092) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 9150666020136072118318) (lf 11611185293) (lf 11611185293)) (node (lf 14832738507) (lf 7748272096877392019464) (lf 14832738507) (lf 14832738507)) (node (lf 16980517037) (lf 107763280150566) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252850312) (lf 7822320286348798918672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639143) (lf 1157502079175065608) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 1098955282677137420) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 127556905664586) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237069837) (lf 9371783744745506291740) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 1107974028549603342) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 7748515294555805351950) (lf 122610245066907) (lf 122610245066907)) (lf 3440913)) (node (node (lf 127005875298439) (lf 9371765736944066543656) (lf 127005875298439) (lf 127005875298439)) (node (lf 113812943986823) (lf 1157559255793827878) (lf 113812943986823) (lf 113812943986823)) (node (lf 942187) (lf 16509747220) (lf 942187) (lf 942187)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p33605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d443a785f90cb619640e690110d2109961aa903f04c90d5681f8b22856f055c5df42658c0a01ec3a68751154a1d4c551874f154e1d0c2fa85ef02c2070413f8a370d220adc1aa8265091e1f1c29187631536218436185950e5905861da83af05e20b5a045c74d0ea62a8c262874f154e166403d8751154a22143a185ef07760ebc8298979012a022c04c818d11ea06dc15e82db001a05940b0904b153e26e449d85b50ab6177c40987630f0203a40568b7ca0a716643a183af074e06cc1ab872d10c61d943cb8183029641461a282daa09f0f3c3f0c6010fc2411642b881aa0871d343a88aa50e9e2a9c3a985f90bde0ee41d782830d121a44304866d0cb2124c1ea86d715361b0c8214bbb8ea61d3c2fc85ef0c3a006434486910cda124a5bec74d0ea62a8c2fc85e707720e9c15484b7149e1a7454c4b238e9a0ebc2f783bb032225e444285f90bce2d445d081791776413c821904520a22c8c0068c4500da01d45be84b318a2126454c505197421d341d785ef077606444bc904b021624ea827c74d075e17bc1dd819112f22d445d08179177641361a182daa09717d41dd83b5003e0522824c74d110a17bc1dd83b5075e412c039800d174206444bc904505e24122825cbbb16a21d342f783af0776063c4bc817917412c8e3a688850bde0eec1da83af174206444bc8b23001a4114178904320930d0c16a50458e9a17d41dd83b51f1a004454d8149022e24ea821cc1d16a21d341dc83af208a2f72591cb510e9a17e41dd83b9075e410c039806d0c5e03f4591820711ea087403e8283146d411e039800ca08b0a0c1318a36a0872ffc3a683b9074e01cc0368c1d16fa0a8c1458a4e96472df43a685f907760ee459180ff01ba23d2820c497189540fe3108f78a07b01b40bb503b833e05c281cc067001940de2fc85f5002e003c2225035807a40ce3d6876b90ae1daa818c0030bde0eec1d78171205f023c0c84fc18f6e3f041fb502d87720e9c0178029054540ae29f901ca05300b480e502780da0032812c2df0395408e3a9874f0cde1a1a810c38102ce06b280fc2c7039a08da2d9c7490a9e16cc2ef501d8782104280ac4d72029406e2f384b8a0330e9c2f381ac82c7058c006501780ce029280ac3d50879404e2b2851ca00b0efc26885c3201e40142fe84550aca0faa59ecb3b167a0ef2808c3d50b4e124a807c59f0b420faa806c7d507393ca63008f29048d401626890050bf9269680680b301622692806c9bf015e295a805c237047a18a41045009877e0fa2803c1cd0479401620f84b2a0070f041ff800ca003019c05048198ece206240ac76110a120160dd85af013e063a3e4c765102a177a238c59904ca11c43e488171009219e43488669fff08ec01784429ffb15ac3924ffb97962f241de4ff98c2a0fa2599c30105b5195e32b872696632ccc59883bc9fef0b1c1b081cd05052f865f08be307793fd6314860e9fe718443074b8b97122e2c1de4ff197ca2f9c1de4fef805e00325c7cb8d171e0ef27f6c44f1ee33dc41244feb86fe0d123bbc77710b21fe27cec6011f3a07b27f4cf210ff13f9e05d8fe58f621de642487789fc70f0c338846888130f042044fe190be1e4a7efc39d107a20fc3ec4ae58c42183a56fc7530e9e1d34572869b15bd2da6146829316d13f762fc83bb0772025c07e4fb99f720fd279ac80f0fe51d663ac8f349fb70a141254fd98516092a7ebc01d01a13f560f68fd383923f467c387ac95db01947c947c58ea61d44576475d8eba1f127e7c75d0fd53f3633584531f973dc41254fc99eb60fd27e3c1f11f8b1d743db4fc38f6e0fe47e0c75d0fe93efe29f802d026d3ef600881e09f771d4c3a886590cb6104c10583f503da3ee63f9880f0f693ede009800c95431d4c3a886390c762a82576c6390c762bb27dac0131e853dde7bb86009f6721243fd4fb18eba1eaa7cdc7530e9e3e6a7d7c3c3002e11f41f54fad85061a227d5c1cb1f533e1c3de4fa78cd23c727d1c7530e9e3e8a7d2c01f001920264078808900f20cc4034fa384de1a227d0c28d048d3e7e3008f9d8f5e216440e4f9b88f61a1a7ccc20f03913e5e14981f09f2b10541fa4f93802e00327c8c11917413e3e30187530ea217e42fa8627087a198a7c6c5f50bde00642914f8b801a09440f24f898a261b5a7c3c8570f453e167b684509e4f3c9c3fd4f8381de007403280d29f0309843444c138cce19a46094f7f8de22a0a7bec30b0e093dee3748ae29ef31d443a782eb0db13dde4118f759ede114a7b9cf55079d3dc63e18f6f901e1ff27b6c7fd0c021d6c4114f6b851a1d5c78f4f699e4a3c7a7b3c7530ea21d345138a230d3627c27b2cf4b05b53d8e032802900193d8624b8f5f88a63d761fc8f5b9e6e1fe27acc4511eaf0f4c7aac7f71ea7215c3f04f518ea21d3429e87009e9f082c0f64f4d809a05227a5c2f303e11d5e3df87570f5e07b27a4c02500193d1e007860d1e8b01947a1c01d00193d06032800c9e7f1ad43004f3d9e46092a79dc60107f23ce640e8f3790b21fba79ac7c104913cce3008f2904953cc642487c09e5f207c3004a438ea21d3c5218a6b0d8a29b2796c53f09f93c7678e8f2b8c023ca63e08f279092207a792c1f11e471efc790c8590f5d3c7e146866904953c76146824a9e370a340f84f19851a306a78bc62d0e05) (ReplayFast.packedGroup 6 0x2b3c0e681d914261a1c31b835518c5177639482bb0e9e1d4c346874d0ea22b4456785dd039a076450986870c6e182432d8c5c8e531d3c3a6875115a22b4c54487970d8a319a331c027001917763a787530d1a09841dc83af05062f7481186110c36317461986350c6e0d461e78265038d0aee3a787530d1a1d343a88ad115a62b3c3a1807b04fe0aec01887930bba198c54483510f2e317457d86350c6e2ad45098055121a0af426680ed0efa1d7c42e87288f2f1d443a786190db1198e3a787530d1a0aec139874d159e17e42f383b9074e198c30c86870cda3d1c15484b714c61a7456446638e9e1d4c346827f0cc51e4e3a8874d15a21d3c56983b5075e1aec36282f115111a463c9885f0f0d0aee3a8874d15a21d3c56982bb0d8a1a4454442bb8e9e1d4c346827f0e9a0ee41da85dd047a0aec50945dd8e9e1d4c346827300f61d3456787430bf2179c1dc83a70c661844343866d0bba261c04a890d036e0af426686ab10821d943c180e9015a0aa425b8a6301662b222eec74d0e9e2b4c3a185ef0bce0ebc1d381b30b3a0d5c39688630eca1e5c0c1814b068a1624555815715990aee3a787530d1a1d443a68ad115a62b3c3a1831d057618dc41d8095130e16741ab85db0e5a177443086ab0ec620f241dc7510e9a2b443a98acf0c6e0aec18e87430bea0eec1da890d099a1aac41d876110a21c4c2ad8149128523d6060800c8d231d3c1da87530d1a09fc1d786bb05e11a3634886050d19198e1da83af05e1198633186030cc1221658c8b15082a2c82020c041001921561dc83b5047208ec0088f428fd308c40f047c7a09600323dcc53f02691eae1ea85228f1f01d400644c98f1204fa0b0c3f7013f0f44045cf530fd9013e3a68751154a1d3c55385f50bde0584027861b0c22186462e86c30a462a6a027c08b0e9a1d4455287530e9e17d42f78687009e027c2a9855715362a441ea851a87370af426686aa813f013c3a9874f01161a1c344874d0bde0eec1d7878f073625e404f8190873705843a68751154a1d4c551874f154e1d0c2fa83bb076a16741ab872d0bb621741cd831d063e1d7c4ff893b10720524355805709922a423c7c74d0ea22a943a78aa70bea17bc35d86c30a3a2a6a2edc3570b3a1c4c396884f042f217c42e404f8ea61d3c04586870d1205843a68751154a2a8c55387430bde0eec1d7804f13fe0c7415d87ab042e1c4c42788510ebe1d8442e883b0d56176c266872d11ea0d5c04b87c6842f085c0e087530e9e022c34386890e9a1d4455288850bf217d41dd83b50a9e154c2ab855b153a2a6c548893b07aa0524825804d0a7e003421d808d05b6094482142178f561d343a98aa3009e27fc15d8751154a0c740b087430bea0eec1da878f0e2617742ad86ab127620ec0a4876100621ee410b47ab809e022c3a9874f0d12098434381610e9a1d445528aa70bea17bc1da83af0d761b0c35e86c515362a1429182f108f60f5416d8fa30cc60cd460d8c4f0cd63cac12443cb8bf20eec1dc83ca8f1f1d343a98aa305761d44552831d0e9e022c343868902c21d0c2fc83bb0772214442a87610ec620ec3dd86ab042e133401888f50797025c08041c5838a0f4a143c3cb038b1fac7d881ca809f1d4c3a7808b0d0e11ac344826102c21d3444287510416013c36b86d90c1e13fc28982dd039a071431482870ea91d6e7e881ee8eab0ee41da83af074e2f82143c1c30f461ea43aa875b0f5a1fa41e981ef17d509963d480bf901e1fa2027c74d009e1d4c3a7808b0d120ed41d780bf0f1e2a120e2cbdb186207143d58fcf07a502fe3a68751154a2a442ab8753154613243a7808b0d0e1a240b08aa70e860ee41d386c506a20c6462e87130cb218a4427885117fe1d7c3b0885d10761cb4355859d050e0af44bc8a4f11ea027c15282ab017e4122027c08b0e9a2214027864d0c1d013e3a6888501161d4c3a786890d0e09940b08751154a2a9c62e86c5150a013c16d42658ea21d3c2fc85f50dae183c1ea864d04c90586045874d0ea22a943a98aa3110a1d3c2fc85f50c6618dc31a89ff152228dc30c86890d0e1b5c0b083d508752a4e317860e946f1d343a98aa30ea22a9431a8a910c6e27fc319808b110a0ed41d782db05ae013c30e82f0809f1d4c3a783b9076a1a2434381cd047a010c027800d04a202347fb478f839a0bc23b3c7670f1d1f1e0c889788983140c5d04265887605863a8874f07720ed430786d90c5e073411c408b8e9a1d44552875315460ee41da83a70c1219bc13287c7011618cc31b863513fe2a4411e8239008608247a382a881171f1c13286050ea21d3c33781610dae1aec304874d0cda1d4c2fa85ef18c6196c32c84c10a36123c348808b1525130603d86bb0e9a22141d783a70a260b6c1a28067098226e6021858f809e0032260c14b0e9a1d44552874f154e1d0c2fc85f507760ed40a4843d127606d418f855b0e26213c428875f0ec21e4c42e883b098205944bc859d06ae060a260c74d0ea62a8c3a78aa7110a1d0c54f84fd0b1e0fec3968a990732130435547c78c0a1d443a7866f04ca058436b866d0e9a2a943a98aa30bf20ee41d7828320861a448088a910c6a318a132c74d0ea219b43378aa50e9e2a9c44283af074e099435d86c315363e3416d834516fa16560368f4886ab19b430486050ea6)) (q (ReplayFast.packedGroup 6 0x1e6c3c3874f0e9a1d4c57a83570366021c3a88af30e8617e41dd83b9063203944a380e70bae153c577811f024a27740278377073a067405680fd1236038c3a9874d072a037c0ce811f13b9038e3a687530ea22bcc07385571586153c57785d70f0e03944a383190faa1e6c3a78af506ae06cc0438743023e04944ee804f06ee0e740ce82b901c6289402b8afe81cf1d343a9875115e61e1c072894706321d3c57a86c505ba213c3be81b3010e226c3a185f507760ed4389849d023605248258ae900620bd400681970e1e246c3c08b5101ce03b23c0c0870ea61d3426384cb05762b0c1ea8b2281cf00c404387530e9a0ee41d783a705720ad41588a25147e2a0402b824f15860a0c2658ab501ce02b4151470f80a2014c508419787761d343a9875115e61e1c0728947093a0c643a78af50d8a1d0c427870f0faa1e6c1ab81b3010e17e41dc817901c22bbc08f812513ba013c1bb8195073a02b406f878081c320443cd874f0e9a1d4c57a859d0366021c3a88af30e8617e41dd83b90dd2013c08e89dd0b76177c0cb80ad01c21e0607e891a893b1d343a8875315e61d3c57a86c505ba1e5c5d042f5809a012c50840e5863206cc2ad81150279021e3a68753075e17bc1dd82f501ca226c043800d00ce06344c8806b093a277403d8b7d060e013a3bfc7510e9a18b454c4215842a1e2c41f87ba8ed306d456447638ea21d3c7c44761873a04fc3eb84c990a61e2217ac74d0ea21d4c5798799128e005400b84c90d760c7c2ad87430772003c1da877f047a18cc38988510ec21f5c42687690f9a184c41e849d13ba021c0f38781009e0ddc17a44c98e9e1d343a98af50ea22bcc2fa85ef076a0ebc264449d893a03943a687531136003400b80150f32251c3a78af50ea22bcc2fa85ef076a0ebc2648763207e1aec072874d0ea21d4c5798799128e0c7c2ad874f0e8617d42f783b9076a003c00b877f047a18cc30987130dae2a24428851b0ec21f5c3dc8781810e1d343a8875315e61e644a3831f036a1d3c57a874305a607cc5598a8106960dbc1ce82b1055e246c0488a3e8eff005c00787990ea61d442fc85f5152240dc21e86270c26196a3b1d03f093a03943cc87530e9a226c3a8874f07720ed436c8613001a003c81b823d15211b6e28d86da893b0eec0328aa6810f03943a9874d11361d8c00687530e9e1d341dd83b9074e01a40328067093a0a8c80c8a8113ba02bc48d8089010e1a323b1c74d0ea61e644a3874f15ea1d4457985f90bea17bc1dc83b5075e00540078017046e2a4481b843d0c4e196c30984c98a460bc45748a63151512760328b8283eb185432c40e581ca00942fc83bb0772007c07f40e5803e1d343a9891b0f32251c01680e5158600d40128b0316321d4c3a685f90bce12e424f8ae081cb009401685f50bf210f441d901b01ca1d343a9891b0ea22bcc3cc89470ab606d403d874f15ea1d0c57081f5150202cc1588b6f01d2127424b878116e61d8c23e8813057616642ef41f587720e9c0fa82aa81cb1d343a9891b000e00043cc8947036a01ec51280330572007c54884c90ec21dfc07680e5098602b4570900310751326019874d0ea21d4c579831f0ab606d426447658eca202a41dc74d0ea617e41dc83bb01fe246c2fa85e70986132c2638ae115860aec259847d08791e668258b5d00f61d4c3a6889b0bde179c1dd800d00d20194033806b107640644c889dd16fa013c0928aef0b7630cc3a7874d0ea62bd41ab859d03660ebc1d381830f221da43cc819906e20d145594b7d8e9e1d343a98af506ae16740d985ef0bce0ddc78c81830f221da43cc81990b6a2df278cc74d0ea617bc2f38c3290d321a43e64c3382a22df62c48af096bb17d41dd83b5001e052241dc5ef07760ebc41d4b238ea61d342fc85ef07760ee41d7849308b601c403a845715e203f40c7901915c2246c4c889dd016205445ae478d902e1e3258aca9f15f6105478c8bfa95f72fbc1468c0e953f302c1468bea8cc701c43314a9986221c0a442ca99110a309c20c8c3094231d4c3a68a110c6a2a7a508c7530e9a28445614ad387720ed48034ad18c121a22567c7630f0120de41b8acd90d21e62565c07700192b260a086910309211e42c8846956b087454e4aa58ea21d345524aab8c421b62553c06720312a962a487009533221420d8a98954701ac0064265838609941e84a9f8c76289254ec62103c5284631b8a10953700b421e4a99882e3102548c7530ea219843a68af3128e2894561863b00722c82544c7530ea217e42fa83b9076a08dc21e86290cb12a16155825e94c71b147c84a4f8056003251bc6e30c01284e21a83e693ff0f4c4c3c265039125e63a987510c52089c32d494380de3d0a49dc04700921982486c3b5047a08e4010800f0019218679c860090830a9415480271e8120f63a8874f0db120ee033818c8f2717e42fa83b9076a010c7ff47298bf20eec1dc80550201177630b87530ea218a410f865a86ab1804793844e85771d4c3a783b9075e1a3415d83550c32408c81f828286ab1ca416e82bb0e9e1d4c34682610e9a1d445688ad3159e17e42fa85ef07720ebc2ee86c315960d5414190230c06184430d85190f261c3431a8ab508763d4461a828717bd1e4e5ed81c518610d563a6875115a21d3c56986c315961ca415d87530d1a) (ReplayFast.packedGroup 6 0x29367c08246947f065c06c816b1379287e31a8a1e937b065c30583bb0bde0ebc012819f001a26f40684a319f3e07c2515c8250c01284e40e8600937b40bc0b749ad8a4a0fe24d3c6090c061d4c3a786870d1211ac13088f692e7065c0cf8176923700540f041ff83fe308c62a866b075e0e9c1a286090c061d4c3a783b90d0e1a24235880504c2091c3e1880f0ffa113c4b9891b208125fe3df82468ff7003c7d241ff98460a141d783a7068a065c30586090c061d4c3a783b918aa19ac343868908d620144b987fb1092207c1468c070c5a26f47bc8283013a00340ff82da91ef19ac7f641979426065c03a8c5491d71a6447580b11359226e51886991455065e4bf80ad0c12180c3a9874f032e226c4d34197947e0ebc47b83a7068a0eec4bf80ad20320ee415485ef149a01ac0c78a5314c625d4533819714a1298e0638753056e295634c8a7a94a723dc4bf828f184529365098c54947f182430187530e9e17bc2f3858908b61a1a509c6090c061d4c3a7868911ee25fc611866b0c12180c3a9874f04c21a1c2358a13089e1ff440787c3144b0a3c1234a13893625fa4eec3b9015a0e9c15483af068a277424d828f14a1277622385ef0bce16241dd80ad20320a3c24d8975032e299a4edc5f90bce18bc25849bd98d63cfc63349a78bf2179c25b497f92fe2e0c0388c54932310541e7497f8c12180c3a9874f12fe1a224c7c21d03c125fe30486030ea61d3c4bf808d0d0d25fe5c187530c061d3c30483b911ee1a1c2358261184619ac1d3897f050a0a94123862f0f86203c3fe9041089d25fe2f7806d075e23dc1d383450776063c3a986030e9e1824343846b04c2308c33589730ffa203c3e1897e92e7111c2f785e70b1219ac228844f056f0adc350c6a10d3a021a15bc753018e1a6452982b712e525fe1d788f7074e0d14611824705b60c1c484c28d180d22f64718909016a22f247bc07718aa01bc47b849b170523de03b85e700de17e425b80770bde01cc2f38589077601bc80c83af00d2063c1dc85f901fa2e0c5df82f5049e09444ba897f11ee053c458497f92ea02bc4b7815114cd25d63a9874d139e272c34d89a692ab182430187530e9e123c343494794ae2aec34d8ab6923718bc152489b88ae1a1a031c9a511f90186031800100c11b4e369860e90bb0b2407e4853949a3dfc53b485186060b6c1c0812e8883138416880fe887f10fc2f98440909f135c2d085fc909b137c07e483d8daa16a439a483b8e9e0cb43678722902306ec0c8480b877a0b8c14147d7826e04cc00f832b02911f561ab872a8f9b004c30a8a128f8f186c1f347bb8c360faa3dcc55f0b9213442fe4799804a033a3c5c06b08c51e261468bfa8f0f3f040f743e98c360fa23c1c29d04bd07d63a987510c4e10840fa47818506124c34647638cde1d7e30e8fa28e2318ac7a8470f88fa01ac05146ab8c22196a327c8170f0516ee15e84cd01d116ce30c87510e9e153e16e86d88987184c312860e893b14fc09844718782004c21183e68823187c3b14395878217e42fa841108160db63138444863b1d4c3a886270cb50c6612f819f05550bd63a9874f0c062b420aec6190c1d047e08f898f12fe05744aa411f823e26f40a88ab0857718dc63142b9809204020b4c45902d106761e08f2c832f05745df41958bde179c2c441698ea61d3c30c8688827f1d4c3a786190cde1a22091cfdf0d55047e0ab814f13b503ae30f860e818f1d344ba874d14fa0adc52a40878ea61d342f783bb075e021c06381911321039e5698ff70c9e408a072c0110019038e27a851a81c3188c1f440c7818e1d7c42e874f0e9a1d4c57a83570b3a1d0c39540df80e20032063c74f0e9a1d4c57a83570366021c3a88af30e8617e42fa85ef07760ee43c3884f01be2a2c06389470ab60c7c09f813d0062045c0808ae9123600cc01a8a251586038c0e081cd147e01f4072844501c2148a072c2b5078e0f5415d84c708e1038e3a183b9076a0ebc178823d01c31aec3198712818f213c043874d0ea21d4c57987430bf20eec1dc80e315de153c063891b02021c3c0288053144a198418e8b4b173e1c440bc80e0818f1d343a8875315e6038c57780df15160394063831d01ce2892063c74d0ea6037c54580e315de1f540d9874f0e9a1d4c57a83570e86213c3a88af30a9e03941ce88110bea0eec1da83af0292039c063801105ea0bc435d8712818f412c1dd83b50bea052406d874d0ea6226c02e800d0e9a1d443a98af30a9e1d3c57a859d0366021c3a185f90bce031c4ee85bb06f2177c54084c709860aec5708b230196115c21184b2818f1d4c3a685e707760474027836d06ea2acc54080c72041039e1dd83b50bea0524018904b0e9a1d443a98af30a9e20443be874f15ea16740d9889b0e86015c0258ac30996177c2d980eb0b762bc405689dd203205a400640e5810e1d4c3a6889b0bea0eec1da82b9056a0ac45128a3f15023fdc127814900961f1a071c74d0ea61f543a78af506ae06cc3a88af30e86047c092812313ba013c18a8377073a1d343a980df15161e6c0d980870ea22bcc2fc85f507760ee41da814901c6039448d805101fa1c3c33080ad173e2d2c0bc819481cb021c3a9874d11360ae415a82b1144a28fc540804b1fee093c00640e38ea61d34029805712360ae451240df8faa))) (q (q (ReplayFast.packedGroup 6 0x1ebc42c87bf149929962f385f9008e02b425c87530e9a299453aca750d3229e2578c293051e2f9a577cbef0a522fda560cc170a52303a4ffc1970c160ee41da8239143208ea0ffc75103fe27fa542c3f9143f3cdc3df4a178c12180c3a9874f07720ebc14184830d0d281e24d849f18751f1602380ad07720e9c15587c492e714a462d47c5832e182412f8343079507fe3a881ff0f8a287a17ac293180d024e30486031f35011e5c182f50c5e024c30185f90bce0a7402384b1142e25ca4ffc1ff158218dc50349738bf20bd42f3862f01260a740cb8609008e12c43058973004e003427d846709fe0f84235830705ae08043af82dd04160ee41da83af074e2f844ff8c369503072c3d1c601208a1e8a4dec25f03fa0b6a4b9cb8305ea024c14e802715010bd617a86270126065c30586090c061d4c3a8874f0bf217d42f785e707720ed41d783a712e62b544de85891706301c631802909560034232853f09f2102c27f83e10826111461b80110d122f842918261041e153c13249bd832e18241dc83a7068626f45424ae9956a0b6a4dec60b032e00a400686090686097c4de8405019a04c4553816e95ab065c30485ef0bce0ee41d385870b060d0c12f82ab095626f24b9c2f50c163cb404983cb032e18241dc83a70686097c4b982aa85eb024c5c182f515aa0d0c15c4ae187f21a8c41887f095ab024c5c183cb05ea1504569c7510e9a3df24a3c7530e9a251a564cfb903e12ace54887f090632124418493b8aea2b5217ac6030c620bd41a189bd12e624ec50bc45520450bd617a83ca9277065c30586090c061d4c3a8874f0bf217bc1da83af04ba0b64012800d1276075c343849307c2285a1e5cc5b020e2efa17ac3cb1566093417a4a95877617d41da8a9495670f2c142860b156613e427f81970c12180c3a9874f076a0ebc12e82db05b20bcc012800d03ae0bc4343841108d6301c61b83d303e22b1e79087e28797182c55984fd0c62065c304825f068600940cb860b0c0600341e5902295870d0c2c44ab39566312a55fc7e107a52ad61268688879717bc2f3858908aa0f2a559c0250c62182c0cb800d0a4a301c559834313f524ee3058197001a0ee41da8aed001e005411b8f8e8797065c304825b032e182c30487530ea21194069893b07952ace0cb86090ea61d441dc83b5075e0e9c12e825f05b60b64130828505e60b740eb81f117c21ed43d7880f10b21fcc3d283f70386104c1058660956318ec56e4aa796ba0eec2f783af032129de3a9875114ed2a8610781c694cf00945334a95952a2a660258148952b1d4c3a883bb0bea0ed47a686609523212441886a4951f2b8c535869b15b9292e3a9874d14962992546c5410e092a2e54a86e715b12a061838a3e83ff1d4c0ff4a3f8c16065c00686030ea21d3c2fa85ef07720ed41d782d70402074451f4a1d860e04da4fec6691e65011e3058027032e00341dc83b501a60c1c16b820103a2011c8054093984627f4183809294233cd41fc41ff943a1f1455f409393fa18b4317809303fe065c3058b83004e00345408a66934f1d443a680871422269c31c8ac695030eec2fa85ef0bce0ebc2a58581033e04bc0b88b5d032128fe80580130a36285e36b82f093fb024c0ff83b9074e0a944fe8b83032e182c30484ab005228fc23449fd812627f45c1830b142d27b63a9875113d9285e1dc83a7054a285a52dc6370c72296a53ec6090c061d4c3a78c4107f21fbc42c87bf1f02091253bca7f13de18ec52c49fd87720e9c152809303fe065c30583bb0bf217d42f38b83033e00943cc800d14ee152c4fe813094ef16048184a17832e067c0128a170f31299e0cf813681270ebc1d3834514f6024a4f6ca7713da18dc53a409381260ebc1d3834505730c2c16d40e5847208ec02180e481270ee41d382a514ce18cc0ff86311706065c3058609077617e42f785e7077212ac014846908ca034c2c3853f001a102c04982b894cf0ebc1d3834514ce29ee18382da94cf299c3128c6294cf0ee41d382a517060ebc1a281ff180e31ac63189090cd2189c6258a67092a0b6c17981f10f6a1edc40787d10fe6209441a83f90d4a1bac3004a67832e182c30487530ea20eec2fc83b908ca0094069800d012624ec0804821904218024fecb5d008a04024fbc7530ea227dc5508a8d0c6e2a3a4fdcbbf02062e9a4fbc7530ea227ec4fe863513ed298e0cb860b0bf217d421d844314af004c7d24a1980223e920ffc1ff1845285e3058197001a0eec2fa83b5025e01140a441ff83fe31523e0c33505b507fe0ff81970bf2179c1dc83a70f8218b431582a5096220bc5c149db942e286431a8a02934f1d443a68a11144d1f060ff8b830f8218bc4ed81fd05b60cd482089a693b7276c0cb882e90a71d443a6885294a71d4c3a88a6b14d218d452b4a4b95b61a6c56b47c183fe1f045c1485390a6294c37386e51495294e3a6875110a6013c3748a78905f00940cf80d88f830ee41d382a50f81207e42c882e8f831d443a685f90bce301c635828d0f82189c2588c4b208229ac53786e70dca1ff67e181f08f83301c1468c6b0cd6180c3a8874f07720ed41d783a70c62318c01487fd12e60cd412587c110921e9c40f8f3f18ce1b6481f82dd1f322f823fecc07051a19ac30486030ea61d3c2b98a3f092a114c3fe880f0f86) (ReplayFast.packedGroup 6 0x65c30586090bf2179c25c8395104a231602380ad07720e9c1518af1140e318c3128c6b0c73179c2fc8047015a12e44aa8638872b011c0498af10bce17e405684b907720e9c15183af072a0d1431282db05e61f4431c8c6a8fa32884023463994c6301c3fe8c4a87bb0bcc3e041698c7218cc1dc83a70126011c05682a305ea065c30586090bf217d42f783af0fa218ac57889f108060ff4200800d0f6e13f427c903707ba126c2228c5300221194291828302d11f4631983948c731b8431983b9074e024c02380ad05460bd40cb860b0c12180c3a9874f0bf217d41d78af10c6227c42018401001a13e481b83dd0fa1024e049862918c6024c4ff86090c061d4c3a7863903fa2ba231cc3bb008e02b4304860b032e0bd4049862f0bce17e425c89db140e209480c84650ea6096c4f88fdd016602d446288bb0c7222d24ffc62f0c52065c30585f90bea10ec22180211f6d024e02380ad074e0ee415580928deb1c3437a49db8ea6276c4ff863b0c6e2ada4ffc7530ea22b7431c8ab881270bd402380ad032e182c30487530ea21d341dd825b012627fc313862b1806317c14989f107fa1edc24d8c5308ca20947ee901911d6296a4ffc093072a20ce3128c6a872b0e5418586308f5708440f7439585ea1d443a68a8d0c61024e41987ab05ea14fc01681970c12097c02380ad0c160eec1a1901901260e52425c2f50a7e214a049c2f5008e02b430586030ea21d3c2fc85f50bde179c25b840509f2214c169809310951eae3d58c06904b160423447ab8c12011c419819704b6098412f80ad0c16180c3a987510e9e17e42f785e70686209433084b9082627fc17982d303e21b643da87af14ca203c42c85890fe61e9423287ab0a4a1d7c1fb8bcf188a40945ca47ab85ea182c2fa85ef0f5613e24ffc5e70bf2011c05684b913fe288624f8c4a93ff29244aac7510e9a29bc3738a6a90971b642914833980e0a4c02343958262003420584f9009a0f741ca48258dc218c237fc83310950bd637f82f50c5e189c4ff46ff9442011c17a862f12aa2bc405683a707720aac3158627032e182c30486030ea61d3c2fc85f5075e301c37f8c5f13e2100c3db849b18a61194006903707b21f4622280111f591ede3a9875113d229ac31b8a688dff288402382f50c5e255457886ff0a4a02b41d383b905561d443a6885305e63e5c3db87d1104a298c53a808715061a5451b4a758ea61d44372869914fd298e3a8874d14de1b945354a5b810e2a0c31b89f29443011c17a862f12aa2bc405683a707720aac31383fd147d255602380ad05ea18bc1d383b90556189c0cb860b0c120ed412d8a21047208ec0e789549443296c0cb8609008e02b417a862f074e0ee4155825f0c4e17bc2f383430b0e3f8c60382931442126c62a4a5b832e182402380ad05ea18bc1d383b90556097c12d86270c16180c1da83fd080e296c11c81cd039e3e2a52dc047015a0bd431783a707720aac3138c07052628fe4f88c628dff0bd431783b90c4e065c30583b51432011c17a862f0dfe2bc405683a707720aac51f840113e2189c6314a3f808e02b431783a707720aac31389ed18c51bfe02380ad05ea18bc1d383b90556189c0cb860b0c12180c1da825b04be1bfc11c823b039a073c0118f8a8dff1bfc24a81970c12011c05682f50c5e0e9c1dc82ab0c4e182c51f84010d42126c4f88c4f08d20bd43178ad4947f1bfc02380ad05ea18bc1d383b905561d4c3a686a114e91bfe0cb82f50c5e0ee4313860b076a1bfc50cc239047626f600889558046003237fc047015a0bd431783a707720aac31386ff1496100463189470ea61d4452d89a68dff189c1fe840503fe318a17ac047015a17d42f383b9074e0bd4314862d0a9626f41548a3f0dfe28641478955093e311c42981f914c627c24aac04705ea18b451f89bd14320a3c31486ff07720e9c05682a90bce17e425c86090c061d4c3a8874f0bea0ebc5348a6b14a618dc21d844313d208743448955050528fe02382f50bce02b42fa862d0a960ee41d389bd055229dc0fd81f9147d29de0cb86090c16179c2fc8047015a12e45258a0708ca18a454585f503fe110c53b8ab18042003252dc9db14b6294a545c49f1881271e4e380af12210aee3a9875115ae2b6415d8a1494fb2a2c56d4a79809608f253bc5f90bea0f6421d48c1816602d446049bd85ea065c30489bd0bce0bd431685f9008e02b425c81970c12180c3a9874f0bde0d0c2c38fe3140e2ad42fa85e70a961f1452549f18ea227c252dc69b1561276e3a9875113b528665608c1e92e7082c7ce47c5989625cc63546ff9882317c2948c5685eb011c3e2862505ea2bc452d85250dfe0b6c4ff833514ee286424f8bee9433182c0cb8a79181e31043348f3d03da08441078b1914322f3a53cc49f008d29de0238af1015a0e9c1dc82ab0bce17e425c87530ea229a453589e90c6e306c3348a7c94cb179c2fc8047015a12e40cb860b0c1211a45038a4318cd0bd602380ad074e0ee43e282ab0bce17e425c8625032e18242f7825f0686161c7f18a0713fe0bd45104a5b95a61f12510c7530ea229a453582bb13d127c653b8a5b13e218d44f347c58f8a31aa504ca210c6a28223e2c5f50bce152c02380ad0c12180c3a9874f07720e9c3e282a315e2214c1798a6515822bbc3348f97149b)) (q (ReplayFast.packedGroup 6 0xf662fc85f513720f621ddc5ef0bce160c15d8343106509563d181c683ab206c3004047808e312a049c06f0f05013e039834304bd011e0cb80470ce201dc1e1809300860eec2fc85e7074e301c027860f05ea12e441281ad060e075416d404f8126301c2fc85e705ea12e45c1849f009d0756015804307720ed41048207025e09540ea800c87bf3db4229857307be0f5a3f7c0130885013e2fa85e70a961d4c3a88c6b18c61f140278ad914962b5c31b81f314290aee2fc85e70962315482087f2808f024c603804718d6024c60385f90bce12c42fa854b0fde13f43e28a4b009e07cc15d47f38bce17bc2c285f50a96315462d87c512762efa3f7c5f50bce152c2fc84b1053a31543e290411495013e02787510e9a29f20eac1d514f11ebe0158a1c8ebf1d443a6808715c618d455d46f18cde09cc12e44fd940e125c5b943df8a4a3cea1edc57307af0f1427e43cb81160fda17ac04303a70c1c0e9404794f60f1402183bb0bea179c1da83a7068600ac18381d3040e08240d68255008d07fe7ad845283b700ac09b41d3853a009c10441918bea179c2a58043077600ac1838209026e0a748269018824b0d0c2c340939896065c0c886070c0a079c1dc83b5075e0e9c6358c630126074c03b812503fe149417a89a707ae0fdc3f787f310b2203c40e87b5079627dc3c381f1025a083c142800d17c2076c12d43cb8dce1bb41e5860087af106420a8b2914ae30da17ac5f90bea10ec1ed83d683ff079c0c880930c0a31ac0e98077024a318c30383b9076a0ebc1d384f905ea07fc4d386f10dca1bac1e58601103a21643d781ef03e2083c108828517c22ca412d81db1f490f2e3a9875107720ed41d783a70d26288c3af820f17c1074e63181e70bf217d42f383b9076a12c462a90410cce074c29283f90fde216440e8f3f18ce104481f843b0472276a0e9c19118aa41042fc85e70962318c30381e70bde13e427e82f50b12276c1a181d305b1024e0c886050c0e079c2fa85ef0bce0ee41d3854b0f8a0f2c03b809304be0a1415582db05e61ff442584950b0e11a2049c07703221814631860703ce17e42f785e70686161c7f184670972024c42a81fe879717bc2f38583024e0f2a1ebc6070bf217d421d809307be0f5a478c415013f027c1fa41258c0e0ee41da8125047123ae04583ce8d570f0c46243198ce21aaa0cbc0430ea21d340cb41918cde0c641e288c4824f01cc1dd85ef07720ebc1d3834305b605dc0ba8127033e003415582590132064218cc66f03ce231400583c30bde179c1dc83a70b060f2c1a1831902ed2316021860e9097067c012816f02622a9c0064833833e40f21ecc3d90879201600790388fa310543bdc50107a11aae1e1860e8c9b0ed41d786170c260bc416c463985e614943fe45db9fce07c22abc80f0ef50f5e2fc85f51f4a110c1f241d387720ed40e9823885eb17e42fa83db0875065e185870282d3010c3a987510d55049611d81d51f49024e2fc85f507ae10ea023c12f15320032021c093032e182c30486030ea61d3c1dc83b5075e010c31481fb03f2003416b81d1047a003c0238fac81cb303c60d84151815011e1da80930c16065c02181fb001a07e416b81d1077218a411e804b05b6011c05683bb0686406409740438126065c30583b9076a010c3138a1880871f44023812515e2179c2fc80ad09720e9c1dc82ab05ea024c0cb860b0c120ed40218825118a18cc0728a5280871d3c30486030ea61a241d78125074e011c578834505b2179c2fc80ad0972024c0218633118a073450b41258bce17e402380ad09720e9c1dc82ab032e182c30483bb04b6097c1a19019024a05a450384651fba011c05683a707720aac3a9874d0aae02c447588ec8aaf1d4c3a688eb135d05a60928047015a065c30483a707720aac12d85e70bf212e40b488330087011c05683a707720aac04981970c16180c1da823904763de40e681cf1486003462e804314a505a60928047015a0e9c1dc82ab0c71049635083bb008e02b40cb8609074e0ee4155825f0686406412d85e70bf212e4049860b0ea61d441da812502d2189411c823b04da073c07e800d122a010c2ab829317f5155e2ab80af11fa18d44894557939618d44df41698526300a092c3bb008e02b40cb8609074e0ee4155825f0686406412d85e70bf212e417a80930c161d443a7874d0e8617bc1d786e10c6218cc32681690b1211947ee880510960b4c48a89190dca271c27a812512ea02bc47e88a5122e22c4478890f0aae0c5c36485da9233273c0578918922b273405789149097065c02380ad074e0ee4155860904b6182c12f83430776406404983b505ae407c00f8fa5009604ba0b4c631032e182402380ad074e0ee4155825f04b60bd4049860b0c061d443a785f50bde0ed427e84fb02d20b4c09686d9001a073c11b80130a4505a61dd8047015a065c30483a707720aac12f83432032096c049860b076a0b5c80f801f1f4a2a54097404f8ea21d340b48f7b009d05a637286f1152d024e0b489ff0772024c1d38047015a0aa43148a3f02d218a4049804710960a3c60d484b82d227fc31785e70bf2011c05684b9072b1a844ed416982d2024c1dc83a7008e02b415186090c061d4c3a783950c4e18ac5788bfb1836317c334884b05e629340f8439582d2024c17a8047015a) (q (ReplayFast.packedGroup 6 0x402e2b181489fff0c1c1034f5189fe3d424b9c28b12e53ff62928ff989fe13e27f6c49507f13f9e1e290389fc70f148134fdf86c20afc1de4fdd99f6141c69d4b47968e2d141de4bb7976e2ed41de4fbb8e1a190a7a7c24704c23d3c0f0497392e63eea7e7c0190c463cc47d98247089e098424a81e5081a0ca47e0c42304753eee0f082611e513ee60828cf89b8b14046e24fb7870a0b6a7d6cf2f0c023ecc79a885e9f1318a47c44fa38932113a7cdc417194d2b7656e83f89f2704146a64f91820a35527c7c52907ed3e360828d4e9f17134c2064f89843e08127c0c32904753dfe17582d69b7b04146de4f7d85da2a727bdc4db10b93d0600a8f409ef3104c292840e96332c643ff4f738c0610327b6c4531ecb15cc1eb8f5f8a4a2bb2578c43515e13d7627f84fa815702ac00180a69eab0c9c3914f518ae613ea7a6c41304160d4242fc49910bd1d663ac87a69e870bcc379485f90be0fd279fc28b15c63f6279dc28503e13ce679786011f6602fc2288f2d8ae613ec795c4ff07a53c9e30a842107cd3c6629f840e935f104c4d74e058a4a13e21edc52507b5328e2af84f8988f005c1f34c458a1e13ea620c51309f12a3679786011f6602fc54644e989d20f4a112c629044930ee30084991421089611282ff040d30ce24b8354981f3cd41fb4bef82e206ec0c485fc97cf1c8c3304bbb8c26183a5d0c105191d2e562ab87c296fb004c02e49db9e5e276c0ea4b73805608125a8c02f15a92c8e0828dba96331d741234b158026108c8044b03863e1f7257fc41d08192bee313842108192bd610681c695e721845764af1802620ba577c4cf07cd2b563138ad495db125c1fc4ae9892e0fc2571c3351ec92a567978f31152a092a56fc7a107392b7624a83d895b715cc2294ad9892a3d7a56bc28b03e12b56210840e95a721841fb4ac38c2a005c41783e70aba169c2fe4ac18ac21c8a55dcfa9048d20e610b883895730efc30a860e956f3d542274ab584223e72553c41309fe4022552cf2f05163cc41234a99841a3e7254bc41507ed2a561ee8a30951b0f4c274845095170a2c1234a8988320fda53ec41b194529e638686ca94ef06f40dc813094eb12647ae844e94cb104c1fb4a6380da296e0cf879892f3188c4bc4a4d89b603fa525c5b106d62042521c48d07d5021606e8084947f0b7436e4a3785ba0b52511c41707ed26be4d7840c9443084c0e34a1d80da067c1ec80d1053204024edcf311f0e276a50cc0671f25285e1048207050a082c4ffc2471f52071a4fbc33514f527767b9844e93b7071c123820b050a08124e7c067002e27361df800c939704146d049c7820e38124dfc62307d526e6311801907d5215e01683c110ad26be24a844e92f300640f2485f889e104c23583e690b3108c011805a90af005481c4849820e3822414c249066a20a2421c335107f0b7416c482985b20b740e5482789320fe215bc573056d202e1b0880a904b08fc4ee43e9877e0fa2411c0471629205e0218fba81cb011c072480f80ea20923eac7470fa91d160238afa8caf1d4432b47138e921c4a0c1c1b3030506060d98180830b06cc0c2473b8e8a1cea076c1b701d903a60db80e8828306d40a0413d836a04f2396c7470e591cae3a3872a8f43205c3d04775901e1dd23b7c80f0edd200e41f88028213217c084480190be20023b9c8490ee5204e42c88288edb21643b647db90ae210a3ecc857104d180641186008bbf204c2ef439d8fb60e723c2c7d9073904263c2810883630efc5764199836206620cdc1b1033520f63a7883c92eb1d447fe485d837e2172426c1bf10991c3e00b870e81c3006407047c7877e1f1a3c5c3c30f151eee1df87ba8b7706dc2dd439b8e960e6a4aac015177524ee016902a922f010c5524913877e403a487c565202923f60dc90209097135c808482f877e3fe240ec6a115bd04060df810081f706fc07d40ff837e03fa0c6c1bb03190f9e1df83e681fb06fc07e418b8376062a0c7c1bb031d11961e184648d671d4c35943e5877e0f921f5c3bf07d513e61e284f889ef0f1427b481b8cd611421f1c3bf07c5103e1e0840e88170f04205440d8782103227dc3c509f511861e1846088d30f0c2344149837a0522231c3c308c5119e1e18466903319b47cd47278ea21c9a392c7510e491c8e3a887228e431d4439041ad837206b23a0c74d0e811cfe3a6873e8e7b1d3439e47358e9e1cd2378c0690de111060df84408f9b0efc3e647f380ee3f8a3efc047181d1f761ce85df10321f723e9c7d307391f161ce87df0fb91e8e0cf80d08c9b00a480e44bb80ca03bc05244b5841e07ba1ecc06d105d0ab625d85e509690a9e15383a305590eee27f83d085770f142fa85ef0bce0ed41d7852305e213ec56182d88323177402187530ea2196c4bc8a88824f199c2274047832219c409383c5008e010c7f941918cde049c1e28047008617d42f785e70c1e1854309864d0686162429184fa82d33cdc3d241279896065c0c885e70bde05a433885830c1a049c15d4169832e06440b483a707720aac2f385f9097217bc1dd83c300ee11a4092c12504bd0eee0b483a707720aac2f385f9097217d42a587c509fa292a0b4c3bb078601bc2fa85e70a96011c02187530ea217bc0b483c300de0d0c42541698b0e119c0128169001a0f643c1c6110cb1) (ReplayFast.packedGroup 6 0xa340f649e580aa24246098f2e9213251c635871118b61adc48449a78ea61d3c7988fb308a6206c350834a928f1ad4484d03f18cd1aa602a80430d510d2e1a5824691d7075c16c434b84c20d2a429c19f019d023e036816f011e033a373c7e107a118de7ba87c2810f01540fa8c63008618dc3a8874d0e0631ac02a80430c6e40ac0fa83b9076a214c475808718ce301c81f8be30472083c7b386e713c923ae31b804300aa40ac48448538086015481583c10c36183c332870d0d6a23ac014890d008640ac0fa83b9076a242442983fb1846315479789f104723f3c235902e92132424611490d91ea1d4c3a8874d151d23ae47a87510bf2179c25b82b714d518de02a891705e618dc02a83c10c36010c30786650ea61d443a78c67184631ac36c8411207e0b7462d8be30d722a0413082630d1a123c5ab463780aa07d46318c5500aa0f0430d80430c1e19943a9874f07720ed41d783a7184631ac35a870d145620840ea88f51f621d7437f87d906aa1bcc235868d08e20984594824714421a6c5f0863d082640ba31ac66718a9021e0fa87510e9a2a0c04383b9076a18dc31a89f31f82297231dc7530ea2269c34d8ae7143618ec55e44c191d6130462c48eb8a02141c5cd482580863c62394c04300e212ac069872908191f7e5388a730d8a291215bc3b9076a0ebc1d38b69104a3fc2063c7530d420adc52a80c68e871a4c30046a9860e40aa27ec66b06a9039e3ad81c68123284c409864280ab0154308875300861d4432c8413012217e42f384b1008e1d3c1dc83af0e8613f407385dd05061a34354846b0fbe215624b88548fbf1f7c5e782631681215633387939f92113a073c0550c221d4c02187510cb2024427e8793086a1d0c333865b0416104c3a790411896301c1fa87f10fea3ecc7e2844f03de11ac179868d01ce0b5a412c28f051a2d923c9c7510ea6010c308865b0cb2011c2fc85f5087a08c407244fd8ea21d4c02180550c22196c1058659082602442fc85e70962011c3a78793104a08c47c1843510aa2da40f684fd0f6a1eb46138b6f179e02fc7c38a0707a2153c5368a6b0d86319a42ac793180d20963a9874f0bf217d41dc83b5087a08dc247827f0d191e4e3a180550c2202440c8875f0bf2179c25880470f26205e01589ce8f27308c4128b828ebf009c0d844fd8ea21d4c021865b07720ed40f38817046e3e0c27e474381223152354c7530e9a2152262c28d1e510e5616981e480ab024402a8c54869711ac3464055a08201520b1c21d100101560238c2300aa0a342fc85e7012212c42fa8395098a110c02181631002301a0b1c5f90bce02442588047051a0a3c018874d07720ebc4868b83180e1a6c7c1821d16ae0a0c5f182631479015647585f90bea179c04884b1072a131422180130062199c02387530ea21d3c3a6874314de29a45368a6b18c61edc354879300aa015c4728937036e0c7c2ad816314a20d2c1b9876082c7308c1df83af074e0cd41a2824b02c61f0c4b78a191ede2d5c03f844e872b02442fc85e70962104c6258497072a294c631439598c617e42f380910962312c24b8413008e0e5420c875f0d3624363a983b9075e308c594828f051a2e0c6038f83043a2d5c1418be304c628ea47ac6a10ea61d443a68a7f0d322a0a475c5f50bf210ec2f3809109621e04262489b8c3a1a1a3c0cc4b186e1054631454f8ea21d3c2a781c881cb1d4c3a785f90bde0ee41d7878081231df41f880911032187441183af008e0ee414185f50bf210ec3a9874d098a039447588f504c6215642a889b146523d61dc83b5075e0e9c5ed8ffb082a2f3a475c3b9076a0ebc1d38b4b1682105459e48558d421d4c3a68a3b0d3628f2411c66d00d6120c23248198cda1aaa400c02104090e561ca89f0898b1d4c3a689470d42296434c8a5c87e31df4336804700861d4c3a8874f0bf217d41dc83af0c22196434486870cb610f424182310505024624a877d008e0244262820b1002187430c8c4b07e2318a2ccc26304a90fc661b841500861d443a683cf0fc63cdc40983f10c86149438088190e1a1b8c2cc8c1c90330f3c3f58fb1183e2f7c63285990d7e0722400c77d098a179c2fc84b900e219b41e180470ea61d3c1dc83af0d121a1c2418283039e003401388548efb186c40c4745882a1df2045c08b07e9131626280910086081424a8c630bea17e421d804713e2208c54f87450efb23ac1fa45bb8c3a183a2ccc669209d13162fc85e7004a12e2048c5e70bf212e4038866d0786011c3a9874f0bea0ee41d7846b0d1a1a1c30e861b050610ec04885990efa16ec013801d098a20022ddc043040a20042dd84c490032f0c5ed8bc7051a27c23bec04301de030410284c516162f0c1088bda898b1314590820f161d1316106821317f5024602387530e9e11ac34683b9075e0f0c22380710cda1a1c30e82830b32131404888f4898b01ec2fa85f9087602b42628885003a16ee007805c8b330ee448644c58ea61d3c5058a0f119613142cc85bb08de20043be503d8cda119281bc3270e4940c62cf8588a05f00641f3502b805e0822811c2a7055200bc1608206a0430e2c0d6501f80ae0cbc0a444098aca1574204463f8e1a18fa7b4c2d905ae0cd41798f68a037036406882c30201406629483f8a02b0c1c10050118a522bb2807c497089d))))) (q (q (q (ReplayFast.packedGroup 6 0xb7416b46bd810e3152350cb19089d0fc61f880548d37010c1dc83a705520a9401382068c77021c3a9874f0bf217bc249889b01c917d630d87530e9e0ee41d7868d205e1f1c00b82828a3319bc30741958cde16ea043c195010e011c34d40878a32021c635451980aa0654023877f07e30ee41d382a4810f146402183c30cda1df404381950bea17e41f8843b18c61e042dd8be30ea61d443a786b50e1a07545628f53079e0f4423586c90d1a098454045198efa30da279c483050506563be8c3700aa19b40928087008613cc03b863b032a103480e84650fe6104c292846b0ae60f3c3f38807031e316a0cac0870c76206430e84f30cda01dc02a81250a32098434184670ae6010c62d81950f522f8c8128ba68a330ee41d3805509560aac2f7877d0bea021c35d863b0a32206447a86110ea61d3c346846b0efe1d4c3a8874d18b6318c63585010e1a0f4c5758ae7017e1d0a31dc055024a021c3be86a10c751aae2c0819c8d43010c78c86bb07f617d42f7852309f118ee33683c3101e27ea279c8190c3a021c02a866d024a0a1402183b9074e0aa403884ab1046103480e846508d2104c292846b0ae60f3c3f287e71e62201c0c7893b09e5163e02480d089e70ee41da83af074e2f5c5a38c1704c60ade334824684a33cd41fa412587720e9c014802f0555021e633866d0c321aaa02ac4f300aa18646334055824a015434d808680ab015415b84f30c22245c62f408780aa0adc47a8125010e245c60f40878b1e0154043877d056e1a8402181d51f0e3d4c35e8a811442071c16e820b041e094459288011805094635d85f50bde1c4428c86bf0a0209441e884130c751afe3bf8bf68d7b163c02a80870efa0adc35087530e9e0ee41da83af074e0984131868d08d6120c1e98b530a021c445a346a1922e30d215bc125056e1a6e3348c22856f1ad4092808700aa010c0ea88210fb21bfc35086bd0e1a243425582b7005e40ac10282f304161bcc34d863e8d7b13cc3088125010e01540218c1b051e1e245bc802f040a12ac41187288d431ad42c78a2b0eba049404387530e9e308c123826104c61a342418b568b1f010c02a83c1010e19b42dd875489e7021c33680550782231218ec6b50de90bd614981ec824b0154043866d00ee0f04021860f04b61a0c23381250b0227ea092c08700ee19b402a83c10086183c12d8683024a119a128c7510e9e1f7a0cac809017e14040c78f7907a104962f785e70249063e35b850109e5031e011840e810f1d4c3a780550782021c33780430c1e186c2fc85ef0982124c34686190c221d8c1d7831d05ea01cc128818f032a031c31a8b57186e3154633846d11ea0d5217ac3b50772010c0178205047a010c01782050bf2179c2c782f5096d163e1e080430b1e1032260c66f04e601a412d431d863a021c3b18055078219bc021860f0c22186430d87530e9e17e42f785e709261a3413084c1096e243440e86a105262e0a350cbf317862ffc33386c50d7a2a02260c6a10982010c3a687510e0218d43498c070d5207547c381c7041e318a354c8f518cd1306354802907720ed411c88250982315c0828b9e898317d42f785230c76130461b46a980de00a41e085f90bea11141fd86bf01a50c7602a83c1010e19bc021860f0c32186c30887630bf20ee418e802900de096c130868304e61aa424a80d3081a040435fc04900191aa61dc83b504721d443a786a9189e30c462e8b4b0cce11b41aa8a610d7a297a354c0430ea21d344f887b708260fec38089ed0d261aa46298bf318a21c341078f668d531afc7c386a915422faa35fc667105a075435286eb11ea3192354cf871ea6071c1e7820f08da2cda349c3b9076a0ebc1d38ffb17a62f745988bdf0cce11b435a8354863b0ee41da8239008617e42f384b7063a008c20684130d262f4c5b08bdb09361eda349c6a9121a1d4c3a7874d0d7e1edc5378a6d14d230c462e86930d861af437346bf8d7e083c5f9849b16c91afe627849b16f11aa63a9874d13e627bc34c89e8863b0ee41da82390bf217d422289f1189e2fec5908b7917b6083424d89e8810f255402a80430ea61d441dc83b5010e184418e865908561aa411b408792aa2f8c611805500861d4c3a8874d07720ed46318087180e08e4146820f13e227bc7b389f30d321edc1fd870113da1b946354087810e30dc4aa8be318aa308c609805500861d4c3a783b9076a00bc102820b047a1afc30c8c6711ea18040ea89db017e3e1c13081c913ca1a3247ac6b50d6e31ac3888c5a8d7f021c4aa80e5008601540178205041630dc5f18c551846304c1e087530e9e183c50c86bf08d61a3413081c70f4e3cc4123828f1e8e2e0a35fc087186e25545f18c5501ca304c02a8a1b0fca1fac7d98fb1089e07242a788f50d7e319a50dc0430bf2179c1e78413081a3d1c25b4a1980860154017820504161d4c3a7860103aa276c05f8f8704c207242a7868d18ce2796235835507a61b1c47a49559826021c02a80430ea61d3c30e8c3718aa308c4848601145602fc7e28a1918c625540178205043a2ca420d83cf08d611b4346827f16ad255602a861d1846304c484808714563f1450c89e51e6231543a9874f0bf217bc1dc83b5180e0a3412382610d1a2554235849303c225cc1aa823b170612547c14a19863a17741058c07140f) (ReplayFast.packedGroup 6 0x1a2434583650b5b16b439a499d89a60b143594997882a19041fa898f9e6a20aa4c6c62f0819261e3048603130b1a3c4b2c68912c713643594955803e40e24a3c55d123717242fe491780023cdc3b68f2107ee00fc0f7852502720bcc09a46e99e423cdc1fb86e903dd243603280ef001e12ec484c0a30d530d9c0c640fb820203ec16186a891eb1bec7aa48d58ac21c9232bc54109f10cc61988656842f167410b872a919f11ec81e48c58ade0ccc0a4489b913601fc04188d49137258c04088ae910b15bc2b18704909f157c2b681348d231a4409e48478ade1c9a420c61703bd20b62478c46904b01a412d837f04b920862d085a709f5207605480a3059203fa021c0431fbd20660218ac29017010c5f748078086213a3dcc0430f711f9e021880a8fbf010c80245fd808617f21dec04307791f3e35982c50f6f09ac12d47a388d61e8624a84648f2f1e843e747438e8627623c8c1cd05ad1e263ac81ca8f07261c1e84781895611a23bfc985138a053c55446f58dea25920abc9491342055c4ce477d816202bc31a4763842207b23aac01903c11d4e0078fe68bbb0efc2ee475188260fd23a7c997142a02c4467474d80da1e8a3a1caaf029e2632394c07302ed1c462c484fa8deb05444cf44bb801e12ea379cf6f0f511af623683548d5301bc12d46a1805e081a34cc0bf07a11a4e7cf8f968bf300747f145f580ea160423345ef84962e5405d45e780ee09721dcc07704bd0ed631183af8c3e0bc21d3c4990f250d2e017840e848b04145c5419184da246a092c2931f3903960108011043a017a065c011131d021e3c88acd03310156016840c808f1f6c0ea4043810e315402385ef092a06442098055050a039402185f508d6123c0658c230c6a2f8c1318b568197039402a8047078204942f785f9010e179c25b80cb0bb907d67e5844e8087011c1e0804301ca04fe30d851881cb199c02380e50ec604fc2fc85ef010e179c25b8055053a09141a5819107720ed41d783a71ff6106c0fa434b808e039409f85f90bde021c2f384b700aa0a7412286a9050a0d2c5158beb1f8a0aea1f8cacf0f3d07d60fa83b9076a08e4021819108260154092840f0bde17e404385e7096e031424a8b0b00ba003c2a486928697011c07285ef092a1d4c3a78f2f1f66113c235846d0d1a09cc5ab42bb841e07b2122c13f008e17bc24a81f518620aec62e8699048a0d52072c04700aa04942f785f9010e179c25b80cb078200340238055024a0fc42f785f9010e179c25b80cd069603945ae863b860e04ba1a5c0470bde12546118909069517be0c8841300aa010c092840c808f07d40c8805507720e9c02385ef0c0a181c30d88850c76003c42045ef9896125c02a82850ea61d3c35e85ef0d121a1c130846b0c6917be02381f50322104c2f786790bea1e022f7c6bd0d4207d40c8808700aa0a143a9874f0bf217bc346846b0c6a1bcc2498b5704c62f8c00c81e1043a318c20c8b288de701541dc83a7008e0aa40fa8191091e3d1c44246bd808e308a350c04707e1177600c800c83eb064420980430ea61d443c1419785be07220c8c75100861d4c0c8861b032e196c02a83b903ea011c1d382a503e6021c2fc85e709620aa432c8435004e011c2fc83af074e06c450e90508a9f1fc41fa425584c64092122c6b50d6e317c3888c568323065c350805507720e9c308824503220a92122c24508d61a841f885dd0c221d4c02187510cb6082c043874f0a9e199434482610d7a09541a8866b17a51af6615866b1815153e122846b0d4230dc3a887530086184432d83f10bba082c3aa83cf0fd602fc7d8854f0d791b1635a86008d7b319c47a860084cb3d4c3de425586a22f1a122c7510ea6010c308865b00aa1a841f881f30bba40b4105874f0e9a1a3434382610cca1c0c12286bd04ca307c5e386b504a9099602a828507720ed41d783a7048e1ef47c381c717c1091635080550c221d3c3a986870cca1a3413087510086196c1f881f30bba40b410587970dae0b7427f82db066a1a8402a8285008609146058a171795091613283d1178e1f9479882448d7b010c60e8a1717b91a8604387530e9e17e42f7866f032e18443508688827f19bc04387530e9e17e42f78619027e1a86343869b84e6124a34cc087189e1d4c3a7846b08da1a341398b4a8577021c3338c4e832f318c0cb82ba8c7b12543fe46358cd61a822d9c20f038e10467e881ec8697015414287530e9e19ac51583550eba0d2a15dc2bb18d61ae42f7808709c6179c2c186bd00aa0a141dc83a70c6a16cc6118411055116ce63585b318ce1c34043863505761ae402a8043008e1d8c0928be31426204c321820b041e3ffc60345b3810e18d415d8c6b0d7218f46118763027e2f8c13085b3150118f615d86bd00aa0ee41d3823f0552021c31a8c6b0d7217bc27185e70b060a14208ca2b1e5e1d744d3824b0aea0cd44198bbe8577021c02a87510e9e0ee41d38c6b18b60aec6338619082230dc36b86c509fe199433783d105521fac05f8fb10c02251c5f180e50a9e3d1c1098b28857731ac35e8055050a1d4c3a786b50e1a0aec611866b1e5e284c7988813108e091c321863d04c2082c346846b06aa1a6c34c8f4285771aec62d83c5010e010c33787630c1e186c15d46c98cce3e12362c3c500860572361c2f30d7f)) (q (ReplayFast.packedGroup 6 0x14fc28d8a0483e7042c0f9494f8c261c5432f41f3800600040f58015001e07cc01989a1129e17dc0dc81bb0be206f4098852512d60b4c4bb811913060f4428d87e30a7e3cdc1fb8b1692d706e40dd816f02062c1a4a7c1b9037a04ba0f9c1f3076606ec1db8c51188e256a0f9c3b3037e06e40dd83b7037a2c24019812f1362253c4ad823703e6033c543896a936306f40dc8b09025e00cc1d981bf076e045450089f5136208dc0f980cf14822a1e0578b5e940306f40dc812f076606ec1db863b05a608dc0b78a01132a053c5d441eb93420ecc0df81b903760eb41db83a51676314c0f588bb129e31544ca8b2d022a31444d881d116611a660818b2e83d72cb462981bf037607ac08588ae83d72cb462989a116760ecc1d683b7074a2d3c62a8c4b166a2a1c627869905e62bf40f580110f5a315c5984c4b98a6315459689a116760ecc0df83ad076e0e940de8c5915fa24940308b3118a2312c0f98c4e98b32cb462c8c528d231a440c24c5982161a6262bcf531f0e0f4408c81c898ab06fc0de820b0066018457e4c53837a06ec48f8a87000218ea628c117022a1e0a543ca8716592d3e0008003037e06e46294a8798a2315454381bf037a01844d0801b167600040dc813101c624fc283811b169e0bac49c40e38bee17c40714c55837a06e44918003037605c44a08151165d314654381bf037a018457e8b351342006c62880010bee06e42f88117022a04c42928c55006628143c3851b0a7e2cfa62ac5f7037e17c447f88ef05d6148a628c001037206f46284a87966a00040dc81bd165a2a1c628c2f3025d2a1e1058001000606fc0dc81bd150e228c4918c5118a70a1405780cf165531464d08b3b07660eb41db83a518a22bf40088b3103d61ed43d680bf1f0e0f4408d81c898a300fc81981ea950f082c4d08b3b000217dc1d981b9075a17c41db83a5037a045c08a878316620744543851b0262149429f8787167d1a6601889a116760ecc0df81bb076e06f4457891f0066256c6258285189e0bcc0f98237166a07440f58b2d12ee1ed408c8698989f06f40dc8001025d312e0dd81b9129e06fc45780010006033c62549a18002000c1d981bf037206ec1db81bd0032004c00b8afd134222bc4a7891f0066256c097823703e61e64625cc4f12d52686009801715fa0e941db83b3075a00645988c4b041a268459a4c4b802e2cb40858c4a989f02bc5954c4b8026006400083b3076e06f44968c478c7608da4d0c01703ce00044d04c378836105458b4c35864a081a5b0c4d516c130c61948321040d035e00a827f03c9035606a800701ad30ae036819f1066309e0b78c238b4a204260fc42b0046103260ec2d706b20b6a60dc3210c3a078a60bc49f1f29304e333900e98170f141e083c30b9212cc2f9854a980f157c2a54c0386460b040f9823a97ff007c09b4bf797ee0b6c5fdc381035a2fce29d8bf297ef0e1c09581ad17e7171c1eb4bef8c122fae104820705ae0b6c1bf82c106520ba41de4be38aca15742074bdf8e121c0c298872697bb17842f684b684f709f413b83bc84eb09d413d83bc907b0d9441e4bdb8cda16ea5ebc071095611925a5c3c107f62d2c81785a701c12f4e5508f8b0d652f3e317802f131a40742af844497970b144ce8aa113192f1e314865c978718b43074bbf80560c341044ba789aa2e7e2e184b8973718a41034b95802a120c13f80a49707087400880210c2e18a47c481e301962de610383850642010a52fc62303c50396010801101ca0cac1928a5f03c5039602c884d01c92dbe222840e871f0e3c2e981ac964b00040e882049083096c0018007040a180c0f0424f849e0a541268840849f087c30b8003000e07841278f889083087c30b825b04ba29cc420829b06422c920c8c26d03212da6137861d0d15064612d825d104a06425b2c6250f9d2d8616180c501f92d762e2873e96af19c41c6838307712d4e338838506fa0ee25a5c7b90b9203842ae85fc937f006431189bf08ce40bc2b285c30b3e13442fe4b418ce229bc3f9840d203a28662e08a18966f11b41e74b2984de18743474b0b8b9a40820c8c01504da064455e8b0b03c92c961ac83bc964301cc12e4b19850a096a585c35916152ade2368ab707a52c3e33885e704b60dfc585c2c107792bae2d7881095cf16ac4084acd83ca0ca40f04ac5802208b40f04ac3802208b40f14abd84da00540c8832903c92abe2e681ac931b00bc4c64aa981ba00f2550c4dd0d652a7e1b289869507004410e8a82951f169c2fe4a8383c20d840f14a7f8a9204d2539c21f0c520784000820694e300bc80e4a6f80ee1192535c35903c92986065821d14bf180c1034a5d899e12da52cc051029129562b0872694a7173c3a04a51882e0f3a522c32f025d28f60108223040128ee317902a931f263c3214a338b8628762e483d69437097c1ad825a9433157c4034a178936114a50ac32702ba1c9a4fdc5a10925029e13986f1014e05961ae8165031927ce03b86710c5e00bc1dc820504b627c61be89ef864627924f6c25f13ca096a3bbc49b08a61ddc05d45e78ce2179a4f2c2c706b60ef24edc50707a1269e10f86290cbd24960df81bd004224924d0c63b1669249600889248c7706e40de863a928b06e40dd834302dd249610e8058914f06fc0dc81bd128a229c0588924933f) (ReplayFast.packedGroup 6 0x40ba112c02b04491636337826f03be0794001801104b6300c16b458b88360f422acc1e1000609722a8c4d501f9132e03b8466898f0f0454944a18c420bbc0ef446f8bda17cc26883e707ca187c28e439d893e0a4c3fe4373866e248a1a4c59308dd0cc62c685e10b150c4e316831104110ad618582d68563168c39a4217857e0a8a0bdc01504fe07820afcd87092e363a0aac5c50e81047e62f811f02be047c62f815518be05ec08f417f83ce06e40dd83b7074a02b414982ab129505ee0dc81bb02b625320abc55b063e1d8208fc1bb023e25f462f81b910d1047e62f895d02ae05fc0bd81b903760dcc62d811e82ff06fc0dc8c5f12ba053c46181bb0e961d1c48089d90cfa19fc4e280ab00fe2bda0abc1bf0372317c4ae814f11860af448081bb056a055c34089c500fe19ec33982b1135621ec5aa86f118a6183a0bdc1b918be25740a78349124206bc0dd817b0bae17642a885550ab615644e989d11316270437b8331023e1f14366417b8372317c4ae814f124206ec0bd8313063e0c5c4db898b13661be408f817f0e86249c3ea886310b6219c10b85b913a61bec329872d1201085e0df81b918be25740a788c3035e1f24266873b12021b84329417f875a17c4367873482f706fc0dc8c5f12ba053c4618349124217dc0d781bb0bf640341ce878d0996270410b817f09421f74493859b02f6165c3bf814113a219f401883d51202111431981228943317c4ae814f0372270405681b918be25740a785e9037617ec1d284a1139212e41fd89d30b721d0408f417f835e25741a4900d042e1f144328785159e06fc0dc8c5f029e230c0dd817f01d2175403e807f02ae1dfc342872b0e85085e0df81b918be25740a788c3069206ec26384cd0efe240433e82170e8505fe3c287dd159e05fc074495d98be06e40a689ba82470af42668122920306e40dd8989029e2752329cc5f0bee0ecc3928921037e06f4329865100c225745938033007224024aec1b9037625740a789989317317c4c58aac8e87317c0dc81bb0e85262e0dc81bb131531ae25c846098d306e40de800102612a061318a8098cf0f4405f893e898b19a42624c658a820f5a631c53d07ad317e0dc81bb02e62ef262ec3b7074a0a9262dc5e9074a1d0262cc3b7074a0aa2629c5fb076e0e94359862905492c0e2ad8b0293af19b4035848308cd0d3e1a7808692a71b5416c486b8a2613ea32cc6130e2a196241dc6130e2a196a0c2c18503d51ce624d828f0c69193e14281bf0372125406a80b316b5132e3c6864f0ab2132a198c5f703720c6c18b899913661b4419846cd8bee0ecc0dc886b10ca1cec37087230d761b344a946f78bd20e9437b873e8e5b06e40dd814f0df2047c0df88c3099a0d242fb81af10763d5449389d90d7631a439688630e721f2237cc5e9074a1be439f49538e5a2762265c035099605040bc80ec90d305644a947d38fa621a417b498b9316053c4eb4927829e16744ec4921837206ec0de8927029e2482628c02b040d313e2d2818c8d5316943544c4b86720b62623c263038d2dbe6e981031c292d3e5028b6e9677182c00e9026966310545694a9d86562a1e2b4814894ef0a3c33486a294df19c45374a43865a1b4439345178592040228ac5150a2e17f2520c47b08cd281620784d120391e262ff878894030da415f828293eb119c267846893df11d42fa49b18e6a0d7c4d0c2e705b1260e40987a492ef134c359496b878a16ea063c423018d251e001903a92830d0c2f3493f8cd2180249ec2eb0dbd24e62c083d692470a7c14b83bc923f005c52149078dae0cb436f490585b20c8416d490388fa118a1b6c5e30bca40741b6840a91ff0df40f289ef153923be267882107ae251c27d444b879e112c1fa482f8a1620ba070c3bf01c122be0078f449147233c2e18466902b189455c479d85d62a723cac2f302651e0e0df81b9076e0e9406a80d1004e0a92389c12f026600b42a546fd804a0342348c1bf03723f5a264c5f7037e17ec0de805900c2004c21d449d837e06e4208c029095603421cbcb750b022d6a1c9c41300b50e46106841115e907ce7e881c683d708341a841859762105c5834183882e038a0c0c1b9037a1272088cc0d082e2c42087c81b0cd63dc2043c0870301038e2fb81bf037206ec2f881bd000600044d081eb002a003c08788af114622ec0888117022a23fc47785230da21b5435d8903120a0c7c2ad83570b3a29dc0718171120205440c18baf160e2ea43ca8c51102a084c3894111837e06e408788bb037a228c0dd88af1342000400183a514ee044407188ff0b2e155409781f3030a0e4c0cc85bf0722241a1c9c1bf037222ec0dd814d115d06163cd879d1fc213240c2839702790e4637e8b5c83e70e441c98690822306fc0dc88bb037622bc0b8890102a22e12087cba503d626840f981bd0372248c0dd891f001e00540008003127e24e40b7893d029e2c1c5d48001021e04443c1863b041a2eaa49cc001037a06e40dd891f021e24e4169812e927f25044b581bd0376247c0dc8131025e038c49f811b05a624e24b5c1bd0372248c0dd891f02de24f40a78bae928306f40dc89230376247c0b8894102a22eba0f9c1eb001e00544d08001037206f40f98b13006604c409782f30c7614942fb83b3037617c41db8be9046e1e1c4ad8c25022e))) (q (q (ReplayFast.packedGroup 6 0x420e2cf855d0b8217f250cca19201142062368450a0ff0c8419386d894330fac50c84faa0fb170c2fe507b8b9212da547d00907ce1574547507988fa0f9a83bc2931ccd3f5e2808fd694a308345284fc7851a3f1c57b5065802a4192817c075205d048e3a58122a0eb111c81c41638042058a072c3b101c9001630b8004861f18b4187483b8cda20ea42cc01310b141460399050884f189c21349458c4e2512493c62b124d18ee015863aa0e7003c077801d00b941c61e1802901bd2b2e1e18aca9ec70f047b14aa98836084c5544db19b620044648506f83be2c940f04b798c2e2de20c8c0690321024e3378092a0db08c4835c01103c541a6037825c800b00140048b7891ff01c4255802911fd198e1e186628c9b12ac3264a818cd22a027bcc41515d125f620a897d1e6a02fc7bc4b1985ba2c627a5c28d1e95419e20a820f0f0d2e6e10f8b9aa0cb078c0f2821b04e90c3e18782a10411418e337866d1d5141863338d92a0bf19b4261505d8bd623d25bcc62916f125f63d487b512f9416e3128318a0b308c40bd50579dd219ac75950558cd23aca829cfc512f94146337827106760972825c57508a503fe16680fea05f19b4817502b8dbe1b644df902aa09309843455045843e0782821c66f02b941063348ec2a07f3b0c81dc66b1df540e63338e30a0670a3c125502f894612a42fe847f0af6119a087c46d04c6043a816c5751d1940ae2b3851aa03f3b0c35c8eca94a7391435c8e38947f172c3a048ff881a23fc80e492594a61c02385c70b147d058e4928162a01f1c5436e48ff893a12ac47f8bd6a01b062440e4f4f851a3d3a541c7150e01058e5418163043a032c10381e3057e0e1461883bc96f33e2410f81e316f207825e7c4d7179d401661880429fff0bbc0f24ffb8dbe1b5c19688d49fc7104c205474985be216a0abc74902ad316e30185490e0d12262448c5a9fc3186469d4fdf8c323a42401c26110053f5e2838dd09d8b18643088ec4935718644d54eef8c32184477744a7895e129c2fe49af817e3dbc4d783ce9fa3199c24d8f769f9f199c300497d841e25f20f9c20f051a07ca529c7070712294a0ffc49903fe209a401c46b0975177e40185de9dbb186c76e4e5f8c3a18643088e5e9d2f18643088e969f9718643088f049bef18643088df69dfb184430c8efc9f9318643088d40935b12544d64fc18c22186471d41f383e60aea7c2cf8503a9062e0c5835d06cf0d9c12e4f9580b2213402f46cb8fb61b2a7c5c5031f153e3628185011bed33fe281850119fd3e2e2808dd49f0b3d4c4c8408b882e022a3d0c46b0f420fd27bcc3f50f462642570c28f093e2b8276ec6190c223b724bec1c712fa0aea7bac0ef0141294616e81c88117022c5284f71841e065a7b4c41707e93d3602d8f4d00b13d9e20b89da9e8b3ec40cb4f438bc217b42584f29882e335a78cc417013d366618487069aaf157428d4c5f814202942d7818c98b712442fe4c538b8640c260fc20f041a320223bc06b08ee17f42518464983704ac0b74bdf8c0a0cf416d838504bd11a623484650b8216842c34a4d814229340544bdd865a1c9a220c68d08820292579c66715e52e563f0858a970706ec0df80a093ab10544ea4aad86c60d8455683ab06c60d8407f80a096cb15742914b5d88ca170c2c34b4b8612080a58cc20b03912c3e6b081031aa92c0e034898a95ef19a45154aad8152136c050448186fa0ef223bc47709012a4e1be8a9294e3180c5384a9386fe28ea53cc35d031929ce2f68bdd179d29c62958be309f129861af8734948b199c3348d74923711a44fa891a948700ac17f8a45040d29062f085e30a4528562f685f30a451d4e010875293e7028c1b380a493b313e44ec83d693df0b0c07f49d98b3e148a140ca33096509e614082790779275620b8c8093a70c1c16b49d186120b5a4e4c28d0575242648480a4938b0cd416c49c1882e0f42213c02d084e14cc20746cb8e161b2a4dfc59f0b4e119a4ddc66b08a526de0828d5693673e346c249ab8c22366209cc139007d269e29784f893330a140f6498b8c0e1fea4c4c20d15ea07b44bec261163123be477846892bb28544aac56709f125362cf85fc928b008c215840e927b0d0c16c49278a921486016840e8a3f14842f5851e92433cd405f844a920704146a84901882a1b9a240c4810bf923fe50c846891eb178c2c348c385fa0b5a451c66b12e506de1468f68836b06d45814157836a055a091c1b7024521a63158bde811f0004047480b80ce202a2c6c61d0b19039610e80e490cf188447f42578c462d2a127c257049d219603b8b0e814f01a40534863937e119242dc6b514f111be267846e908f0c8c60d483b88f6228a417c60916c920b6007895481f7145c07d480f93e628ea32cc6250cb11f76312883a8fab19b452047c98c4224f23e2c431105d1e3633689ee882301c4208478580d6240a3bfc06b17291d860108a608e8f185c53947438c2e269a394c3430e511cee335844e8e5b0f14407472b8b3a1f52265c67109950c4e015831282f718740bd46fb8706055237cc567148506060168180893b01c424e46f78c5e29c2366c627183d035e30e80d6869718bc1a5467b924a2e0a329c0731289176619988468baf158447a45d58c3620b22e2c38316b90ee633883b88b7315b480f45978c46) (ReplayFast.packedGroup 6 0x18e1e381b903760eb42fd85f1074a0d44249806308aa115c2ce406380c60eb41db83510d0a1a0c33c85f10bf60f1c2498283024630dc00181d7078e0eb41d2902b0e5a0d14475412380c606fc0dc81fb000603441db83ad06a20a0c0e78c3f0d0219e42f885fb078e124c23585f7024606d462c86db0c5e18b422289a5063e2d9c5bd8b7716da2dfc33486b51f09048e1db83ad06a20a0c2f885fb078e124c1e186790b76018c0df81b903f6000c06883a5042e0eb41db83510be217ec1e384930506073c61f86810d0a17dc1d986db088a1c9c0918b270836318236dc5f7076617ec36d437996b20d5e0828b7483f7018c2f885fb078e0d4461b849282470ecc1db823b06ae048a031c02b00c506d61e185ba80c7018c1a885f10bf60f1c24983ad187e001c0dc81bb074a07ec0da837908aa167608f849d82e20d121bcc3c70bee17ec222802506af0e9410b831f16c62ddc1088b00863f06fc0dc88ba836b018c61f81b483f70edc1a886830766018c61f823b0be217ec1e384930cf21a1434081fb0bee1c9c22283a5063e0ecc1db823b078e17dc2fd8445074a12744d282a502450c7e10b8123036b00b44d24123837e06e40dd81bd141624b44ca895b141e283446589e70e960af418f859d06ae13341bc81b5024616d42de8a0908aa280a031c3510be217ec1e38493075a0edc33c86830d0a1a0461f81fb07860a0c13085f70f3a073454d83c70be217ec24983c30f3a087c10585bb000e17ec23585e9037e06e41db83a50c4e0a9416c82d7066a0bcc3cc84b900c607bc3da87b1017e3cc41e781110cd20922031cbed161a018c5b1479d8bee0ecc2fd85bb0db7189c312843d17cd07ee1db83ad05060f1c0fd86db0bee17c40e6879d0a361f223cec96b0c961b6236dc0010f3907ee00083c3076e0eb414183c70f3a17dc1d985f1076e08ec0e681fb178625ac39286da987f0d442f885fb078e124c1db83ad0506007c0088c3787860eb41d2800d0f1e116c5e3c345023d037e1e180de975b0a2c0f6435184fe0d4258fc10317592aee08f85f70bd206e41d685fb074a43e24d2cc37163e105c61f4063893e105c03148bb934a018c47080b51175018e0df81b900c50d46046809d06a211ac24186830d022f1a1a8c3c704c211ac2fd85f1088e124c13f8273013a023455d8fef06a243ec2f481bf037217ec01384b101a10d467f78a4f0c1600247a684470bd217ec1db83a509621e0c15482050416071c1a887a90f4e04447b78f310cd6206c87ec2490ae60cd408f50f990160d1255dc5f10bf60f1c2238493011a0274139827f08d6111c2f481bf037217ec1db83a5054a2aec06780d5005212c255dc26107660edc87d90f9046e2aea87dcbc50e722d7a55dc5e90bf6111c25b83b7074a0a941d983ad15762c447f88b6709360a4c10689e8957719ac39c8b0116c60a3455d8af4a1f3098487a50f78e722d8c870c28d092e18d25e3c26117a243d45e34f4d837e06f47a64bc797a243845e38fef87823fba5e3cb1b078e17dc2fd843d1872105c1a8820b04262f1c62650f5837e06f400f8f4ca1c32c6c5e883b3076e08dc5f881eb0826106c20b8c4d21c230e253fc02d14fd41b630b906c81bf007406f50f387060d12878c5a70a3943be80590bca1db0b8c16b50eb8bda110a874c1f905ad439e78b820907160ef2164c623003208a41648060a1cb10540b050e388da3d62850c38121414386313865c969718b45a54a55a1c2274437c82eb14aa13e2870c72511aa255278bc2070582082273dc5630ad213e22b0cf171cf615845ee50df8876110c00987ba82030b3408047e98c2e1fa286ec55d0b5217f286dc38521b30dfc16d50d7870e04d286ac3650e69434e0d690d1804a04d2867c01f025d15d67748eed0aea38ba3c7c3c30f1d433630e81e0a197180c3048686a193188c0f050c78586096a136c06904da09624cbc26704520782433c2eb10cd0b2616481e08f9718bc0b14765825605ca34bc3631021154e1b18ae6869b144427d412182420032170c20f082a1d144cb83f5013e1fb43fa8f370b263e1c3ec8fc50392190c0f781ed069a0c542a986c702260b843e587650a121a5c862c4eb14251206190848097d7182c0048bea98a30c4462850c3820a3bea860c6270c1d27c616b82d903c627c40f24fd5841a3f5207cc0f9046610dc03050bf8ce201dc19e829b04bd42f6015812ea1772d9427d4a5f8032297a85cc301040140b674a902d1c1942164df9084965319bc59450b78006096a85ac0770ce2096a859c2e3118542c62d08588a15f187434450ad85d618840ef50ab8cae150418582b517fe42a654e8132a147428c1984e9185f200ac85282d690830a544204e7b861218b4384436780e60d9c0b748f58b3e23d428e4dc59b8a39e473d85051b7537167488dc51b813a4628385031d21429e4898586a14b0bec195812ea147161c2d08a6ea1430e1c16d48418432210284fc0270401427627086b2a1370b9c19b82d4a0df16ac0c6484184ce2104304860520dd40560159014a1330d0c03982589083099c14a8840a12f000417582d710cf219c16c4c578ed6083462b803ea12b13e4000861f1431424e1c282c5077942463398746a11f00b4299908d829204ba845c68b0d0e42261b490878b521cd2477c60911de119a842c55d1235)) (q (ReplayFast.packedGroup 6 0x22b4058896e8ea3082c20987868e572dd461e8bf50bd206fc2fd83b7074a06f415584b9093e239449b8035159113260dc81bd09911bf65828105163911160df81b90102037445e4081837e06e422280810dfa020c45b80b511a51bf60df81b9037622b405a88a8810306e40dd8081016201fc4a444458de601fc22246f3837e06ec46c808311611b6e1d983ad076e0e9457e8b3f082e2cf234dc06d02e1023631d808c8d2319ac0ff409d813a26946124203843e18a410146378cd6091a122c24517e91326185812e8727040c5d541119726040c5d8409d934a30bc20c8b12811b0e4c04e808d04c217a40df81b90bf60edc1d284b1054a0354088827f0c6e132400381b9037a04bc341c13105e614941ce4679951618f67918ad6822306fc0dc85e90bf612c41db83a5054a03545b68b6716e22d8c5228111051a16144bf44c98bd217ec2588bf109922f9231bc5e90bf612c460684c918711676142863c8b0b06e40de8f371e420fe40f885250f2913ce5ad84c782062d62222c1b9037625bc0578950874f007c02d4393813a02342f483b3037e06ec1d685fb076e0e940de84b1054a1e0c13f84c718223fc46068b671672199c088829312de239406e807f162211141d380110725131e046827f0bd217ec04e84b10f060edc1d282a504c2131c264c4570cd60edc1d282a5037e06ec08884c916c62cac146896f00fe2392264c3b7074a0a940df81bb037a07f4123896f126e23943df807f1e6e3c8459a8b3f03da1d4462a44c78bd217ec25881bb037a30e45f88b71093e0a4c4b7893702162e5a22bd0f70e722db2222c3b7074a0a942f485fb09620ecc0df83ad037a30447f88c0d16ce199c0888293074e007c49b88e5006a2c42202cb9702062eca1abc5e9075a17c41d283568807292446e80b113450d5e1a28589023d094e58f8b8c813b0d5c04e806d0bd20eb42f883a5030216145e3409d813a094a1abc09d005a0edc1d282a5037e06e4067825396b206041ab409d83fa09840dc81bd005a04bc179809d05b20cd41298f971809094e3d88f310486308204ec2f303fa023413081bf037a075c0e68059013a19a412387bf0f863c847b782d31f2e047c5f88573142d07f61d983ad076e0e9412940e3837206f42008403026102762f485fb015a12dc1db83a5054a0ecc1d68c1116223fc424d829303f902360df81bb075a0edc141808d01c6005c04e4253851e0a4c7f841fd837e06f449b88e5006627a20c2c49f022230e20c1c6691449038e04683b7075a0a0c0df81bb01c6027605180670139044624b849b16d9038e0c283b7075a0a0c03d82610bee17ec0018001001e07f412980e3022210f40c18c38822317a42f8811081c70edc1d68283001e000c129857304c2061400081fd00f617a42f880e3022306042c140e38002000c2fb85e9037e06e42fd843d0962038c068841702222db4335828f09360a1e31b824684a70edc1d68abb050507f65848b1b162219ac0fe825303961ea43d38f6f1e6243f42294253962219ac16e82d9066a09243e18f6f08a615cc55d41fd837e06e424a849b01a22c020f5c9c50491061604683b7075a0a0c130818500ce2ebc0818b90830b06fc0dd80a300022e440dc81bb030a05c40818bae830b2e446148c090cd617a40df81b9037617c42b98103175e05bc19a82490f86160c7b78453092a06040688c2509322daa04ec5e90be2162455d408d876e0eb4141826108d6018c33c8683013a02342478bc9185230240c28b130c762fa410681fd1ec607aa0fecc09185207f419a811f05b215cc16e881b0de6070a0fecc25181230a447b8495093211145b541858bee06fc2fd81bd030a0084263805b00b2089c21d4185985230243358185003a07ae39c8b6a830b0ecc0df83b7037a016c02c8413047210ac61283a70f262dac24a869082470eb41db84f280c7018c1298077078617ec2f481bf037206f40918185023e1fcc126801f02621e6434184b9080a14620c2c12304c211ac0f590f503d6048c031825308aa18ec137826108d6000434186850d02061418c83a5075a0edc1d98b8b00ee1a445ac81bf03760aac14985b3173a189c5c9849f14da29a4472896f0e5620e41cd418580ee1a4433883c30c1e06140df81bd03fa189c14380610416192c0e387a50f523cdc05f83d309fe141c27c86d70a4a2dec6218407893e0fe2143c4130c920f3c3f187eb1e423ec40e5902505ba0b5c36c82f317fa3e5c5bd41fd878e17dc1d981bf076e06f411c80610992104c31584010e4a13e44ec84ff0db20b7414341858206194c0c241eb80c609bc5c3810303f906165c281051769048e031825304de11ac091845506a21a0c203863b075a0edc1d983a517c206141e18519180a09840df81b903d6083457a84170836039c3d482f30eea0b6c081824d01aa115c3138b9288af2d240428b76880f018c1378253024611541a8868308d6101c0c24445837e06e437e4185830a07f63298ba8830b11141e18653165e09842f481bf0372428c28c818501aa2d6c04287710ee61db43d38aa915ea2ee43148baa830b098412682db03fa06045d58b07030a2ea2222c653160d101e0818b0484a7018c1e385fb0be21a6a091c06304e6018c08f825304de1a0c091802502461fcc1e1860f03f717a42fd84070971048e1e3801b1595) (q (ReplayFast.packedGroup 6 0xec5ba8b470516037445088ad1172237c2e288ed0216053408485bf06f61e6c0cc403b820a2e92019c63b006605b201ac2630f1100ce0de81b900660bcc8678b270c7600dc0de85f70bd206e401982f30e26433c0998549025e0ad41db83a50546001c01a8379037e17ec01d8c0d167e0a2c06e806301c62382031c1bf076e0e9415181bd11420ecc20980830072018c11d88c8807700cc1bc840705e606f42fb85e903721c4c01b83b7074a18ec15182b502661524867812f000e00d437081bf0fea3f1404e80dd0076104c041841900c6306414581ed0072228204ecb45020a2cb201dc7f10ef21fb43b581bf0376037401d803d063607a405b80b9115a16f41bb814d03321e5c17b40338c7600dc0dc81bd00660c2c15a84c914fe433c1bc85f70bf60274071c43d088619b440a409d876e0e941518123010602741f3845503fa06fc0dc8402813b0ecc1d683b480c7189430a806307cd020e00383c3010602740fd845d01c6183a091c1bf037223cc52380af1369038e1d983ad0986185c1784083863e0274312903d00c70f0c22c8ff2806b0f0c2fb81bf037617ec387881d17060d4421e812308aa11640ec8b6b063e183c312809c80670edc1d2863b054600dc1e185f70bd206fc0dc81bb0bf606f4389803300d61c3c051800d1f4a0d4422a802d025a30245f48b6b162610f4453828b063e00d44744033876e0e9431d82a300660de401b83ad076e19b414185f70bd20ecc0df81b903760e940de808300c604c43c7854b036a038c1d380b3182a2d1c58e8bb5051e2e6406e8179115902ce08281071709018e336800708ca233c0318c2d020a2e42041c1bd0bee17a40dc8713006e0f0c31d849508be00347d2802d025a05b405987fd0516020c60a40b3837e061460640838ffa0a2c0828b8c806706f42fb85e903721c4c1db83a50c760a8c01b83c3037e06ec0198b63166a02cc22a845f001a3e940968b0d01ba22cc46d8083121502ce1e1863b037e06e4040845b001a3e940968b0d050203744608910806706f42fb85e903721c4c1db83a50c760a8c01b83c300661e3c006845b08be02cc5ba810716b502ce0408b45020e2cba040c1bf037206ec04088bd016628a403e896c816702bc05989c280670edc1d2863b054600dc0df81b9037600b400f812d00662d9c59c8b110502037446088b311b624440418455121500ce0df81ff16da2cac58082810066236c120826311f20e545af4033837a0ebc49a803500661e1a1d7c1bb0482098c03e8b5f12f60e5630e8394850306fc0dd897111d201f451741ff837e06e40dd828b12e226a44748a2f016201f43fe8b3e806f17a42f880370b0505b65fa8105171104460828b44806f18ec0dc81bd030200dc61c8bf102220094098812f0a4a0bcc0ff806d080904460dc863b030200dc61c8bf1182202342fd83b7074a06f414082a316e20a2c088852502da04bc179849f0ff905b60468181006e17ec14083b7074a18ec1518bf118222dc4145811109ea149461c8573037e06ec0de80070002007c5c18b1b16861a4406e88a1115a045c473411196e230e40df81b9037a31a40988007003e2e0c58d8b4301ba127c47240378302023431d8573076606fc0dc83ad0bf60edc1d281bd022230347f8816d05020a8c5b38499075e11343c187f90a4a3cdc790813302620fd4179801f03de2c4401b803911490ebe0df81bb08d602040558b3882db0e941d983ad0c760edc7f88181181a06e40de8025026204bc29282f303fe01b4129411182da18ec0df81b9076e0e940888393854a1e62088c181072605b40368110872706e40de816d004a04c4292866b0c7615cc0df8c5d15b203520ffc025037e06e43cc859d01a105fe1c98b8882db19ac0c081b9011a18ec2b981bf037617ec1db83a5037a0a04151816d02fe0ebc5f68bab093207fc2928c690262001c00f8b83161a2cd406e88b1029a22fa1d7c66b030215cc0df81bb05160ebc222881b08d602040558b3e888b1fe43ff8f2108771d7479f43af8ae6126422985850ff105fe279816d811a0edc1d2863b05462e042f483a5037242ac39f85fb03020a0433583c50c7615cc2fb83b3037e06ec2f881bd02da05bc19a817f18d204cc8008fa505e60ebc21d84991f9a0a2c48c8c01161a2cd43728445122a124c620872288772fb41f9c63d1fb10ebe33581bf03fe2fb40c2cb3f162e0a2c06e88e882ff19ac0c081b9037617ec0de852503fe2fb47ec828b0f7e1f0c79081f11ede0bcc40d812f219e11ac0408001103a2cfa0b6c1b90bf60604140866b0c7615cc2f881bd0006001c033816d02620b6429284f505ba05fc2498185074e0c7c36d844503fe2c5a0c2c5730bee06fc2fd81bd082610f421d80590462082c0c284530ff21fdc79b8f8707e607245e6417f87660eb41f4817f13720ebc1f5417f8ae611ac40d87f91e6e104c0bf83f3167d05fe20981bf037a0fcc0bf8457030a2e4c03e810b11491f2630d868e86a306fc0dd8b8306a2028a3cec961123a04644b343a7837e06f41d34795837e06ec44d898111f601f451c43f387e62ba45b847938c2e4112348c3b3075a0edc1d28b8f0d222e5a1f9c18507e51e0e24c88271eb611323b9c47b0f8d0f861f084fa8ee302e47f281ec82ff2fb42f481bf037617ec1db83a516da12e4155829302fe) (ReplayFast.packedGroup 6 0xcc84b43bd80662faa1dbc03314310ed60199004876700cc54743af806643721d6c03321250e9e0199084874b00cc48d439d806642521cbc03311dd0e560199082872700cc24043798066439a002c03300090dde019906486e700cc244435780662de21a9c033205d0646019819086a300cc253434f806611da13cc03304f10c7e019851485ef00cc1b94275806609d213dc03304f50a460198922851300cc5f742578066095a127c033049d0a0601989ec84a700cc432424780662792122c0331681090e019880e848300cc43140438066010a11cc033103108de019880683ff00cc3dc41fd80661f5a0fdc0330fcd07d601987de83bb00cc2fe41d980660ef20e1c02d0066180c80e85c3140a13e4538894c837b11cc0de81bf800611920dec41d08e611941f380071ee506ee23d861b000e0004467900307cd06e6019847b0c361eec1f180030842107c20e883b0faa17f42d18687036b1a3c1658aa0835f12ac46741a5812e145a0c2c0192192297c30b859720121a0432e86610c4a159c368832d0e45060613b82cf219105fe4188f31093e0a3c3348a77048e1a9c824417980e220ea0b6c06d034a406a0a8c5ff156d053e07e885d218d0536098813b864a052208fc0330026108c29f840b081e180c08f9009033a2084267850b20f9048e29d857f07ad047e30183fd07cd04463118754821f186c23d88cf00060f9a084c01301bd038e23d866d0d0d02de00887e8816b19ac0fa40b384c61d64623409d88da206a046c263010f3eac5454083866a1e22040c26f219901fe3159042806700cc3298ba502062ef203ed03503dd018e24f83f480773f147cb4039841a072201bc49b0cce412a019c037006617dc2f481b90bf600e44058356807318ec01c8b35165a00ec59f8181022100ee01c803716862ce4019811f066a018c595803b0d3100e6019803700720d5c01dc1b903761a6a01cc03700fa0234019811f066a0ecc0dc81bb076e0e940de8083016600e45808b5f16ce18ec131866b054608dc5b18249041a1ef44f1899312ae24a44ef8f870b6a056c2c8828902160d3c0e14039816601f401b808d00660ecc0df81b9035e06ec1d683b7074a06f431d82a3046e00e457c8ff116222f1410680dd11a222ac44e88b51192231c2c8835302a216d41578291010e066409d8ade80730edc03e83b3016618ec11b83a50546020c0408037011a00cc08f8335037e06f403f8bc11612018c14580dd179a2324450803900761084470407f8cd606fc0dc81bb04c609243e187bd0eea3e1c04e8b0d0516234c4cd895f00fe1df204ec2630bd206fc0dc85fb037a037404e8085144222dc44f88c7016a0a2c23586f317f200e425984210f2902ce040807d076606fc1db81bd003e004c1d38059086a18ec11c4083810201f401b808d037e0edc1d28c1116e22f4431d826305462fc4145809d0b662c6c6268013086a0e9a040c07b00fa00dc0468033023e0cd40df85fb0be20edc1d284930c760a8c04180b30102125408480b718222fc458d80e317a102de23680b6821306fc6048be916262f24071c28b013902de1db83b3046e06fc05b8bc116122f1414580dd11c502de1d981bf075a0edc1d280b71fe22c4410680dd119902de13188f681670edc1d982370be217ec03d8493011a2c045af8b6316ce2dc45b58263041a11b44f04083876e0e9431d82a30be217ec01b807b092601f40468033023e0cd40df81b90376020c5af8b6716e22dac131810f08da43d446b8a290dea23dc00181710c9d020e01b83b7074a18ec15185f10bf601ec249808d0bd212dc040407d8c7600dc0468033023e06e40de807d219e00441ca407d837206ec019808302e201f2041c037011a00cc08f83b303720edc0de8003000e04bc16981e503ba185c11d407d806e0d5a031c66b09320a2c7ec85850f7d00de019811f075a0e9401b8075068900ee106821117b100de019811f074a0eb40dc81bb093900ce0df81b9076e0e9431d8037006601c41c94033806e00cc2718063006601f401d8037030216041d283ad068a0b6c179839d189101f6019863b006e16040bf403b8c7600dc01981b90b0206f42928c690262001c00f817f0b020e941db82a304a616041d283ad068a0b6c17984e30076018e2638396807716041d283ad068a06fc0dd828b15ae1ec4798806300762d545938bbd01ba054c456403b851606fc0dd88df12d2090c03e8b54806718ec0dc81bd006614940998131061600b401d8bf5180214a45f6403b837a06e401985250262007c016813305e618ec01d81bd03721494098802d02660c2c6248529020a2e8a031c1bb0bf6120c40e403b982a2dd458e828b0e5500ce1db83a50c760a8c2fb85e9076606fc0dd83ad0be206f4019800118d213242a5806310b20044007851b050605b401d8c1516ea2d1c5cc8bd50516098c516892f022e257a031c0330bee00dc31d83b3037e06ec1d685f1076e0e94031870f002a146c12283b7076608dc1d282a30dfa308401d8b9917aa0834041828b16e9020e0dd81bd13d624ac08b895880c718ec0b68c21164e06e40198003076e0e9431d82a30376018c19a816f0166020a04ec0dd04c6234a041c3b3037e06e40dd83ad076e0e945ba8b47176e0a2c06e88ad029e22e2031c1b9037a000426483b3037e06ec1d683b7074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2744184862d0c751c2616b83d709f223ec38486250df124d60398343009e1c4c12e43f1805a0c2c1f882b892670b9417481d89263003c7b1492f88f6186c3b9856507d524b625484a303ba159c40a477d882a1df2020c06b002a05ec020877e91870b94461492b86862062494c7eb1f621f8c790880d83de1d5e36181c88b670a2c3ab8a8a8b0b00bc317820486af00ac1ab4185846210d40c2454f940e3c8c15b4481884212020bfc49f000619b43b9847b082605fc2a7450987ea027c79b90c488b3000c18bc61f08b104f610682131b85046608c83170a1204f440640c387820f0c06184b28adf325c2d98c888a2b161409843338ade0ccc39245058a0a145475f492380320d5a48ec02b12370c1c47b491983fe0f9a422c2df10b6083c7a28844922b1fe479b8aec8473005c11c491188e60772485c20f0eb523ee16d86fb0e0923e600080030b86171c06c48f78c760b5a479c57d11e319b43ac41bd894606f2477c17900e20c7c25288ce91db184430386050c06175c4ae48eb8e0e1c0c1c18a3e91d3125c47848e78a7e00b4472c13b09f1238e1eb84fb11c314dc354c50f03b9011e35a804710b5028e05186a90149237e30186dc91bb134426f80d08ee310543b88a9691b7129423244818c2a103c20684810c2a227208fc023023d236630f851307c60f8480448d78a5e051409a45ab8d2216ac40848d39f5e11f403588d18c0a1192408c69110660d761ae8810919b082c52f48cb804a06c2462c135118a1c1a062c4d50189232616b82d9066a0bcc1f9430f804e0c3a463c5c10b11230620a8f8e917f02ac3479017031922f626d868a9177299c29ac12f0a6a052245cc3d9135a299a45bc1d904ea22d611581e091673c34455c6b91e291cfe77086b71db51c9e0818dd08ba7040c71c45cb871a1c9c316873f0b96174c3d7472791560e3417c8741147e1cf42f183091b321d1c7bf87269163040c6e548ab871a09ec17cc2f921d91bce1718042844f089c37943318b8e22ac2c3833100e203342d08464915b199c50b47778cce1dda455c5c720411e06038878091530004315853d0b9f0f5c27c901d140a170c2cf8be303b90fc6315901d0e12173c1c18740823714f44ec40e981d20fc408d43e98ada15a42f985eb07d2124a453c1d90c0609ec54f81e4914b00ac10047b78cde1eda1c9c359072522862e184cf03b9227e2b58722913b17241d945a78c2a004c4a28af108e21b342ae85a70b9212040ee489b8e2a403c2d486d8800b185c0028ff490cf0f0486048658c46058a431c625150520062a284a908151bce314880100420efc21a80130f9a017426d8ab1017a0224379485d8532080242cc48f0f9920e61cf83ab0545207624c83f490330b643eb82da902b13ec27c85770a5a0772407c58108fa11cc23c80750a16077440585cd1271202e0bb817106ba2baa062c0c513dd201e26a81dc8fdf275c41185c30906005c3b9861b08de1eec2b2891303b9024635a870d01211fa61318636856f0a3415b47e78936199c3efc46d089d1f5e19083b90bce2d4c02147bd8c5e1a823dcc46d13b90d2e2ab80b884af26341a584cf04ad04063cc810101b11e8e5df830d071642f23d0c7a1082a3e6a3d0ca7d1c511e6e3ca86008f2f12641ef441b8836084c0e489830c851d6e3ad81c88f2b3cd405f83f70ee314947fc83d0868314941e5433b80e6097412d834106761dc2128c49704a23f3a3c4c533085214823c1cf35017e0fd43d183ce8efb284c7c28f370f410e9e2c083a707ad070e29f81c28ee30a540ec43cb882a0f2c4c8476b8c02106460743a78c0a160403a83a68387070c1eb476789f215dc0ff475987ae0e9e1d384fa8eab129c5fb90aa8e570c1c51d471385b22414021470f8646076237ec01f0f1d03b656780ec8def001c00080a88deb0e7c1d582a88de70b0c07e46e58b8612da36dc68714021a2a34dc46108c6181400183ea8d330fac3f783e28cab157c0ee465186be0762257c5ff14e910162028f7e86db0b3c32a8aa0833719444ba413d8ece04f208bc1170879046e1b8819a822f12bc1b64115822a24c408b8a34822b046c08a893282e705bc0b980750b051a464a385948ca7169c327c4d703b9069626d81a48c7b35b41478e6c8c77082478b8c3105b617f61ac837f03b10ef6314802b060e184c14483bd0c1d0ed600c802f0c5e08143508a5f21920e141da41f5919e186c3ea81f50ee517ee28581dc87ff0ffc26884428bef125c1468fcc8be31ae44308f8e873b144c1ce410189aa04022f4c3ab073e0aac12c45c5893e0a4c3b845bd833e04ba2dacdaf042236ca2d9c20f191516c62b28ca28b23133c0524585a1ae06b228bc1071b4514167eb8ea30a0a372a28acf8b1d4913de1c2804289e7170c1b644c98c5e1bdc50285c303b9131e2e1859f0a160d440ee81f515dd04ee09881370ad204ea261c025033e04c2253d0ab0a820ae40b583d6893b098c0e5448989fe1494872436b8c4e00b449d819d0a7e109c2e1845b140a15e40ee436786760d9a111c221044607620c6c5b106d60632240c4cf08ef10b41f3445d8b920f9c26783b288b713e462983d688b3144c1db42398c2a0f9c243823888af15742a544558ae613da1dbc3b709f111367e181ec883f0b6c16b8a9306b20762019c03313e1101601988668807) (ReplayFast.packedGroup 6 0x24bc3ea83eb122623bc28e45c581ba17120f5c5d7064e227c20741c587a607143f282dd1e6207aa365c6cb03a91b1e2438017202d1afe80490f107cd1a7619e81d88b77070c29f893b0632116a14fc6b511650a5e3028a3309620a5c3b384fa852f26fc2b281dc81f70a5c14f80430bfa41a2024c04901f508ce19182328b6f0a5419b81d889931724068444b805e1322045c6070c0618142dd8d110896186404586330b6e02f2225c44b09cb0414681444b8896022c2728fe11a7a280c68a8cfb0a0e21122efc1d514563e1c7e2880c8bb315f42bb85fb09f116de18585d8897f083c1458f9c81171844045844b838602f20b4c98302d22a2205eca0301790c761098419131e2a2205ecd19097e112c10780bd0c3234cc18e81ee86930cdc03787b703b10c7610787ad1f0e065c67c40bd897e112c25a87b51e6a02fc18e8771097e112c25a87ad1f0e083c05e81970c3633da18ec4bf08960d2418e84e58c3634a218ec4bf0896242c16e831d0a52139218ec4b512160b7405e87b30dfe0c74272c61b056a34b21a4c4b50f5a1f647c387b5017e3f141078619082a419c0e483d10c82190c3a586c7169a34ec1a484e51455153603b87588897112c25fc6111a85022e3ba808a88973464179820f089615342db84bf0f4a1afc0e445b7940a34140818cf88a9b0bcc16b820f05ba07243d28f21097e272468e44bf9e4207b44098f37082a0fd434e86408897186c69743498fd61fd420a83f507ee264422583d10b6e12fc1a485930a9a177a4d5c7a90f6a20324c5ce7b13b1176653f85d918b5217627f8160909b083c506892905871fd43b840bd8c32186c695405f800e000c02f8059017a0b0c426415587ae18940aa4221844221720bac4fb05b2154c0ba47e9893e2a144e14775820a33f2045c6111a7102160428fc901163b140348a2f1dde397c501898b1d2e28a45044635841a2832045ca17145a26ac1458a2f1dde18d40f882f3011628245058efd0cd612640428fc90c0e0b6c19a85ef1f9a056c4168fc08c6b282c77e866b145a26ac5178eef09321ed47908f351ede284c1fc89bb09de14942b983d71f95022e5178eef1cbe28941068fc503d9021651689ab14163bf476e8e5f08da18d40458ec504c61fa47778023141202143ba8a3e811718d45058efd1dba11b451689ab14423bbc24c801f0116282231ac7e91dde28d45018e97145a26ac14586348fd328b44d58a0b1dfa3b7423684990fd21cec50347e994163bf451689ab09323b743fc87f71e6e3d4c1fc83d30a4a13fc507463594163bf476e846d145a26ac72f86030cd6098c3f486350f8612644d78eee945b285c3038a2d141222bc7e48a39147e281e5038ec4947f1f0c3d48a0b1dfa397c335882984c620a251cca0b1dfa181c4578fc91dba11b405f8f6f07a613fc5038ec5103615cc27484fb1f95281e5028a06946b3b14510ca21020e28147e049898f521ed44c44a2d945a3bbc517cdf7020a2882516ce5f145308345068a259dba105c5058efd0fea1fac2258a2307a228ac29284ff09ca13e47e54a2183863f2a50cc00f13d1285e5018e96941f13e42738fca9417282c503ca071f8128367e28fb11019282e1d38fcb020a37da504c6190c22337a503c1031bed280e015830714052816302807317be24d2501c60311ed19461bf865094030cbc52c49f180a2433a4f7c0971ef527b6195814886470c8c4f5c32905ad06960d280d4864b0c9419582d693d30f0c55149e793ea119c23f81dc93cb12b40ee4233846607624f1c32f1869278624683e4903f120c05446a3903e1a8a4b6cfb120a51d065ab87408e0f1c1c4b68d6a8e0f0a3c83b43898aee07720aac71510c61c1c1c481548db31b6436f8567206d243e016908f026d194e106875a87ab0afc1618c5e822f194c1ea890f0052045a0edc31103b513262cf8be309911a8610f86a0913b00bc3178013018e108c4ef889d0819277e2378afe9307084c0e44101804a040208bc5e5022d1e764c182d68aab199c7b04509882a142208cc5550231045608a879c82db17940b64561861215824c9c99312f11c26009870891db186447644c9805e13224eec2f914a927163348ae0858f0ca4163404187860102061c5d10185235e00f88d691571adc455489b8c26226a42ec02710b921960098864900300b440049c38cd240ca3e5c0110f9506e633681b881c7186c07141af80e206ba0c0c019030126d63378b68935b005c83c49978022265a4d0c3371341058e00881629143168445046538aca194a4d4c5a314c11a563348f4e8c7f1ad431f83f90d2a07524d2c48f04fe264c06b49a3852a1eda4cdcaf70eba060a4cacbcb0b09264e08880190f76165c41e836d0d19260e00f802509f22fdc854498180560c1c09a44818c4e1202412c2a70586209415548bd89a61a2a298c5c903ba14c425844e189c222f24bfc2cd03b125ee2af84df03b925d62b1812e92e30a346e5496d851a35c2143c66b050d25ae0828cd692d3140487249678ad204d2168c2d1213925861d582a492bf08342a7c2630a9d257613c88be8b6b3e7c25a41ad8b8e0e040b581ac8adf0dfc02142c7858e401a09ec56f027a16d24acc2cb0d65255e2d085c103b9254635781d8929b238c4a4c57f03b91c2621980e10ad2016a37dc30b0572150437d87088c77)) (q (ReplayFast.packedGroup 6 0x199422e8a53139638ca365c51311b231041f185c12161197e30a8e39157236b43328acf122228fc72182df14562b5c7d88cad032e10d4578820b09fe1b2c32f49119c5e38c4463c86b1222310209fc3bf027d11762898c4110d628a4463440d85e6020a063c0130046031c211845d08192b7e7d48fa0935f13ec27c89118ae614942aa45378a6e3102045ce2505c2022a2ddc46d135d0b860828dac8117022c72240bd89f613e42e089108117383417080bd1c7238043e082f31c6216ec0458e3f15fe38bc3da84151241022e71883c516020bcc5098f21078a277c28c808b1e76130205ec2e115be38e470083c51c622b3c580907501792c068218a3e817b28ac7d883c505ae0b7428c89df1f3200e405e8b03194d2b7e17087c11c711fee03487fa8f830f14308851885c338c43e08e0d15be2c041798e0105c238cc52985b485c30bcc5678e2f1c7e083c073849705c12c067008e1b1c7e0b6c10783351ed52bfe25a8e3e8f8338c43e08e0d1c720bcc56f8e1b159e1ff67e38e2f051a125c3fe47c19c1a1f0457ec2d705b62be61ac834507420bc251fc6b51c851f0671887c1147e2b7e3358e1a947f380451f8adf14a63f1c7094adf947e0f1416b82db17760b7419a8e1b056e0fcc3298d0f1ace3d1c6564a3f85ae0b6c16e833520ea28fc3fa8a2b1c5e1bbc5764a3fa0ea3ec43ae81c903d2092c70d47c187822eec33282db066a1f045678a531e39277e2368f389397083c2ef47fd83e21ff43d886eb152121a64e58e069027104c839408385ae0b6c16e80828f832b3c70947098f823cca2b4c12f161604d22a8ca3b0b9621a212bc2570b2d152613d90ac851300ac14445438c5a3142207c93305b10fc6009862b0846008c20789df0a860eca164c62511d61c5456f40c98a920fc2044c01f0c46004c2118b1508e21afc29987090ad228fc04482c9026203242a8463f83921e947c38f37102618fa577c02d09012ba600c840481f703ec12f434985ee0cf41a44ae1893e0a4c2264adf8e320bc24b4c52912d12b66008840495af083450981d51e423e1c563c1ef0d8600e2520c2f9060e274c3b082da8e6318841758f7f05b21b641be87310b1a0d123f0c7e11ecd1c2e1eb8a4109f10c7618e870b02d124464888ffa8ec3087401087610ade0802101c2030ade1d1a559c6291239244655984fa8a6f14f429b852b0c3e144c514891103b9162e2c58ac70ec52b5681c85de86a30d442054acf8a7e2aee01685ce948329048184ab78c3e144c4358c410dbe1704559c5a30b112ac61838f7e9553184c4334aa38a02011a54fcaed092e2aca54dc3c320bd12261eb848909f510be219842e8df71bec1eb4a97804218ea02fc0270362088411180131562076484f832b00bd17be3f485ef0a4a064c3d74a8f89ea355a0afc15f093e126c77346558b82195235ec4970d790ade13182b6951714bc0ee4a85861218b4541c02b11ed22c64588e0e94ff389453ec1031bc128e613789928de73edc37946a9805a14fc205819d083a171c35484f8945b28b4793417380ea233c41d80cd02e51f2633687c889a3134c53741bd883a128c0de8a6d09a1234634788d10d1906d60da90ca902b20542be84fa92c30dfc4b08344814701ac051491989a6137408748d18c222672302c61f0a2631040ff83e28153005c05443698c3619b407187d506d21a2a1f2c61b14e90e96035850f07ca0e9451c80a309be135446883e6874b142c28783d7074a1e140ff84d18c0a0f9a1f2c581074e0f5c48c8784852f0f941f584d1052d29d6336908a93cb12944f248658b2e26e443289230aca110a538c68b0d0e0da61b482b094db000400184650c1210324bbc977021d29a629d8025035204ea530c01700d607d252fc5e10bc6147252cc5771889285e287838903ba285c1eb4a55805a04ec2e3819c8c9b19345eb414d829a04da372c6e50339291e012813a8e9b00943a645fb87ae13e42bf85fa948b00a42054a3f8046102a51cc50b071124b63c0864d8c121932492c62b125a2492516c00115a9273600989cc91c31574354469b8a5614dc23c88e11472181434d48e18a56128c470838909f51a6e29b852b08f228e4304869b083a28b457f469b8a6e14ac23c88e107121a6a51cc1bd071211824d6c1ff135928d600a89e8848f091c40c425383ba26fc40a424786460cdc19e824704a528be2d186d6945b00041f34a298c3e3fec2d1886a93c3077448f89e10c2a110a4f0c0170a1e278248fc50f123d28962f685f30a3a244620e900907c600042678afe885f10bc0ee447988f22442510c07507f6255e336807506a611921fdc66d08fe11d44ab83a4872b19b40dc847b037a0e543ea846100060fec3b94a178b82172423048db80e2236a507c27b0ece1a3c1b281e4837f0f8c1f584d1037d2836242842f00261f1a2d0cbd70b421e02505c6b503aa1f6c42d84ff076d245648a8c12889718bc27c844b07ad10ee7e2843a941301d42c08396940f1c9c70949c9820637d24c8c1031be50e262be8388931f11fc23a81dc92773774489c1031c39242e6528103192922d60838cf09167041c0828da48a2f041428b480d820a36aa327c47f0c9d190610886408f6722d40ec464f80aa40a42a2864e856f0a3479282b68ecf086410d81d885130c1c14446ff882a1e0a2ebc07108f6) (ReplayFast.packedGroup 6 0x13b65098f771e6e13b41fc4b9d89d613c47ac4b99820a376a571c95f1921195633584970caa2b8a585c667165e2c2a5cbccbb168b2dec409c20d168907a617982db05ae0cd416e81e91e651fde1058812838b07147a887f697270a345794b91877e3ed23fbc66b21021fdc3ff8f870eba20a25c7cc770b4e353a5c6c2a7055a22025c5cf570e752e261df8a56970f0aac1c58b85984e05da5c1c1051b992e060828dd68c73189431c4b7f820a373a093c49b024d027e20b84970cce027a5bdc4170f292b8617a8ae10f6a14947b783d70ae622b25bcc5250fee13e47a98f2a96ef3b4435a8ed296c72d8c4564b759fd222b25b8c66916d1218e0818de28e070a4c3338f9c8c731c5443186390e05056e145866b169a155c7b780bb02b6114a4a7c625129d2bde57b866908752db630d83e296d718541f14b698516083c46482bb05ba3f4a5b3c2f305ba1d6a5b1cfe905e9244628185011bd91a4608389108137165404d869096bf0f3c1e9841309fe15c25adc02d13d12d6635b8b3481cf08340734b57893e284459c4adb95b63f52320c263081910a620c8640846f10a411b4783882e1e0a5aac21116592ce63e187b516712d363da87c31e7d2d2635684b8968f275c24180a295c71f0c3da828d15c63c7a5a2c7a90f6a2b1a5a1c1031bbd2d0620987c68edb105c3c18988807300fc3b687a50071103633c840d154914ce0118533028a145259cc6691e7d2cb614686691f392c6600981f49623178c28a4af395e63f5257fc1031be12bce16e81b695bf19a41468a989433008c50c4adb85ba232256ac66904c62b7c0e54a0b803e2862488c1031bc9236613180e6908b040c6e6481d85c238e23a4c2e1017a38e21ddc56f202902f637d8e45011602f41dd8e0d0c5e38c483a8a2702a228fc717845d092e3894386c415013d0eee718907507761c345858e2c8e1b0eec5138e0102a2022c71881d51e5e284c7c387db1e623ecc79b881d1c4a11743868aff04a2180c5098f371e5e3ecc0ea87db1f0e182c46c8749002616641db885f108a13fc4a18a0a91b3321c0cb8ca88e1b054422e8e01144e022c71882130c06182c6568013076e13fc386874910be282c4a1882910891c366d38e2b05be011a374c285202918fe4e98b1920290eee05e808b0c5e383205ece01144e054448880bd08ba39147178dad0c7e390a05ec3bb1c4a39144888a271c02083c0a88a3f1c5e24a420a80bc877724445138e01041e05447188e451c5e389420a88d90dd21c343f18e43017b0eec05e49119c020544718907515aa117408f8b2703aa2b5c7c3891095ab3894722808b1c02289c1078ad5147e2b6c01880231c6241d4305819d0a7e15cc27c845b081613fc818841307a22fcc3f187e51f7e3c847d982f31f2e42045784adb82a200b40ce853f017a13cc8184a2782a238fa490c4951fc61b9a3a4c6030c16248400983b710be13fc5888a0b115e33c43a48d0a941735243a48d629243180c6548cab190e31bc16f8017141521163018e191c1e385c5968da305be199c0ea80471f0e13fc4c183b70026328231fc2df041e21147fe863e8dd71b8c3758a2684a3106412848d9882a083c2ef8643124220aa3fec49715b50716335826308da0712324c2bb11b21eb225ac28d041a1d8c3d68f6b1f0e0cd441f803884bf14a435c8af282a3022c31281511c6212d43128b3914a641d43778e388087010c12f415181161ff43128e450c4e05447178e3120ea192451f8b0a965f125c59741519c622ce47129075092e182c4d78b2b09fe2c2c0a88cad0ff6343a59fc2e5167b0bec16b40fb80de0d2407d82d8945f105c7b48c570fd920363338b0a8cab3cd47b78f6c8c93180c28986cb10d631042168649145e19523fece310116199c31386250ffa294c3008f351c5e38e4808880c8ffb189472286291c1a189c59c86671616386c14686ed0ff92ce63138e2e953f0e041a248618d721bbe43090108ddb1bbc3768a9e966b10ec5154b0788762c1c3fa8f64965f054427f89ae856f098c2624083856e098c179808309892cb670c86b51c2d2c365868e229657105c04f49e393c608f2593ca3f1c892c7e0158225060e082458ec29b0b6e0b6a391c7231eaa0cb416b4b1b9e6a3dbc42f4b178e1a084c321481d903a38fa589cf371ed102f630c80bc903b277c3008f35078a38bc20a8901103a13fc57884f9151314945444b119a1a22bc6b24b0d8d6a388251bcaf71e663ec419a8a370391022e48e808a9617125c1ef4adb882a19ac04fc3f5013e1fc427f8fb315b613ea584d0a505e127361ce845913992c1e24c844508a52c1624383e696071adc7214b0180de3d22578cd6715e232b2404c8eb05b50b2615a82b906160d6416443ef90a20d12045c2e10115063e30080bf10121dec7bb83ef031d2bc64578d0e83d307a40e44ab9882e315a045c08b1c7123667c38f988117022c37dc5410df5197e83784fa811738340458e44896b203471b408b85c23804045865f11b238e451f83bf1c6241d45098a2b15ae3c847d88acf1222004c55c84b515e12bfe6d381971c552bc60098a2b1f620efc7148da91c762bc43cb8d6095e322bc4a18d0904aa385255cc2f305ae0b6c60e82f107420ec4191832b068a007c4a187fb1f2924466538ca91ee2321a46cc08b1c02197c30f83bf0c1e))) (q (q (ReplayFast.packedGroup 6 0x145602b802900de23141eb84f90b9e167c304893508b616242058bf30b1e13ca288c1031b9112d6309851105d21b7a22fc103017910263338e5a869f199c746426584523ef20cec5ad0d11046e33688fe80af015c1a78265119a046c29f802d0d562aec0ce813109f21cc42bb86e482370d3c13280570c5614f44548c6309f210142bb89250812046a212c1031ab108de205857d046d0d3e02b84b50bbe015a0d6c6691d75015e02b826500ae14fc567811f1452067427c85790a16239c0d685fb0d520b6426984cf107a432a132c69b037a17640ce405784ca35a41328057069e109428a8d7a884b2e4c6428a0b0a7e33bc4a2826303e6366a1a7c265176635ba132c0570d56099402b8867119a14fc016819d0a2a0d3c09884f9118a394c73d845f0cd223241c4840b084a2a72466c6ab17ed219e1328bb31c99099655d826486d719b4308886684cb145402b86ab15ca0994466836b0bfe2da40818dfa86d72b9457b826586d62ecc02b853f005a2b3c0ce84f9141213fc1a788c513d2117c68c840b04c6104c0c1826507a12b9602b8acf1412248670d88e382063762466cb711c7d22fe2c080750eb10dae5d9836b0a2b015c3388935005a0d3c565436b9d4e39fc5b88ede80af015c72d80571b2614fc56786090896015c1b58515126a3a3477f8b711d7514565fb8fbf05e614fc27c84ff089600b402b8ed508b6102c20983d10fc63c847cb8e8c89471ad4780434f80062b3c30483970afa15dc000853f0a2a39ec1c4834f0036128c5d848ad8cda183a44fc02d0f1d1d960168aca8e9f227c32d46eb8eca0b6a2efc6eb0bbd11162228d9e8e7b1ed43e186948dcb39ec291405780ae1b94375c40505d6004416c81ad833a06b447346e580ae12d422385de8d2719bc49a441d8cde10722efc53f005a13e44ec8a150aca1b9420544c78d6a37f225ac1c3005a14fc00c811f07ae131c1db441d84de42dc040413b85ba233202bc75500ae35a402b813b1b3d0b4619a8fa682772edc02b88e302760f0420e853f005a2b3c0e1819d09f23104304857309fe14346cd8d830bbe35ec0f984b504c63d641308c8519de11ac345800f05a222fa2efc4f909fe24d45fb814d0ff6438c677441d91c604ec22384451e5e2b5c7d9853f005a067427c857309fe167c2ef857f08a6248424a840b0b62077420e842518f5177e5fb8a291315111635a8d9c80af04ec5db80570cce1a4c0ce85730bbe111472845df8cce2b942ef469380ae04ec5db8447159e06743048573126a2fdc05e8fbf05e61a4c37581031b691bae1078b7503dd1a4e0818df880af2edc09d80570cce1a4c0ce8573088a394a349c19d0ae6177c1078b628bbf199c7638445888a22b202bcbb70d26111c02b8bc908b9015e5db813b07822b3c304893517ee015c333853f033a239c27c85730ff613fc72b90e31a21015e22383c10a7e00b40ce88e71f7e04c427c845b0ae61fec181833309fe102c39e805700a6199c2ef820f1dbe438c6a145df8bbe1bac3a74693976e04ec3498bc117862f24732866717792f0e2238a2897831a4c333813b176e2f045de8e648d2704ec5db8bc3178e199c3498bc4979324d43048ace978f111c5678609126a28a25e1c13b1786199c5e08bc59cc61ad4515843b1ca52f0e09d8bb71782199c349c69305e60b6c0ce81ad1f7d1a4e5e186b50d252f0e7648b691e212f065678609126a2fdc4c5c53f005a262c0984bbd9e262b965b48eca92bb3b2435a8eca91c7111c830413b976604ea3bbc17b01ae0b9c3b34729908226840ec4537868601cc39489a1184d14ae70181031b75100614789fc82771d5455d844702761ddc5dc8e7f177a14dc30f8c410a2614ac20088e3090a0f8a3bbc4470a7e00b40ce84f90ae613fc333877714522b923bbc19d027615fc5e0413b888e14fc0168acf0386067427c86090ae613fc3338f5921c611ac68c813b17ee116c7df813111ce102c18182fb00a601344ae413b833a15cc56786670a7e13e427f90e31a3235bc304802d078224d44168e730276064c1478776945314fc27c819d2062047c5144bc18cce14fc27c819d0b3e15cc0168f77092a102c2d881dd083a39fa490c9211eed2ef65dc845d1cfd2ee674d8b038d6a3a72263c4c70a161aa40a64ae583aa3ddc7a984950816104c1e88fd11ad529563358e7288ab13fc22a4481803212022a8c3090aa1285e2858a168a67178c29946cb8c3e1b2a1d2c01707490f9623d83e4945314fc52a46f38a2628a21b4c47b06d10f561d583d4875f17841d745d78c36175a2dbc66f01f5137e5818e3888e71bcc16c41bf88e606fa14dc29b0b6d012626f804892ef2a844bb49e78cda279a08bc565022d23ee47d83d689e7170427947c18c4a1f02547c59f151d1f2623d87c8853f1b8414f48c5878a00322a6c6710a991a861e28ae480ff0f0403f45a58c521a820dec4730379030e26a80c282cb16940b245e9861623120bfc61b02fd0d8617883610bd124d68268935070a013a5dbc44706d52ed619f8932976718bc48e43af8b460ebc27d494d8d6a398a471c94d0af2238a1a6c57906992aee29f86271575266649982d686cf26641ec4099833e0d9c0b7809918552ec6212840a975f01b45c84b4188d62d022ccc20f0b312eae24b84ec9753232c2d54ba5820a32425d1c1051919) (ReplayFast.packedGroup 6 0xa7c02581db062327243a4430f820e022a0edc29f0816012e14f84c9061e01b4013819f09e60c442a1804b03b6088c4f8854701a212c47a184cf0b0627cc1ae44c980da24b418384c9167624723d1c1051bdd1bfe077800f00b11b8e24a80d2853f009c31d829f08373bb4189c1051bcd0a7e4808313053e264471b429f9516246c480904102de1bfc784829f13a63b6c3d182dd19ba106c37181688dff19b430080711db61bfc78449019516246c1898a8d120219a4765490194f2041c71e8e23120236aa546ca010a521ae45098f37151a3fb44114a8d8cc6006c18983070f462bf251bc3070412081c142820b146d2a2e48d831300e219b4433c61b10cd29e60838a5294ef041c71646918d22389a351c6a31425246e31480271235295e35c8ef49203140c4804313804e18ec0388663060e067c189892c94870a7c7874a1d8d7237fa3a7c74f0cb9012e02584f2943708840ec4a018cd227a60828dd8934f17b42f9851c932b105420b8cd28dbf19a470d42ef85de1b7a1aec19f00da20cc1ae8170928317842f5854b029923160b788c500ae3962478cf6f024d1ba630489348d2f0d0c53d404d8ada01340a445358c5e0c1c39590db20451456017862f132a0b3c5e944f38c5a009c0cf831103b6290c29a41d380e6015c374416f847a145427981d2811f01bc1e28f49068624f40cf8905106605bc2bc869706c60a4404744f3888e1a4c27945158a2a396a380c5670e01145611e81d30a9a160428a4855a02a3a4414d44f389e602f21b0c073068624f448283608f63274c18382db209a30745fd87af1d2242f429782f1139a0522374c6710f6118e620b846d10a902a653c80a8890f19c431c4239802e0edc285823907ae15fc4f08477890e11da11cc5390dd208e2425c731128920961cb85770afa0f7c26147fd80ee19bc39887d5107611ec42585770986142c2188b6c8f63160439689f5143a12e239bc1dd085a136c1f146398c3e144c4358c4114b206fc2be8a8a84e719c44eb82730906130441280a688130894314867100ee2efc1408b72869707c431c87370f610a7685187f281330f0c03b8f490ce20d0c04c894083a7074c72e40dd81ba0d2a0e9c1d311e208f4185904d0815074e47884090ff9024e049829d03a60d2480a832921d12536312865c928b233c41d88bd86d2246425c48618ce201dc1cf83ab0556286a405c26121691ff673288611cb5068e0d1880a8e37105c3cd423d847a394a32ac5b10a1a051429785718e3615c204dc3c50e72026c4a643df8a1a269a11ec47d047a23141ef8e4d128a0f6c1ee43df88fa23141ef891d0c52395c3fe8e60847b11f446283ed047a19541e288af060e27a446b8c1d04420a0c1838c1d05b624743048a03004a111c1a290a106fe214485c87af140214ec06a84b1099e22f211ec8c508fa08f432ac6551c9928f61e2801b0b2908f6012892d123a0c1c4e9862905b6307457e82e5068a0e8c1bf823d217128a61e983f908d6125423145ab878a16aa4f4c19f060e3a444e982db183a08845da82f090bb149442e49bb923a00ac1838a0917ee1ebc748898b825e251e297814881370f142c0809b128d25361e285810b5716ac27d409b8136062449c878b0a5e27924a2c9451c991e8e542830700e2037c1108313034e2662264c19f0627007c8678bff028a0114264854a8097007c18883130a8618b44a68f1700961e8c0cf82a8929b0c442a1804b219d238631283c30cda3fca26dc4db11421d32374c42d11c10f7e1ef8e5280bf27341df89d3060e307417883a1076228f402f82a88bef1ba479943df918a1bec1ef43dd892e26ec3fc8f210bee0f7478d43df918a11f473288c7092e19a44a683de928b2d5c6b4492d860e067c5338e9121dd1cde39b8a90924b0cfc16a48ff8e2a23aa462c8c51b6d23c6223847c91cf127c80c48d3893e29da165c97705960eac15887c891a30c1c57e473188f6116452c8730852f01ac14b48cd94122472462c1051cb922ee41184c1090609cc46848a988f6186c0098a0d142e0faa433c47b0faa20ec2c385eb0bda26fc34c484b80ee0da448c87ce901f26a4468473980e23d22398c605119d14fe20a853f16611ca61e1807714ad1b967ec8f2317591b6e0838e308d3701dc7d2447d8d3611f2355c2b5061600940cf90a511751aa60828db08d3704146db464d8a061b9a2efc6711282013c2ecc2bf0abb436c155447d9cb614542468e5c88b7160427d83d70aba01d4287880f08b50e9603a8b88852f11f400b83a5052e234a29fcffd0dcd145670084f3820636da261c66d00e227944c7846487ff000400388cf125e0ffc3b9448d80ea1604478445b93ca118a225c01700ce1234806440b820e1d22080c19f02010d462368a8c8493098c2368738846f04146df41c384c6266a0d4c2630491047e3348e6a822f126c333835480af015c014853f09f2047c255864d046e045c205411f80ae047c2ec811f0a7e13e41eb80570052130a08fcacf0c1214fc1eb84f90b3e112c02b80290386047c49883510a2a116c818840b0352212c4c58fbf02622b6418180530bbd08de29f8057005212ac49682370c99130e51484f320610d4629f805700520f042ca84c3028a01341a845df81aa0a9416286da8bb3067c47345cf9686387a2c7c3b1054914f617c83010e51)) (q (ReplayFast.packedGroup 6 0x1fb47c380691fd618fa09fc6e9027d089e02b87310cda212c30d847b00061eec53a8919142d070e0338aad189501a61838e91163a18fa01ac03700d2015c1e28ab3060e274c16d8c1d05ba0cd40e1863f06fe0d147788035105a260c66741c38f4e3cc44e18eb280d31a5c0e18227006e015c5fb891d060e3a4430482db05360cf442a863f05021ea40348f6f0fce34d2113c03700ae089c0fb802b060e274c16d82dd066a090c4e780359d6634d4147803513f9090e5fb8078844f00dc02b8ecd040b1ec401b41f780ae3b320e1c03700ae3ba44668057040a41540e1802b060e26ec50582db183a0cd41a2837f2172082c0598d348387081402b81bf908a384203cc05f060e1ebc7488947217900de03c8d97038601e401b81bf00560c1c0fb8ec2837f06fc03c86970621070e03c8bb31dd901e60e18079037e089c1218a85136d090e35c90610ddd089e03c81bf1b25070e03c84011b1501e603c8555048617bc03cc0790736070c1ff407980f214a411386b90dc206fc5088836848706fc1138b7e80f31ae403c82428803089c29a43ff8486089c29a8a851d610e6e5428ef4848724743178eb30c5e1ae40df8574844f1cac0dfc1bf1b2e089c2f7824283ef23dc31482db1e120cd40fb8c16848706fc76182058ce224ac1024227837e089c0e18eec844f06fc11381bf0a6a3aaa113c2431dd907de50f89c2837f2a140fb8037037e089c480823f15ee11221b8c2850e11089e542849f0cd2089c083850906e21ae42004371851e19a424f893f14221a8c2ab8527017202ec1cd837107fd06fe0df8107020a352c4958d48840b00ac183881913a610241028329040106fe542803703ee041c0828dd9125606fc2948daa837f42fc03b849f07f21fb40df8f5313461f4418389991c8510065598f12844f1fa4277840083ef2a140fb8b131b1507de5898a5703ee0c1c11382db066a1002113ceb10d2e29da0fbcb1314ae07dc11f9055089107de58981f7060e0a244e982db05ca2e0c102c697060e00ac03b90bf08120a0410041f7962600dc1838107123a18a416b82dd1c5e24ac82a8eaf15463ab20e1c23f0a6906fe70d81c31c7d01e64fb8400806f00dc76d8225006f00dc10281bf00f2365a0bfc91b05e101e654b861b03ee004c01083bf02fe41042078079100a0c1c77d8fad13a60b6c16e8335006a34fa03cc22703ee05fc506801300420efc1f68fa500f21754247843321be0c1c47b89d305b6307441e834521960e8c550440fa03e084e7d68eb482ff07dc009802116321e3c0bf8a0683ef19bc30d89f31b2e00841df8013208e13b20dfc205006e103c0df8d97150a40fc7618f0f07da0ab4559828f093e150c66e8efb1e1200ac18386ed042623dc52481f713f117be334828f093e29ec19a85ee837f06fc207c205006e365c34b83ed0cde103c30d84ed86ba0c1c4e982db067a102480a863f06521e943d482811e6e3dbc276440f8c3619bc53c840e89db3bec001885e88130c1c015829b065615a21b6c66b1bdd081610280370812239c54b89e3035a0db42768f0286db14a435c889d06d9278e009822708f6038c3dd883d13a5240635c8d9e840b2a1410248678d6e3b22102c409006e081443381051bfd13b624c84f109d9219e43388e7820a3562433c867113b1ae42948a1090cf1ae42948837835a0db240bc28f138a02e405d86a5073616fc1bd83ff906e06621b6cc3b0c023cd44734205881206fe1df803707da06fc31486150cda11ec5dd89450006001c3e383eb07ca0db43578207040a0c0415441bf902e180c30483ed07fe11ec071830713a620f45b681bf109f213c2214817877e186c45644098812070c39544098e5600dc1f6840e806f00dc5d98d8a852b3e4c6bf4225820a378201bc2951dda2a1414a8037044a00dc3148b1e844b18a452b90551d6600ac51b41c3860e10241128b1c806f2a1414a8ecd10ce0a5444e8eed20aa295c3008f6f1d663ba40e180371a6a205c717489d852a3bb414a8a5710ce15d67748fd10d2e15d2433c2951d9a3bb42078a571d66070c5308d34881f19c403b90bf128a219c4d18343081d0a565898295113a14d476d8697020e054244ec3bd12010a5629a8b13052a3b6c395c69708150a56017862f0e561a5c1838a03052a15a43de889d13c52c4e29a8243805e18bc34b8243048a12a481083071d222c722a1c9f71e65038e07189190a850b0e3f582c291cf3ae44738eb495f70f140ae4af78cd235ea572c66b1d912a4603a81f48aab199c2aa4a8d95222a343964acf893213b255dc10518ed284624f8a11127d08e630a8238951b12545464a918b023d744e04a8d96261f8a545c61116921a2a4d6c419162d24e624f8f688f0b0f1482143a78b020e9c49c8c45135a1e1253cc3c31fe927ce03b8b189323199c66a4959802e0c5a48dc3b105512406017862f00ae18545a88afb144a41ea2fbc6290bed21760828de2904b0f5c42e84fa8f7315cc2d545f7878a2eea2e1c66d00e20f1430c88250c1d03c60788c5e89d33adc0b48cba889328ac7d88a7b13a60cd416e81c9041617da0c7c6c5031e02fc276844909d115565d584f189de13c42aa45438f92256407144f3820638d2264c6b91dc50d763338efa853f105c3dc41ad8cce06b20b6c5c302d9012e0498bb30095076e2458b6c8097) (q (ReplayFast.packedGroup 6 0x38bc0c6807d8252079c08b81c3059a390c7bf82eb05b20df41a283ab07520d6c1af84a1155608ec32586a10cca01f20a6c28d1efe0bac17982d91e360cd479e407d8002096420b80030df60e6c7bf82eb05e60c0c16c8335068a0d6c1af84a105de082c28681ef122e1e1c03e87b50f7e149406d8f35049605347b482850dc62fda1cdce41147e1c6a12cc25919510b3635d8669195a1c6c136c6fb164d09667bf82eb05b20cd41be834506b61284114c20b1ed5070e08b8e24837f0a3454a411794fa045c08186690df606fc0dbc2eb036d06fe64c837b0e35045e35d8103193a1bec1bd81168253015c2028129037e1bec4ae88e31c2e368c7078ca10dbe1f82094c057025238bc0c6c0570313040c6f341298df610140948b270cd2059630e84ec825329fc37d840502060dec0818c9d022f19a438d40ab802a02ac0338129022e188c1db891f0066142c17382e302ca1ce4850833f02ee15fc2178b0503b9059600a862300660b8c17383b70a16247c38681d904ea0444166839a8253019c00a8a050686268455e904d04da09641c281d8822f02ac1e2882d02ca00540558fe700ce101402b83c503ce129c2ca895d03861c340c681290b020ac40bd827f0882082c2358117035a1a5c3838f9c8253019c1eb8763025206240b840ab934a015c060822901550dce1e983cf09fe381420b8aed19750c8e0818e0e81570054202870b0a7614bc0bd80d704fe0dcc19182e70292197c37b80ab10a225fa3d3c37f0e7105960b28057018105961e28165105a1e9a3d5c3050dfd1e9e0b289a504530054202817b01ae09fc114822d05ce076432f83c5115e2fdc385853b0a5e0c0c4f8837301551e7e0818d608ef31bec318473d8e7a35323b8c06916ee2cd239ec1031ab5063600a861700660b8c45b4165802a059430b803305ce0b8c0c688b68cbf313c32f418da1420e8c00a81650c2e00cc17189a5080a1cf4386870b060614ec2978149025e001c00a827f06e629340c684408e031ad47714523951e1c04291473d80ca005439e4763a1760f5a39ec3c51e9103c6032801504ea03c40ec4491820638ba0b2c61d134a08fc00a840503ce00cc173817b04fe082c7c082cf059a06b40b284fb09f20ac42e0868d0a5e0dca0b2c83d0e7a1a34800846b09222d9437d83d70ae6059416d82f303de1ed47908f6f10360e54509473d8e1641bc5b2882101551b1e0238d8887371b1c1cd853b0bf51cee35a8ce48e73076413a82648e671ad477a472b86060b6a386c3030dff0cfc16d46f990020c7a377c0110df91bb667685f91a111b86643859518ed1af600c819881bb0a3439e849f01b9193e1468ab4848319b423d8240862f006418b44559b2e165471c43538c4e109c4ab83530c9d0f36236908108aa0f32359c66d14122bea352c1071b591a8e4e48e388a4f105429346978c0202fc5098f370e361dc465f425984ce078416082588d2b267c35989630bda43545944527882e32fa03cc0790ec503062938a35104603043bf463f80f21eaa04ec46d1e5a02722f7c80d197517164068ea08aeb199c6194557878210022a8c8571c39150e75a89731b1914d613a81e08a4f208c3bf8ba713ad14260cf8025025d13be6918c1719d113b67978a131e623c8434a44e984f61eca26dcefb0d6e3c02266c6b71e21131e039804f06860a1412e8261072112d60718aa107561cd2251c20d0b89112e4168e3088931adc779443390ce3b0a216c2851171103e06482048813188c39e84971e6a3dbc39d8b4107e9045e75481171ae5101e242842d0f8d1006014902687ff041c6b343f18cce1af211cc05704710f8617c8550875f015c512439b80ae27821cac4a31e05017e02f82d686f7131c6ff42ef8c420bba188c5f309b50a6e2f6844a852f015c14b42818cda22a2121c7330969088e5728f00840b22ac52141fb803a1bfa0ccc3c30e71060e33688ba82ff17b41d7416b80ae0fc2072c0e5006905a60258e48801b0704006404b809600d20b3c5ff0dd903b602b8d4e818f23c459c40bb8c3e031a05cc1b9072a11ec1f28a2d12ee038c1d5908680f33f1416140698cd62c1a01bc43b058500d6462800d806e01a4006803500f223340598d831b26071404f8c850ea633ba059c0571b1501e601a80690d2e35ea034c00d006a00dc0348bf700ae360c55983070f5e3a4416d8c1d0a4a0a0431f87a51e6e364c6c58f791b3501a60348035006e08fc5fb8af7060e26ec5058e9105b630741408335202a082c0598cee80d300dc01a8bf7060e1ebc74890bd05b630742978281202a35ec19e8223029100360348037017208fc30d83c50056247418389d300f2273c30482db183a42840b3816b001a13ec43583e1107a0bc434783b103f502e6034823f048600da034c035040a35ea02fc4f90df223ea01ac035006e01a40a5805f047e24740bf8a090a4a06b4147849f138a1fa420383350fe20b643bc8f3110620b7405c80bb03061a9426682bd0b7e0dec0cc8263102e1e7c0b480ec80bf00dc034817f0a4a017a0bfc30705b60f5c0b587ae80bf00d424f803700d2233434b81ad1566017c7538ebb0e1a3b1a02fc035080e1fb47c38069006e0c1c16d833f13a60b7460e86971566233402f84e9118e05fc31f428186fe0a6c1a24069806e00d45fb83070f5e0b6c60e8525080e) (ReplayFast.packedGroup 6 0x7de0808037207637d47768edb1e1a34fc283846d17160f4c55f810309321f8c3f2820509be0ae41858d971e6e3cc419a8fdb1171064e0c98617010230ac19f84e88327185c171822f03c5063677587e11dad04060c6810113d106360808171806e3b0a080c019080a06340b88101077e006401b84db0c4604141b6810712e638c42008d50820306340b8810110b906360b88101031a00dc1df80191f4a0224189418d82e20404189801915de00dc0648205020a063431183bf032610044518b551aa9064e0838b551b51063600c8623077e228c08386e082e300642028101006e40ec0b88037040a0324776418b806e05f608184de820300642028037020205f428b8a0682fb04046ec8105006e040421980190c4640fc1df82130b2a35da080c17d03161b6c0c5803702fa136c00c83bf031a0db42ca8100831b04140c5c17d006e40ec26d81718032188c276414d8206341a099c10705c1040600c862312e6240a055c6b71a89027658d8b4c80f333ac0828ce6806f02ac01b808100f224d41a1893d0a6e41343328671120a0bac0c990a105e607641339099050a0a4425381f11e42284c1ca84450936176a03cc037010202ac099810100ae04cc03c90571d6600dc04e82eb05b20cfc19a8b3f04f608a4856409d806e02ac02b81f71de6129c02b87330c0202fc7b78ee900ae027469a41338c46006401b808101560edc573850f029a04ca03cc0790c46006401b808101560edc573850f02e20536506814d0bf505c603c8133803200dc04080ab0c460edc5738033153a188c00c803305c60edc287814d0bf612144c9813304f5053600c862300660b8c1db850b0a1e13d429d86eb03ba0cfc242827b132504ce8508303026501e601b8081015601e4080c58100ea13ec4798ae702e2160427d83d700ea015c04d812b1efe1d8c50a88210972118a03cc18d006e02ac02b81e7029a062c76484051efe2b6431082eb00060bcc0d68ea700f2149c31886d90d4219dc856820b180607bc3c381010f6a3f142928f35017e3dbc16184ef079a3ada0a6c223035a053203cc2eb006e0b6419f8405167e01e42a44223831602ac0c682231dc208ec1ca81be847720345978d4484570b8c59e418d806e015c35d822b031a1aec0d6823b0316257412c85c4847706b40c686bb0156062c136823b072a2cbc0ca426d8e021aec01b808101561dc46c182d1185509663cd84151d8d08ee01b814b0156180459a80bf1ede096400885f90f36105411d42598c023dbc05f871b0f3610544ca809d18e908ee376809d1b1d063635d803700ae0634115c58100ea13ec3b188f3142a2084231809b0971063635d8037015606b4115823b002209644ae818d0c02171479a80bf0e360dcc2368cba84b306b40df86bb0d6a0e54771809f19c908ee01b8617010200cc171870d09d108ae30b808100ae42cc3d5862509d2076413d801100f21abc32d894d0e2e10f42f684d713621a320e1c723158225520c6c18d1a35065635a8d46831b33d43f08c708317129c01b408185ce312a03cc1d10456312c0ec4037806e015c717818d006f00dc04080370032188c1db8405025201e470d80791c6200dc0bec019081101e601b862300320edc20280790253006431183c50cda0f943b9860f030219145504079806e01e4040c0190c4600cc20283c504de19bc0ca8a390102267c0c0864712c501e601b8019020637642048dee806f015c03c8e2f00f200dc05583c502fa004456c81291c4a1a6c0e1818b082a38fa0bec61d006e08ec02b817d03ce1de418c423b80ae096403c817d0f4202ac01b818b0476070e7188d0b0e1638ec2368340831738c435d870b0a4a0fdc3f68f5313b62cdc678417d80f200dc0e1817d1c62091c0c58e4282fb070c01b8259015601e483a826d02fa1ed479a8f6f053e125c7b4429f98de125c3ef426d9952342c24b829e838700dc30b8259015601e435d81c31c6201dc338905b164e36b46568507082e1c6c3c181611e321a7c3da8525093e07c44ec8d6705e639ec86841c38d76070a12cce2500f301e40c6424b80ae379a0d9c2c50bf901e603c81b315b2040c6fe423b85d616320d9c03700f2040c6f081b30476091c0c58dfc847708ec0be87b51e6a3dbc1258c9312722cfc2db8d50849711b4609423b993218e46f641b38156340a0c5c26f215905f67bf82f303de07c41058285083901e601b8079078a004434d80ab006e01e40088a7d078a250c35d812902fa040c11d417d8206340c6ac846d09321d146fd41298c2e41b44cb82e705c601f60ec833d0e5501e6055803700fa29f40948057087e1aec0818d03047601dc12386710316327420b8783105637ec03c82110c7e10a41ba895b1f76190c3a582b3036605f418a87d2847700dc6f5870b091214942e083cb0b1211ac0bf8b288253111c35d81030e161494681846d079637ea08bc68908ea1f3a03ec0ab0d7600dc30b8a7d00fa040c6f788190a9a091c33889a1067a0ac413781df0d120b8c4a8407d8d76111c3858525020604a404f8c6c806f00dc70d88e3006f045c01b80571c5d00de03e81171c4a2b6405581c31c62004406f823b0cd2359c01b8e3e84772b6405b826104da13120e1c4470e161494687812988da245208bc07d15b2040c33486fb06f606fa03ec07d1c36238c03ec05700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc01b8105143a22d42cc815082db05341df82971a0628742cc803702da054608381511b510a5e082814d852e2ebc6fa8037059605342cc810305710b2e0818a52852f0efc0b6890b052e2b5a15cc1511c650a5e4e48a5282db00940cf8941102205b42c140d581aa04241a9823f056a0c2c15c802506b20ba4879834510a222144f64161856a0ae414b8af881eb1f541b488e10595035609583531186187c11f82b506160ae4012835905d243cc1a290db10a20e0444281fd0292151c00980f502c2035207ac01301ea014c1d94359975e1aaa1a9c23f006e0d6c01b8297856a0ae4012819f06b22c22121c3290cc104ae14b86fb0256090c04d8a7e868301c4261857713cd090e7668037048629f405e4243848603ce1a683c5115e019459f8025033e2394292853b0a5e05240ee85bd01e60bcc3a6859d0f31090e1a9834083371ee41ee412b8e6208fc620886b0b82116430f839d0a2627340f3837306fa162436585eb048620847a185a3167e1b5c0a4819b10a20d140ec82db0d1a04ac15f80d886fb187c289834d0a5e170439b4373988221ac2e0861f0a260f1422e86310de63fec30786750c0a2db44bd874c852f1bec14b839b037d0a5e1b986fb06da00dc084823f08b62bf4179829706fa0dd40ca820d11b10dce37d83c506e60d041d588af06a50eae1a0839b051a2a64664439b8e023b821a0c037047e0d021b9c6fb06e600dc05e823f15fa0bcc1be810306f506560ca8d4486fb28ac7e28f1a86e7232c1b943758e76338a1b9cbaf00da00942d5819f02da15e447284f50a5e077418888dd16d90db601b88c486b70c2c57e4353810634ba1a0c23d1ca90c5601b801a85df195c2a08c6514d2291c0cf903085d70054168862104ea3ffc39c42e1837a2c5421186f884cb09d413282a483db125c146866b03da1efc3fc86371006113a168c22d1ef90b3619781de816f10d411880b70f9a007c4f78b7c8567282c66441ed9e423cdc1fa87f703d90a7e0828d8484db20b46b3426780ca3dd20c6c18d19ad09665a9870e8477005429a422f819234c20c6cf051e0e37c435a818c8367187417181b3133d03064d0826f216a18741178290806f0304137866f02e200dc09986a2845f0b8c0ef822f0b1906de459893a82e30d0c590416188de12c207fca9d02920fa41f540f1980e115c80440dd93d23b0a060c0dd13d203740b84041802a187402080c10efe05ec13f866d1ec603fa06ec0f102c2037400a8b5a81ff138407f41658d6e37f20b0c0f1018203760db80dd02c203c40b28669044637f45ac8d5884531adc6ce42238022037a109c62308f6038c1f59089132503760b080f101ba059433482131bfa378464e86b70a022e540838dfb06a636b2109c0f101720372108c3c317b503760b080dd0032084206ec16101ba08460b28dfd1bc232746f385010d6e105c63340dd81e2188c0b08199020a340c64e8de701ba35620c5c3e720260faa0b2c10502c306dc078803702c2059400880230f1e1a8a0b2c03701e205840b28df51e1a3374283828d0b163c2408183531c71058601b8df50ba603c437780370d4600dc0b28df5031600047768f0d19ba105c7b387e31e6e288c292891704223c240b0820520821f820c5c14b006e059407883c31dda3c3466e8f670fc63cdc49c845482cb059401b8df50ba6004437e80f082cb03c401b818b02ca02e46ee4165806e059448986690c4600640be8973020641c46af4165806e19a403a816501721cfc1468ab506a63b5a0c5c0f1006e084c6ee8241031601d40c94213806e3b6c2e980f103ef01d412041938cda187400c847b080e175c1f58a5f11ea31aa0c5c61d00321dcc23d892f08860fac2f6901282cb090466340f182ca03c44f4416582e203c60db80f08203232467540f182ca040400a8f63006e03c426d822306da2cd46a840f18202059407881051bfa041400a8f630d6e19ac515843b1ab1040608082231bdd0406078866b031603c4080822482cb03c401b8193002a059426d81f71222088c6f18ded06da180405f86e70fa2104c20b8deb1926185c118897320e635420fbc10101e2064c5cc8165820a37f433580150d6e05920c9c0f1020200dc0fb84db042624441118de306da1b9c0838415082e18747188deb192600444b981931aa1088e08280f0842704040788b9903ef19ac112818b820a37f435b83511a05058631285e881e300dc6fa810102c207dc01b8efb042600dc81d80f1006e40ec30b801509da00dc20740f1878200dc0788023100a062c2798507006e005455f846b0c3a09fc45184bb1b2d03c601b840f01e23c143278cd881e300dc28380f1172a040c42b8e3281e300541e0803703ce18740bd80d711463e0417382e318fe0e8c20080f0842700dc6ee81030aa107de10980371df600dc0b0903b03ee00dc0808eda83ef37d401b8507081e00dc55f846d1a7d058601b903b020207dc00a81611d9e3b9426d8ef91bd2141c3f086e719a2104c20a8ef70c2e08c4839854282c300dc6fa8161042700dc7864161806e40ec109822320b2141c00a80371dda33743f084171e3208140b084990c4a14940818455001217a2111c507006e3bb44748f08842700dc76d41f7806e40ec08081f71d9e3b9426d8ef91bd2141c3f086e70206334420a861d1c62004477b81930a85) (ReplayFast.packedGroup 6 0x2ec11f8105191e08344b88f9c818f04ac0798017020a2cb401b81e715de04f2055c0db06da01a406382b702a602ac0828cf6818f054c05580bb80ae0562055c0bb0b4e02ac13180c70b322a947c840c784c6169c35c81610c3e0b84238816b08d624040638f02815702ec2d3805701561dd425f80788177004c08483c1080202ea0b0c1f3099902ee01b840a8157015c05581ed0c5602ea0a9c0d315be03ce064816c81b701a41b680db01e6015c76d812b88461752079c05701e634a414682b704c61cfc1be808703e6082c76b842b129d03ce02b83ed0b4e054c079812b0c8236520a9c0570026169c1e08037021210043a4815303e62bfa0a9c05704c634fa06dc06906da015c0a9828d01b605846638adb1afd05860b080571e1210842ea416180ae2da46cb40f3841e153c079415380d20db402b8153198e2b7c0acc0c906f9054e034802906da06c406dc0db041a015c2a78d3e8257015c69485a71a7103ce675828b01aa3e7206dc05719b9035611781ec811b03bc52d408784c627fa034c03900d2106a041c4491dd901a601c808d06da0f1401b8069010e362c14588c905ba3f546678a0b105a020a043c3c5115e2e4c6674083831202f2034c0690256362a034c0690136062471740699a6a0714774403981aa00e4079403f99fe3f7201ec2291b2d00e604680d500d2020c01f8039007a021c06d8b4d07fd036e01e8087169a365a043c13300d6282c043890a807b0f0c0a5803d0f522d346cb890104da0ad45288c84807b01ac043803d1416034e0828c9c807b282c66e4039811a01a406a8083007e00e401e87a90f6a05641e188af0147065464e403d80d608fc0f38f350ede02fc0a9820d082e3da401e83cf092a036c235878b01460004069828512c220fc7ea4153878622bc64e8105121500e601f83c3115e00e43d487b502a605661068ac682a71aac0a88cdc807300fc1e188af00d600e464e80878cda1e0a01fc03f168a054c359815911920b7417480870cbe09840b08103141632720b0c06b195a003c40f4159941631dc0818c7882a701ec1e188af01362d1405683c315e2040c64e403f807e2d343da82df006e0f0c11f88af01362bf417981ef041a058201fc3c3053600fc5fb8037047e2bf417981e7054e0b7c14588c907e60b741908fd505e20d8c0cd815302b2252a0cdca0b195904660818e3a807f00dc11f8afd05e602fc3b784e3115e00dc0b0820d082e270401f8653079e164c360811882c305841ba4083811a0354034819b01060d6404182b3169a33ba159c29b1a06040c687429b817e3cd403a858107ae13ec29284ff145107b60b68d3e83d31f0c3d4882883370f0c0cd8b450136020c0568d0302062bc20cdc08306b100e601c8195820a3372089c01b033101a603487a300d2035404681131df62d140ca41558c4a1c540aa88090a4a14e429682f303ba1ab432c87510fb906561e28cd51bde040c2254113810634da086c46d173901a606a806901e7284c7908f1b03aa3e1c0f44069811a035403480f309e237d2079c08d01aa041403480f3021a08fc01b81e7020600e415c835b1b2e33741458499171a20b2086cb69020a365a079c10500d203cc01c81ed19b900e6106841712520f440868113007103ce0348d3f04c611b48704069832a2d140e28069078a03cc6818d59115e3272079c1c500d20f1414d80f3020632141368cee81e700dc079819a8537083420b8ab912521fb41e88ffd1445066e01b8103033602f2079c10301e602f20cac19505660a6c1b38df5159e35621b3c105145610ec6cb429b832a0acc14d8bab1be90a6e0ca82b303aa040c0828a131e423e1c01b809d05723d2c14d42b382ca081401b82b3020a365c5b482c91e1105960b28df4856700dc11f81610409065640681c500d20f1401b86fb06f611140ca88af06ea083420b8b2b18ae125408187ad06ce02f214dc6011e6a0dc445c40d5806e05ba046c0d5011a0a6c6c18373006e231414588c905ba3f54159835a86fb132476d43738cda22fc53f43259f0e027214dc08d006e0354462829b064a0dcc3f7812b91920b740954373806e231421d88c9106a0b74336847b0c36021c130868b0d4e234a192c66d1192296411f80370e6222fc86a8afd05e619e413087c88537089c1a9414d9f22365204ec20f0eae16d2046c0d5011a3b546c18ecd00d20532046c0d5013a0c9401b88c5136602346f38017077e00dc46281050d22019c4168ccb053608342d986e504c20cd430d848f07d6062c4a98440811b379c464810505ba023469843259b162cd401b88c511920b7409589591de61d54399412b810e098c69a409d81aa04ac04e8b3506a502761ad801706a60c940828efb0c360272192cdf502ca0c946f7435b806e23141a988c905ba021c131835989ca34fa1a9c8e71b2d0c9630f809c825706fc095895905be01a43aa839485bf1d54222412b806e23140958069119234dc16e8ad4825700dc4628cef1ab2364c4638ad505be367206ac12b01aa0532165c025183a0b6c09b8a67034e0d1214bc62511fd089619281d8829b089476d40d5825603541b688cb0299054635c8ce4829b05340848151052e3ee40828ae2852f05b415b810900e204146368d01041a14a44678495051a11320b6c105143905460848d3f12be33720a6c14d02da)) (q (ReplayFast.packedGroup 6 0x98c0b8c075118904ce02a803100ea0524334813302e1047e334811f0366199445f81888367047c0d641718cce39aa0a4c92d0069047e332817080eb1994139811f00ea09bc19d4075835a047c33281b30cd201d412086650292372c08288bf1d4505260a4905500ae06260c48dd88293047c03a80550cca2a340a4904083070c1c19c82e705a90526120802b020a0c1c5428dd71efe2e6c294850521ca374a08fc26d006e02aa03ac03700e601d408f800b0c3a19940c1814903f2183a0a4c1830432000c1ab800704e618743328149025e068413d876703ca0d944c241498306019c03a8007000609cc30e8055006219940a483e90ac604dc0d08a0e8307001c00182730c3a07840c1819b04f50a2e195832f03c509ce01b826d05f202aa08fca55023d09b6332826f02e1098e02a8665098d094e1d0801f05f6050c09a8aaf025d093e02b8249820a3a52051c3c50ff5015602a8249014600dc1a742498146068c043826f0c3a032c4c841d38366021a0dec0d51d2906ce420826f0c3a42d42f3824f0366194410d81df05da1a520d9c61d04de259459440a3837a068c3328819048e028c20e826f0c3a077c85681b2829f01dc3ac814f03a60e22117d0b5133a1a220e9c2470b6239ec03041c588f6142c5b641bd806e01520d8c0130f8a11e43e641338cca24d202ac055026627240838054826701540de842500aa052c0d881c50266015c0d180c51991071627181b103a6071464e41d3837a028c02b80550296068c33280870362218403b88c50206379c124897d1bf5028e0d180870a2201560d181bd0cca021c02a82291c1901560d881bd0346074c02a80c50e52028a0e9c1a30cca021c0d881bd10c201dc462822f00ae074c7178e251ace32b44be8e3f0493007c02b8077103223cc5fb833d04921a0c8674249828605140ec898f04d62a2c537422f837a068c3328087045220720d8c667037a37bc33281a3010e06c4114c073009e0d0c0b890510de209ac5c341f382de3962024c06f0b4212ac3c0892b08d2161c52285c7009210420dec1a30cca199c0de8935036237ba0dec1bd045207140f981a30206026471c41f3834601bc47981f3037d07163328cdd117e0712114c1a3037e06f40378c9d1bea23cc0f9c34103db0bec46b41c5820632b20dec105034606f40df8c9d003a041c17d81430b7a36b20dfc1bf069209c414883b8837f42d417b85e6837b199c0dcc1a31bde199449a81b1820640e20d7c107193d068e0d681af00ae19a433288e30dbe01d42c0872d0f1a17d44eb809b034612e20d7ca01208104ce09981af020638941408e38835f37841408df48337436485c4183908e0496186827a81e7015c31780db009503761c9876081b718740b140b9846e3a22055c6691ce5024e0828db8810f024c01a405580ae02e404380dd006e0d4c02a8df5020604fc3a4405581720db402a81051bf637bc10780f30e05021e1e38087015502e605c808700ae041408180291d8624ac71c40b980aa0db46fd820f00ae37d404380b9035e19b406d8d59143a0492043c667030637bc3348dd9017201dc04341838306199c332805500ae0f0486180b903721b4c07141838cce015c861818307fa015c23d8a6f0313041482041838cce015c86180b90ee6000c043405580aa0f0431381830cca2eea0c1c05503060f04313802900ae410c0828ec2810f06f4043418380aa189c1e08bbb208619940148dd880ab10840c180571bea185431383af078202e4213852100aa151425b81dd020e076c6d6859f1751060e02b8183020a3c320c1c183017210841b6820d00ae065c4938fb1040a04141ae8a2a8307169c02b8194821f3e3c1fc8413092a043a0b6c6b90d6e3a620b5c1051b8d058600c86b90d6e101474c40398bfe00e480f415b9c0e05660818dc082a7041c705413d820a3c12095cdbd1d05046e0828e8e821b011c55380908203119c5cf846481d72d7423340db8c560f0407540d5820a3722062c077119e20ec39887fd1179029e26081830906275c41185a3014e09cc07780c4818f041464540bb837a02e4043c83b063e06e203cc8150a1a094a014c36d015601a4014808701e62cd405d80f300f22b7c50c8aba80f303cc15b805700f102ee0798b35078200dc05d80c70046201420540c781e6041456b8c76817703cc677810506a23542043c1bf00520db40348087018e286405d40c7810e00a41b6806900ae0f0401b80bb004620143a480c716d23c24366849502b63bea063c0571b2d02ee02b828d0176232416e8fd519b902ee5798c7e810f00a41b680690176015c14683ed01aa098c043840d041e0dac6ca40bb805202ac1b6806900ae0fb405d802301aa098c063805704c607a42dd840d1b1902ee02b828d017608347ea808705ba040205dcc8518e60924668402980d200a407981be805301a4014836d126206fc02b8df519ba040c1068e390192067c1028b3f121e0bcc32988431ed500a6034836d015600a405d81be805302ac0df806906da00a406d8263018e046a06dc0571a7d00a6034802906da015c1f680d504c607a406385bb1df5031e02b862703e63c2205dc4eb0d7202ec0f4810d017e0f4c06383d108d612ac838841314d9031e0648f028177015c06481ec81570db403480db0156031c05d80230782201445940bb818e) (q (ReplayFast.packedGroup 6 0xa41e083c31aea125c6b9409380aa183449a8029011a35ec046805d07820f0c15682931101023602e800b011901763068935078a032c06d858f01b6183449a83c50196003c02e82a303b20ce40c3871304cd01763068935078a032c004800b001e0b0407b82bf00b2017405290010ada16bc153846b08260a143068935078a032c1e083c30e9a12540ff88a114ce20cc179833501ba039404980b5046d039602a83c1159200a45c140dd80aa3a5456480291d55036e1c286fe8197181c30581630095027618d876902820e6410a403d806a00f45588d9c807b028c02a80cb006a036c00c809d0d760374109803d18fa36346c78419150a17c46c8403d813a037406586bb007a366c1288c8481bb00d409280da819700d406d89a50c3a068c06580e503e5036e01a861d027e00440cb821d01b6068c065817b04ee039445380dd166504fe09f8294829b0154300413f80aa1aec04e803d0c0202fc0a6813f18fd05363bd84171909027601a809d0c5e084435d814d013a06e428a80350c3a1f2c0e18a73039e08a40f581e502e22a4c16a80ab006908a630e85850f7a07840f1884709ed06e601a85a5061206e20e7c035029a027435d862f0c3a1f2c28a81c314e608a42c28b25039e1a3439a835f05b108a601a89b50dea1cd43468277039e0aa418087bc83d74354163868c838700bc31781c314ba17242f18b4e829b027401a83b50416095c209802f1246015c0a680550d7600d404883e11b3d074e1bc890e837300bc31780350c3a087c0dc85a51f1207ac1c281d2813b2a146a7809d053d07e602a904e83872f3c4c641b380aa284a09fc7e11aa5049600c835681db10843b940bd80aa1df2051c755013b01540d980bd088a027409281971ade015c01480a3101a35ca051c0a3036602f42228057101a35f40768103027e3572051c055036602f422289df19de028c09241b380aa027409281971ade00a40d98a0b078a1fec6ba41b380aa027409281971ade00a405e8d7b1b26053e30883c50cda183c40c854d029e26a435684752195065e33d803482bf076483f8998817b0274309824104da049433780bd1032091c43080a7029e10dc35684750cc21a2c38e824d026502f612087850dd2049456c842501790496092815f1add049604e8057006a0be41368629043e001430b874f03861d0c2d884dd087a4244092811082bf01540af8445006e231456b8c8482bf015c1208037118a362c642820d168a360c094cc41090e149405982dd0eb6072417987a5209a3cdc53286ca816724f455b409d816604a46b7815f0eaa02740cb82630889065e02a8037118a2b5c0ea83251901027602a81b30eaa04a46b78037118a02cc4e68d9d088a07547c38197013a35520d9c15f025235bc01b88c50166083c60f8d55139a0d843cf415f80aa08a4094c03513ba04a43168309101104a601a80b30032188c01982dd076e13fc1368d9d00ae057c183812882bf01543638d868253015401a80b30032188c01983b705b60be43b08a9d09fe0b7402b826d1b3a11140ea81290366104c2cb877308d6363c0af83548253015401a80b30032188c01983b7153a13fc16e805704da367422281d514263cdc0d9812902be0fd20d9c0550fb6216c641876b0a4a2602059c1f91ade00d417c826d1b3a02cc13782d705b630743b08d8313aa06cc22280550e361b9c2838c76836706cc2b083830ecd09be0fc83071add09b601a82410a7a3dfa0fcc0571b1607e401b88c504de3604107826d0e7a09be0fc8693006e23144268b0e83f30154014805703f235ca136c037118a41345b3893c84c7015c620886b090e1704131852d027e162487586ca84c7256430f8c4108b2144c7fd845d149641341a18c1a8483015410182299ade00a46bd4203956200d20fcc055006e23140148d71109a35e20fac03305f2032c0f9c21d202a15bc23941db89a604020e9c2a90d5e196a0dcc21f108209bc33785590e8e0e4c0ef41b385f218ec18489d11696100c16d85cb040615820d6c0550a7d068e10e906a83130c0449241718c3a078c0f2827d0ecd01563338055037105660818e0c82731a946fa40c18a22383202ac055034501d621884b480ab01dc060805503ea1ff42eb405580ea05640b8810300a904ce03b83b90f6e1a7202ac13300ee01543328dc91bc204e43c18de682b31d94060c133014e01dc02a80310182015c05d801b006e06f2060c133014e01d402a8031018205640b88103062a04cc6e4413980aa199409c4171826601dc02a86651c1a05c409cc037131207ca060c001026601dc03a8055006219940df83a105f62cfc06081f30312383410689890ede05c423d87d5107603d406280eb11ea17ac4a081db0a96104c09c90d28313040c0838de70266372402a80c103e601dc33289891bea1e0c3fe8de082e301543328e250f0638ba0acc47b00ee199408080c50bda03aa099c66503a5047e083815881cf04bc09b900b06560b32055c2ff024902662b2851a80eb01540188075029202640558665045102ae02a803100ea0524055809915ee05c4106811f04c22bd43d28f2105e902660b8813300aa00c403a8149023e098404c80ab01ce0bcc2848a670312158c5109054831301540b8811f04c22bd43d28f3701ce0bcc21683908133026409940e781ce0152099c1ad0266) (ReplayFast.packedGroup 6 0xf144658d190182165400c8dc905de39345dc809d1f0e09540478e7280ab06f402a8e7f0a22383404d83a51ade04fc65b4055818201540f280d51a3216042a6829b030d015602a8e7f0a2207dc70640558182372408280551d29035606a81e4827f04fc6e440d581aa39fc50581fa81ab035474a83a7018107ee04f8cb683cb0794743405580ae3a1c2c086ef00aa32da0fac671045d07ce00881f48073138c01c41eb8032084a0c7c18f14dd06d630181b4818b015c06241e9899a3c2200bc01708ed075601b8e8c832f010c0cb41b58c1206d207bc6b701ed02261df81d51d0e015c4de8ad9011107560f48d6f175e030204fc0d51d2a37240ea809f1d19075609f8d6f0206075209fc1eb1d1a093c74381e9093239fc082813f1d2907ae1248103091a38320f4cdc9049202b605680691d3604943aa8b0283cb015c0de41d5813638320e9c3330e4a2354588407d845601f2066c671019a0cc43f941cf88861afa0e2c6710179070e3388eed0eda33720dcc3930fad06ae35b8e9483532f7c11241a7907a0ac427d41a58a462052079cf0b1db2336c0688df28157009c01a402f80ae012c13e80f30c5e00bc05587bd0436074a0a2c1451add068e4d3886483431a3c34484d913f5064601b82f0825300dc35b84051d3502ce4068e8c812b3a340148ea880d301a422c85130cae2e2418b8149077a1cc422e406980d2015c7438731118e3a32034c03700ae01a46f38e590e6200a475989cd0166333c16e820d02520bcc04a4129a09a117a04ac0370eb63962034c0690e62231c4e68cd480d30db40d0820d0a2613e429281910fea0fdc2098b6b08d61cc40c887ff0a2613ec2b9805700d204a404a8eba8343083430f851300523104292831d02523b1a0c8c9cd00520db431a8cc5090e231c66a418f834a42d20c6cf870139061e73981631c9905e628086b7015d05de20a80b480ab105c412402980aa00a20b1c05503d1055e02a89ca821b0154086406980aa01a20a5c0550319051602a8ace82830154384413f80aa2caa095c0551f59049602a879681ef01540c740ef80aa06a2074c0550695039602a86e681bb01544ef40d180aa1f82067c05515ad011e02a8046819701547d140c380aa420205cc0550d89024602a8090816b01542f840b180aa3e12057c055157d028602a8a2a813b01540ea409780aa3cba04ac05508a1023602a84528017002c3fd407b8dd228141e2851880eb089c398866d08f6296403888db02f20da40ee80750389016e6e181031c11016602a864c80a7002c416405180aa1c6a021c8af0017003c03d80310c0e0efc00483c50196010c0e08037001608b41458ac505a22b0c02c8095012e147c6e2832d10ea21cc449887d1132166c2ad810b0139002e303860d0086064401b83c501960efc005800f0062030c02982eb047609d439c812b017208c40f2834710720d8c390851f1b8a0284441888910fe2264028836f055e055c43940538186181c3068043032200dc1e280cb07820f0c0468d6f00a606840d5838b01ee04fa029c0af00b6010c01b83c50196030c0468d6f0c0e18340c88009077e0f041e1800f06062ffc4f890cf12ea0784029854b012e178428d80dd01ca222c44883c9112902be061808d18160c0c5ff405b808600dc1e280cb018602346b783c10786016c5ff8385055a0f041e180ae80b7030c004800f016205142af805a8163302c0218037078a032c6b783c100160f0c2a585c1016202d409280af81ca220443780af10f102d60bb902c8163225c43d80b110e1023607781a7011a2ffc05a8563219d02e60218607001e09d439c80b903c9030e0a080d1019e0f0c1e0814101a23d0c24a80ef015a181c3068043032200dc1e280cb077e003c03d82850186058c046838d06fe2ffc29881ff097a133c2699073121a12ec118814b106609842b980e9030e068c20a8e77050e399a0d1ce81050e39a20c3ce8b050e39ba074c88d10da223c4438877057a16fc07441638c0e18340218191078a032c13240d18c0e1834021819101a10506303860d0086064401b83c501960f041e18d6f055a0a9c09fc0e511020a3c739412b8086181c007827514d61ce2092c6070c1a010c0c883c5019620e43d340f78782002c1e1800f096617b426a84cf1211030e1e0800b07860e2c06180cd0ba2085c2c884b2819f0f041e182ad01de3d0c004800b019e174425884cf10a62432068c3c501960024005800f01de3e0c068838b054a1d341ea40e5893e126c74040dd854e0f041e182ad1ade0efc73b87070936220206dc16f1c8d02d61e280090782002c0688bff0b92152a049c05515a5022e02a8f9c80bb0154518404380ba010c12982fb01b60b5a021c00b0c1a024c16d82d90606022c021825c81170f0c305805d0116041c05a83c30c160174072808a812702d41e1860b00ba022c06e809301cb015401483c50e4d0376005800f067a0cdc0ec80f704d2317a06dc32b065207ea05ac3c30c16017405a808a81730d8c13340b5878a032c08f40938786182c02e830e811b00240058385070e033a02ec09300ba0f1406583c3017101761e280cb01260f040958555078a032c306893500ba02340498d6f09320f141e083c3055a18f444040a585fa0762049c05500520234306893507820f0c04980a50936127c75440a580aa)))) (q (q (ReplayFast.packedGroup 6 0x13401181bf07520e84016804903ce029c1e18037095a152c580801b028601fc86840799032013401181bf07520e8403e81e7014e0f0c1a180cd00fe04ba026c023037e0ea403e805f0092079c0538077018a1f5441d847b0c36022461182b1040a02b4071826102b201341f18431098615ec08181051c69013603b87d50ce226fc47a834302e6013a024c023005a01dc026883b0e82012407a404d8046013446181be809b008c470802d009a020c02680a11f6201dc33881bf1256206417e807905ae1f3c16e832d039623ac1308603133d013603b867107861d642be8741068217cc296808f102a14642b380c10e0a09ac13881b90149012603b88cf094a186c23d86710786410c54d88ef105e0f8c34c868b0abe15ac13588df03721c12016c07d03ce029c3388057009241c2011c02d0046013405d40798bda11d4075404d90320f0c8218619009a01f40f3886100ee19c447980790c622cfc099824d0d16263c73d85b10a5e14342b840799032186403b8671118601e40998475049a1a2a016c07d03ce008c05380770ce2021c02f8945005a02ec0a780c3092201f406a884d0df60e6a06ac1031c7d030e03e80a1020625b471f408380ee19c403e8083040a1cfc470897d03d102ee043805f0206041471c404d809a11d4268404d80ee19c403e81e702021f3c34086af216a179c19e82aa805b00b401180770ce2063419e80bb216a013434081db14dd0136016818d067a02ec85a826100fa079c430813300fe021c011804d00ee017c01b836901aa11d409c85e3034a10f408c82d70e46090a05dc07d03ce2184338824d055602b4162819c80ff19c417d813303b20eb415f819d01a9013603e81e7014e01dc3388037048e153406286fb0632006c3188acb01860e242d8852f09f21e742b382fb0cc20eb4099402d80fa008c04381e710c2017c0538077006e186c00d8acb005a1bec081804d05ae1e7416e85250a5e0fec53780ad092a09840e587a51e6e0fe4717404d80fa15341588acb00ee2f7c30d83c305e623b417d8121025a04cc0ec83ad13b20a1415f868d03e211ac3da8f21017e06cc5af8b0c805b01f4043805f005a0c2c1028103020a033c652402d80fa079c308807717be180c043886100be00dc16b82f1065a0ec440482ab10160462011c07d03ce2184053867102fa42d42f3833d05560b1401180ad0b5a1a24301807700fa02ec01b802d1596091400d84a90f12263a011c07700fa02ec0f380a7006e07b403e81e7014e021c03b80bb02fa179c85a833d05560ec403f8619058a19c4344872f03a61a2c0118acb004615a4299804d1002263a0e9c6711552015c03e803705a600b456581d300361b74299851a82fb01dc03e8057010e079c430867100be098413581ef02660e840be82fd06d6046430c815f0e5e1a140754119840a02747c39025038e083c08c417d80fa079c43081ef02660e84135826100ae021c02f899905ae0b740e58fb102fa02820f7c26b00fa079c2ae41ed80361d920f2c71f0cc106c673d82fb0a5e43420d2c5e3056a0c2c164854717ba07f41c78704827312e414e412f80fa00dc5808025025e050c00d4127820a017e337807d034a04e401b805f126a049a0d2c13912561a920c6c07d03ce179c2ec83b882cb189417e8719101104e60188df4824f041c513406f8d261d22018c13900de00c464e8de11bde015c6f381271ab2010c5858d02824f015c6f38125165e049a09cc09f00de017c338854d1bf632746fe861310320cf419b8b3f0caa07641c486b108ea09ac345409f849604e404f880d1bdd04e6338854d00ee01f435d806f00be079c6fd8c9d0c22029c061814f071207b40df41278016340a04fc6bb00fa017c01b837b059237ea037c07d006200dc46280571bce378420b807d0f2a204a018c07d006e23140348031002601bc1bd813880df017c3e08dfa806301a41e2806f02ca00c44a187cd08d6027c3e08126813f027c0d8412786f6025c7d98127171e15d46a84127824e37ba0b2c06f00d201f401b88c502721f041bd413980fa033c64e406f9bf6017e03e8037118a083c02f875b05ba24f409c818d00fa00dc462820f00be1d6c0f78fc500ae379c161806f00d23782037c2dd05ae0c2c1bd405f80fa00dc462818d0d860bcc16d82d70c920a4c02f816505ca0d246ac405f80fa00dc46286c30c920a4c0c6820f03923ec417987a51e6e028c03780570c66379c1618de100d22e441bd8c9d1512017a0c6c07d030f00dc0ab88c4810f01f40f385de80fb007c0438841060e426c03e4087810e007a0bcd02d0d9105660c69024827f11b40bc40cb81962de425741178086345a07dc0750a55029640c833d014a0b5a06ac67114e2132a061c4750d5a29c44fa40ad815a132a060c0770ce209741cb80ad1352045a056ca6f00ee19c412d880f04b9027e2be8a330fe5023e2bb86030be60692044c92b00ee19c405d847b0faa03ac2f6859f0e5e040448380fa80ab11b43ff87eb1e5a030a00fc08f003e022473f81bd00ae3a1c02a8e8d1b92027c5858d18813f023c0de83c5100a0562044c08f037a015c74383c500aa3a340568069002635bc74d8943008639cc68c80891c9a1bec5dc809d1f0e09546e44089811e01540448e8c811f06f402a8e8d00ae3a1c65b809f1cfe01a474d80ad1ade) (ReplayFast.packedGroup 6 0x704034800b001a004c03a80171baa040c0a48748802f01a400e809d0fb2004c03a8a85001a0054005880d19763ae44d68ab31d6d004e034801d001e005403a80b2801b0704034800f00160a04009800d0bf22bf43a48103060e36e2006c00f001a007a007c00f030e0074034800f006e00540058016803b002c04340179d4e2134729400f8016005c763800b0046003c185895c801f003c0058069005a007475d402d802a002c6928b0b1d4d0076005848d1241003e0118037002a002c11e82f3001e010c032801d02ca0c1413c8cc5006e0054005823d003a083432989ab05ba3cd416c802d00c200c401d8ea7091e08e4054403b96f60052018c611002a17ac48f8f5f13b100b600a889b02a9007600a800b0059003e0118037002a002c11e82f30146003c00e802d92ba33140348b451d4d003e179800e803b005400582931f2e127c7e280e9003a0182007c00f01460054005806b1d7600ec00e402385e6005402e8023050a06cc79b8037001600b404180310e92040c03d403180ae00c42f985e309620f62018c015006227642928adc805b06cc79080548047005401b800b047a01d414980a3002a033c005802d004601ee4068dce805b005400585ee804700dc5d78048802f00dc00a800b005a008c034861b123e175457e841300f6216411c801712ba17ec2928092804700b40428037002a002c11e8dd9019e008c6624085805a002c03d8ea700160214043c6fb12b9021616d8037002a002c11e81e700ae0a5c5a28cc50086003c051806b054e0ab475d801500160a4c24f8a4902ce3b2a035c0570cda01ac2418823091a040426a8b4680f7002c763402d80163b1c005802d1241018675d88e112b900b601b80150016307416b807b005a0bc4195816512ba049428480a2805b01ec16d833f183a0b5c030848d005a08cc00a834d13321abc0428087082616c421b89491049021e1a6848d078e184400a865d0cc2182436886cf0d0e13ec235849301960c44051408580160374692407b891a002c75d402d806e079c0168037002a002c11e807b18e233d424b8a2e80f72c2c00a4061806e002c0308afd00d222c2030c037002a002c11e82d703ce015c246806100f6028c15682a7010a005424c800b135e0a4c5708a9d0aa625bc49b820d02163232042c037047a347c2518cba80f7018460e82d700f601a40c8832b0a1101fe406801480f700dc51e4061801601840348ea680c30b6c19f8c1d0466123401b801500160b5c17883b1065605944ae8061175e1712030c0150016028c03081251d41018650680fd086a018200ac01500ae002c0148eb280ab3e5c051401580fe015400a8753011a1ddc0a4401580fe015400a8077806a010c020c0ab00160c1c0428afc802b005402a8041010d005603f8055088e01dc5588777002a09fc06b839f0f26069c03d407780fe00d4055808f00fe015401a804300ee02ac042c00b13a60c1c1ef8b3f05d20b6c54f908c80ef01fc00588d1012a01fa02ac07f13a601fc559807f00aa0c1c60e405585ba01fc042805700ee01a455888c5013e082c0e48fb11a6a0154766409f84060b94037901480ef002c04f8ff7014a00d403b8282814b002c7fb82f904f62ccc1bf9014813f069c0428447013601ee48e861d0c12261c34786891042060403d8762813724740d3898707620bc204cc081012b00d4055808f811a274c183892d033e429460e8a1a8103023430e82f901022ac413d876703b2077c80a891d034e0b14568408d867e2cca044c27b0ece0782042c085091a021e02b8ee8810b015c717805710c6021404188c517ee187417c81f3060e00ac4c587ae810b0034041c66d00a701c4029875880ff015c74340038006000406c407b8c3a068485782cf02f501e635a8e9a80ef0a6480a405380a614bc04d800b05960c1c00f802900162482039c767047501be14c82a103b1014e2be8340809f009c7a04031869a0f7c1ec8a630246201a016c00b00ae3a3404a8029172e393a005c00b00fa00dc223807b0e92040c018400b803600b403e803702de002c03e8037009b040c037400b813e1a4c0058ded00fa00dc024400b806201a403e802d1daa2d1466a800b109a3bfc01b80490caa0d0c039893d209a0d340ba82e9060615fc5c2893303ba047407c402d80fa00dc02b801b1bc600b449a804982061d22016c057047e418a011c0231416002c0148eba8047111c0e0810300a61d2200ec4990fea1ffc41383db0119006e03e8037118a008c03b81bf003623cc0d883408037013401181bf07520ec41d0807d005a012403b86710786079c00d8619126a410c172899902be013c31883270e5e237c075851b013219f40f2401b809a008c0df83a9076201f402f804900ee081400d8a050352033c0508fb1009e00741308159038e083c042401d80fa017c0118049040a079c05390b5015a03342358195003a01e45b08061082607e40db407980ee19c42348130809f0ea41d8825913d5006e0268023037e0ea403e805f0092079c05380770ce2006c23387f308fe16b457589e5009e051c03c8261216a07d45b08439046a018203cc20502b2051c28f80a11f62072c0e382dd0416083c08a8681027a10e40f2404f80fa00dc089401b804619c41e18079009e006c85188f90b8e250c0c7401b80fa19c403c804f20ba)) (q (ReplayFast.packedGroup 6 0x231200dc0290027004c00bc01b002e01f2011c3bf0cda05740f5402185f207341dd401393d20014761401186260014776400f806e007a004c60b0c0e0024007830111ed003e17c837705ce01ca005c0050cda11ec3b9892f0886179423790a708c1000e00280230016004c007800300423a34012801115b205b474d814d017e00b40188baf02a500c63e88ee2805b2b6474d8969020a041c6dd8baf1b410096001800f00423a340098cb1008600cc5d789c68043004c010801d1749008600980030042007449686da8043004c00e8021020e24b4655402184be004a005c021003a00840128013001e002c5d781851091002e001800f1d1a00940108043002600cc016800b006239f2016cad9005900ce6898e7500632b6409f8e9a805b3a6c07b8b22804b0014011c04b001e007a010c0050026003c010804b018d0086009800f000600847468cb10023004465780250bba01b40d74011996a03dc74d8011080900860098027020e24b41838b9b194d004e0078013000a337200ec0051482012a009c0131482007a009c0050045003e0028003006e00a4007801d1d5632f4021901f00423a8c5d78049002500860028d2107e23ad200ec003002f00dc026805e801f049c01489e88007000c007801700520074014801b17010076002801b1d81005e00280171d26008466d4017803a088c00b401d800a012c0b5400f80060074007802d020a1ae4002804b01b6322c04b8f3100fa010c6dc8cf301de210c540402d805a0664008c1050022322a016c67b01a5003e002802d001e32ca016c00501be0044011c04b0379008633d804a801f012c183800e803b00a400e802100362e0a010c00500363aaa00ec0050052007400d8ec2803b006c35c8029003a053406f85290d723cd41fc84950a2e067c1ec874d050a011402e82f3219d00760148ba2800700740108023000600b40188cb50052006c6614031888e11f40188029041e00d40028033003632f201ac01b197100ce35c814d1e6a02847d8852901160fe41428495038e098485a810707b23282018ccb1195e001465986b9029a3cd4294810e805b0014001801d004201c40168031196205dc6594031800a01c400e8021000600b40148031197232f429380b480630014038801d0042000c223802308fa00b40e18177199d00b60028ccd19b632d40148cc302a20712001c005003a0084223802308fa18c408480df0036000c01680311d2600a47604031803a0084223802308fa042406f8003003618c40168031082a00cc6e3800b1ce2140c1e880bf02c500ce014803900b2375a018ce8500523ac2016c005005a00a480f8156805b00141e1802d1d0637040068fdf115900b60bb8dbc80073b8c002802d005239d40018e78805b001400d8e9f1d46000e35c8529014205347d88fc51e6a2c8c014820f05760fe40e38285092a098400190b51b96067c19140238446001401b80c71965008600280710096009c33185dd0022008464a8cdb1996331c0068ab119b10086002804b0022070435480170d72053479a88c11741007600e801b000a374c0828ebc803b00a40cc8005003a046c6e1401d800a012c008896b192d005e0828c9a802b0014558804a8027145c0028dd0801f009c5cd400d882a02e405f89da800b008c0028289000a008c558800f001a005a007c0990045003600280230bee003400e8202801b001401185c30405002e08b8cb4800b1bec002800d00522ee40058a41010200ca005c005001a00a45dc83070059001601080130046290400a800b047a00c4002800f013a02847c3875d006a01fc6934035801a127442180ee804300140068029006a02640104035801e00c400680290a5600ce4e980331cf627b2019c00b060e00ac60e83ef05b500c600980050016186c01183070056274c60e82db005a0b8c04c8761068a006407f8850805b002c04c8afc80470034014801e802700140068029002a004c4d280231d1a049446580a280471d7c01a4013800a00340148021001e001400980a300860f14027814900ed004e00a81251da900160098075001e020c011848d0cda00d400285ce802719b4029801500261064319800f004600d40f58a411991008e246800d005203ea009c01503663cdc04180630145003e00a81ad001e004c559800d0052008603f8e8c802718440068029078a19b43078629003d003e007848d001a00a402d801500a2003c3368ce11482014c01a400f9dfe0034014801f01ba003c6a1803500ee010c496400f801e1ddc13f80d7073e0e8c0d389871239003e30e80151a8233f40f980d118e90036007801f002600345208034801b00340098021011d0036009800d060e007446b807111e60d0200ec04300162904183891d13a6307411082cb050614ec4c3809b0daa05fc388400d8c220034009800f002a002c1e2801f0c52065c3078d250cda2c2c75d401380260036005800d1d4d004e00a800b00261aec00e80511989004e007801f0026005e01a892d0081004e006801500162ac4752801d00a23302006c015001601a430d800d002608f404081f3002e37540818e16802f01a430d8013150a003400a800b047a0be400c802d076e13fc01982dd00ea00740118016805b18a410f80050f2619cc3a74023808e330c1288eb8802f003400a800b002608f40408b6e801b) (q (ReplayFast.packedGroup 5 0x1202004c8c50002001c005862b0045001e00088c5000e042423d80190f7602dc07185a9001d001e0028015001a00044628019000e00240c94015918a2ba4000400f800a000446280190c462ba40c5400d80021af4462400b918a0034008800b0002000c01b8019001e41c45748e9b01da00540028e8f020e227c70440158026001401b80031ade0064311899b04c225e408882dd041604340b58e92801f00045748001000600340088019006e3a6c007859713723c9c20984ff003a001401b80031d260054747401d937213fc2cb841300220064793803700063a6c0828dc31b8e0056023813b0121003e009800d002200042358003006e0754005800f1ade126c27e400f800a11ac00181d5003200dc2ab8178801b002c00088c5000a00dc001811f10d200dc00183bf003216546b7800d00120752006c0190c4604aa005c013000a0004001800b005205a435c8e4a8017000c01b8161000a000c01b8e9315d201e2004c0050bae2a42001c00500962ba400140078032188c548800a80070014025801900060efc5274003800a003400180090ebe00740258307000e019c10382090ad216e454380e0801b00140258019077e293c002804b0c4618b4317801900061d7c00e8629001a03c4183800705b623f409b400d800a006431185e50bc6073a004c00500960c1c10d88a5002e0ec41d0875f0551000e002804b14820014025801906ae00ac1838003005e002400684850916003c42780e0801f00140158307009600643118a5f202614741d98966801b0014025801906ae00ac2cb89b9036a068a004c6230cee1a1433f908b1371000e002804b12f2000c1b285ad1325000e002804b0032188c566802b060e039c4bc87c901fe04d42e68993091612140ee855f07650006007830700060054462800f05f23dfc0048a4100020864006841f0021003601e821f00421874006846b0f221a2c3048a828043004c35385150022025c41888d2801b001405881f9015e3e3479440018c3a003400081e303c2008416d40018002066a006c0130012187413d81e1000208041428140800723140078307000600260028a851efe0812001c013001e231418382f9000628ec142806f05ce0b5419a89fc8007003c4628015060e009c5cd800914822a1400280111efe000c20b81b3013a039479b8f53007e0fdc59b84e7029603cc0128ef9001a37a2012c66d00e202f2004c009009d0056462800f000a06dc01280150312009400a82f90c3a09ec0ef81830ecd005600a82f9000218740eb81d105ce02340ec83071e2e080430482c5133d0096012818902e1009617c82e7011a1874044400f801e) (ReplayFast.packedGroup 2 0x36007c0008005009500060e08009118a0004001800703aa006401b800b077e041408381291b4203242ca81450021002600288c5006e00040018019077e00242ca815a8013005c0098005118a00dc000800300162ba4185863d1d3606ac0a040078012001c00088c50376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33605 : (runProg 6 (evenMask 217) (s33605,get4 s33605 0) p33605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h74 h75 h89 h118 h119 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33605 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u81 81),Z5363,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1799,Z6442,Z1799,Z1799⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7410 u61 61) u125 125),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z263,Z4392,Z263,Z263⟩,⟨(R u118 Z1141 118),Z5583,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1959,Z6742,Z1959,Z1959⟩,⟨(R u118 Z2776 118),Z7597,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z405,Z4863,Z405,Z405⟩,⟨(R u89 Z1397 89),Z5958,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2144,(R Z6915 u74 74),Z2144,Z2144⟩,⟨(R Z3046 u121 121),(R (R Z7816 u61 61) u125 125),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z694,Z5148,Z694,Z694⟩,⟨(R u96 Z1601 96),(R (R Z6166 u61 61) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,Z7131,Z2339,Z2339⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5409,Z1021,Z1021⟩,⟨Z1847,(R (R Z6490 u61 61) u125 125),Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z7450,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z4737,Z294,Z294⟩,⟨Z1191,Z5702,Z1191,Z1191⟩,⟨(R u55 Z1997 55),Z6781,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2807 55),Z7644,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u75 Z546 75),Z4916,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1440 96),Z6008,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2187 u74 74),Z6975,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3100⟩,⟨⟨(R u75 Z762 75),Z5217,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1644 96),(R Z6224 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z7189 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3465⟩⟩,⟨⟨⟨Z173,Z3831,Z173,Z173⟩,⟨Z1044,Z5511,Z1044,Z1044⟩,⟨Z1868,Z6580,Z1868,Z1868⟩,⟨(R (R Z2651 u50 50) u51 51),Z7486,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z4778,Z333,Z333⟩,⟨(R u96 Z1232 96),Z5776,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6826,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2956,Z7671,Z2956,Z2956⟩⟩,⟨⟨Z591,Z5016,Z591,Z591⟩,⟨Z1506,Z6068,Z1506,Z1506⟩,⟨(R u75 Z2231 75),Z7024,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z883,Z5272,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6350,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),(R Z7220 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩⟩,⟨⟨⟨Z192,Z3877,Z192,Z192⟩,⟨Z1095,Z5557,Z1095,Z1095⟩,⟨Z1918,(R (R Z6670 u61 61) u125 125),Z1918,Z1918⟩,⟨Z2679,(R (R Z7556 u61 61) u125 125),Z2679,Z2679⟩⟩,⟨⟨Z357,Z4816,Z357,Z357⟩,⟨(R Z1330 u25 25),Z5834,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2076 112),(R (R Z6873 u61 61) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R (R Z7767 u61 61) u125 125),Z2999,Z2999⟩⟩,⟨⟨Z647,Z5089,Z647,Z647⟩,⟨(R u96 Z1556 96),Z6116,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z7076,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3333⟩,⟨⟨(R Z932 u81 81),Z5318,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1756,(R (R Z6398 u61 61) u125 125),Z1756,Z1756⟩,⟨(R u112 Z2472 112),(R (R (R Z7256 u61 61) u74 74) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z988 u81 81),Z5377,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1812,Z6454,Z1812,Z1812⟩,⟨(R u113 Z2511 113),Z7417,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z4528,Z277,Z277⟩,⟨Z1159,Z5624,Z1159,Z1159⟩,⟨(R u118 Z1966 118),(R Z6750 u74 74),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2782 118),Z7605,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4868,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u89 Z1401 89),Z5974,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2159,Z6940,Z2159,Z2159⟩,⟨(R Z3051 u121 121),(R (R Z7822 u61 61) u125 125),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z706,Z5183,Z706,Z706⟩,⟨(R u96 Z1605 96),(R Z6182 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2345 u125 125),Z7143,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z5422,Z1027,Z1027⟩,⟨Z1853,Z6538,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7455,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z4751,Z298,Z298⟩,⟨(R Z1198 u119 119),Z5720,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2014,Z6790,Z2014,Z2014⟩,⟨(R u55 Z2847 55),Z7652,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u75 Z556 75),Z4937,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1450 96),(R (R Z6028 u61 61) u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,Z6994,Z2203,Z2203⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨(R u75 Z768 75),Z5229,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1648 96),Z6294,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R Z7196 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3495⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,⟨(R (R Z1067 u5 5) u17 17),Z5524,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1873,(R (R Z6598 u61 61) u125 125),Z1873,Z1873⟩,⟨Z2662,Z7494,Z2662,Z2662⟩⟩,⟨⟨Z341,Z4785,Z341,Z341⟩,⟨(R u96 Z1241 96),Z5795,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R (R Z6847 u61 61) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2965,(R (R Z7686 u61 61) u125 125),Z2965,Z2965⟩⟩,⟨⟨(R Z617 u74 74),Z5058,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z6078,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2235 75),(R Z7038 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5287,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z6362,Z1723,Z1723⟩,⟨(R u112 Z2432 112),(R (R (R Z7226 u61 61) u74 74) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,Z5562,Z1124,Z1124⟩,⟨Z1923,(R (R Z6710 u61 61) u125 125),Z1923,Z1923⟩,⟨(R u55 (R u49 Z2694 49) 55),Z7569,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩⟩,⟨⟨Z377,Z4820,Z377,Z377⟩,⟨(R u89 Z1340 89),Z5849,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2090 9),Z6889,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3009,(R (R Z7775 u61 61) u125 125),Z3009,Z3009⟩⟩,⟨⟨Z659,Z5104,Z659,Z659⟩,⟨(R u96 Z1560 96),Z6124,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R (R Z7094 u61 61) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3341⟩,⟨⟨Z941,Z5332,Z941,Z941⟩,⟨Z1762,Z6410,Z1762,Z1762⟩,⟨(R u112 Z2476 112),(R Z7265 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5381,Z999,Z999⟩,⟨Z1817,Z6462,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7425,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z285,Z4592,Z285,Z285⟩,⟨Z1165,Z5671,Z1165,Z1165⟩,⟨(R u118 Z1970 118),(R Z6755 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2786 118),Z7615,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u9 Z466 9),Z4877,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u75 Z1406 75),Z5982,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2168,(R (R Z6958 u61 61) u125 125),Z2168,Z2168⟩,⟨Z3077,(R (R Z7841 u61 61) u125 125),Z3077,Z3077⟩⟩,⟨⟨(R Z723 u74 74),Z5189,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1627 32),(R Z6194 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z7150,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1031,Z5427,Z1031,Z1031⟩,⟨Z1858,Z6548,Z1858,Z1858⟩,⟨(R Z2626 u119 119),(R (R Z7467 u61 61) u125 125),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z309,Z4760,Z309,Z309⟩,⟨(R u32 Z1209 32),Z5746,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2024 u119 119),Z6809,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2885,Z7658,Z2885,Z2885⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4953,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z6046,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z7002,Z2223,Z2223⟩,(R u118 Z3202 118)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5237,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z6314,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),(R Z7206 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3501⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨Z1076,Z5534,Z1076,Z1076⟩,⟨(R (R Z1896 u5 5) u33 33),Z6620,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2671,Z7510,Z2671,Z2671⟩⟩,⟨⟨Z348,Z4794,Z348,Z348⟩,⟨(R u96 Z1247 96),Z5815,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),Z6856,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z7745,Z2988,Z2988⟩⟩,⟨⟨Z622,Z5065,Z622,Z622⟩,⟨(R u32 Z1532 32),Z6092,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z7045 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z923,Z5293,Z923,Z923⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6370,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z7231 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1130 118),Z5569,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1950 u54 54),Z6719,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2726 113),Z7576,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z4830,Z382,Z382⟩,⟨(R Z1359 u74 74),Z5865,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u9 Z2102 9),(R Z6902 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3018,(R (R Z7786 u61 61) u125 125),Z3018,Z3018⟩⟩,⟨⟨(R Z666 u73 73),Z5109,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1575 32),Z6138,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,Z7108,Z2292,Z2292⟩,Z3373⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5337,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6418,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z7272 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5394,Z1016,Z1016⟩,⟨Z1828,Z6470,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7432,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z290,Z4664,Z290,Z290⟩,⟨Z1180,Z5686,Z1180,Z1180⟩,⟨Z1990,(R Z6761 u74 74),Z1990,Z1990⟩,⟨(R u55 Z2795 55),Z7630,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z475,Z4882,Z475,Z475⟩,⟨(R u32 Z1426 32),Z5996,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R (R Z6970 u61 61) u125 125),Z2183,Z2183⟩,Z3087⟩,⟨⟨(R Z747 u11 11),Z5203,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1633 32),(R Z6206 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z7160,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3460⟩⟩,⟨⟨⟨Z161,Z3827,Z161,Z161⟩,⟨Z1037,Z5464,Z1037,Z1037⟩,⟨Z1864,Z6570,Z1864,Z1864⟩,⟨Z2647,(R (R Z7473 u61 61) u125 125),Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4770,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5765,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u119 119),Z6820,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u49 Z2907 49),Z7665,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨(R u89 Z1498 89),Z6054,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2227,Z7016,Z2227,Z2227⟩,(R u55 Z3228 55)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5257,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z6326,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R Z7215 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,⟨(R Z1089 u81 81),Z5547,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1905,Z6644,Z1905,Z1905⟩,⟨Z2675,(R (R Z7538 u61 61) u125 125),Z2675,Z2675⟩⟩,⟨⟨Z352,Z4805,Z352,Z352⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5825,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6866,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u121 121),Z7752,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z630 9),Z5074,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1546 96),(R Z6102 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3322⟩,⟨⟨Z927,Z5305,Z927,Z927⟩,⟨Z1751,Z6378,Z1751,Z1751⟩,⟨(R u48 Z2461 48),(R (R (R Z7237 u61 61) u74 74) u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3617⟩⟩,⟨⟨⟨Z244,Z4224,Z244,Z244⟩,⟨(R u118 Z1137 118),Z5576,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1955,Z6733,Z1955,Z1955⟩,⟨(R u118 Z2770 118),Z7590,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z398,Z4853,Z398,Z398⟩,⟨(R u89 Z1388 89),Z5907,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6908 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3032,Z7800,Z3032,Z3032⟩⟩,⟨⟨Z676,Z5137,Z676,Z676⟩,⟨(R u32 Z1580 32),Z6148,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,Z7112,Z2328,Z2328⟩,Z3385⟩,⟨⟨Z971,Z5355,Z971,Z971⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6426,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z7281 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z984 u81 81),Z5374,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1801,Z6444,Z1801,Z1801⟩,⟨(R u113 Z2506 113),Z7413,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z4396,Z267,Z267⟩,⟨Z1142,Z5585,Z1142,Z1142⟩,⟨(R u118 Z1960 118),Z6746,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2779 118),Z7598,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4865,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5960,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2145,(R (R (R Z6916 u61 61) u74 74) u125 125),Z2145,Z2145⟩,⟨(R Z3047 u121 121),(R (R Z7817 u61 61) u125 125),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z695,Z5150,Z695,Z695⟩,⟨(R u96 Z1602 96),(R (R Z6168 u61 61) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2342 u125 125),(R (R Z7136 u61 61) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z5412,Z1023,Z1023⟩,⟨Z1848,(R (R Z6492 u61 61) u125 125),Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z7451,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z4741,Z295,Z295⟩,⟨Z1195,Z5704,Z1195,Z1195⟩,⟨Z2004,Z6784,Z2004,Z2004⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7645,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u75 Z547 75),Z4927,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1444 96),Z6020,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2188 u74 74),Z6976,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3101⟩,⟨⟨(R u75 Z763 75),Z5223,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1645 96),(R Z6226 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R Z7190 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3488⟩⟩,⟨⟨⟨Z177,Z3842,Z177,Z177⟩,⟨(R (R Z1063 u5 5) u17 17),Z5513,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1869,Z6590,Z1869,Z1869⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7487 u61 61) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z335,Z4779,Z335,Z335⟩,⟨(R u96 Z1235 96),Z5785,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6827,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R (R Z7672 u61 61) u125 125),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z599 75),Z5028,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u89 Z1509 89),Z6070,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2232,(R (R Z7026 u61 61) u125 125),Z2232,Z2232⟩,Z3264⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5277,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),(R Z7221 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3524⟩⟩,⟨⟨⟨Z193,Z3878,Z193,Z193⟩,⟨Z1101,Z5558,Z1101,Z1101⟩,⟨Z1919,(R (R Z6672 u61 61) u125 125),Z1919,Z1919⟩,⟨Z2680,(R (R Z7565 u61 61) u125 125),Z2680,Z2680⟩⟩,⟨⟨Z359,Z4817,Z359,Z359⟩,⟨(R u89 Z1335 89),Z5836,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,(R (R Z6882 u61 61) u125 125),Z2083,Z2083⟩,⟨Z3002,(R (R Z7768 u61 61) u125 125),Z3002,Z3002⟩⟩,⟨⟨Z652,Z5092,Z652,Z652⟩,⟨(R u96 Z1557 96),Z6118,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z7079,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3335⟩,⟨⟨(R Z933 u81 81),Z5322,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1759,(R (R Z6400 u61 61) u125 125),Z1759,Z1759⟩,⟨(R u112 Z2473 112),(R Z7257 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5378,Z989,Z989⟩,⟨Z1813,Z6456,Z1813,Z1813⟩,⟨(R u113 Z2513 113),Z7421,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z4560,Z281,Z281⟩,⟨Z1160,Z5649,Z1160,Z1160⟩,⟨(R u118 Z1967 118),(R Z6751 u74 74),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2783 118),Z7606,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u9 Z460 9),Z4870,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5976,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2164,Z6943,Z2164,Z2164⟩,⟨Z3052,Z7830,Z3052,Z3052⟩⟩,⟨⟨(R Z718 u74 74),Z5184,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1606 96),(R Z6184 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2346 u125 125),(R (R Z7144 u61 61) u125 125),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3436⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3799,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1028,Z5423,Z1028,Z1028⟩,⟨Z1854,Z6540,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z7458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z299,Z4752,Z299,Z299⟩,⟨(R Z1199 u119 119),Z5724,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2016,Z6791,Z2016,Z2016⟩,⟨(R Z2866 u54 54),Z7653,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z557 75),Z4938,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1451 96),Z6030,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,Z6998,Z2217,Z2217⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R u75 Z769 75),Z5230,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1649 96),Z6298,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R Z7200 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3496⟩⟩,⟨⟨⟨Z181,Z3855,Z181,Z181⟩,⟨(R (R Z1068 u5 5) u17 17),Z5526,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1874,(R (R Z6600 u61 61) u125 125),Z1874,Z1874⟩,⟨Z2663,Z7499,Z2663,Z2663⟩⟩,⟨⟨Z342,Z4789,Z342,Z342⟩,⟨(R u96 Z1242 96),Z5801,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2970 u50 50),(R (R Z7687 u61 61) u125 125),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z618,Z5059,Z618,Z618⟩,⟨(R u32 Z1523 32),Z6080,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,(R Z7041 u74 74),Z2236,Z2236⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5288,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6364,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z7228 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1125 118),Z5563,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1924,(R (R Z6712 u61 61) u125 125),Z1924,Z1924⟩,⟨(R u49 Z2700 49),Z7570,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z378,Z4822,Z378,Z378⟩,⟨(R u89 Z1342 89),Z5851,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u9 Z2093 9),Z6894,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3011,Z7776,Z3011,Z3011⟩⟩,⟨⟨Z660,Z5105,Z660,Z660⟩,⟨(R u96 Z1561 96),Z6130,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z7097,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5333,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1763,Z6412,Z1763,Z1763⟩,⟨(R u112 Z2477 112),(R Z7266 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5389,Z1005,Z1005⟩,⟨Z1818,Z6464,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z7427,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z4596,Z286,Z286⟩,⟨(R u55 Z1167 55),Z5679,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1972,(R Z6756 u74 74),Z1972,Z1972⟩,⟨(R u55 Z2789 55),Z7616,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u9 Z469 9),Z4879,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1419 32),Z5990,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z6962,Z2170,Z2170⟩,⟨Z3078,(R (R Z7842 u61 61) u125 125),Z3078,Z3078⟩⟩,⟨⟨Z724,Z5193,Z724,Z724⟩,⟨(R u32 Z1628 32),(R Z6198 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R (R Z7151 u61 61) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z1034,Z5430,Z1034,Z1034⟩,⟨Z1859,Z6560,Z1859,Z1859⟩,⟨Z2628,Z7468,Z2628,Z2628⟩⟩,⟨⟨Z310,Z4762,Z310,Z310⟩,⟨(R u32 Z1210 32),Z5749,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,Z6811,Z2025,Z2025⟩,⟨(R Z2891 u119 119),(R (R Z7659 u61 61) u125 125),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4959,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z6048,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2224 75),Z7006,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3203⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5242,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z6318,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R Z7209 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1077,Z5538,Z1077,Z1077⟩,⟨(R (R Z1897 u5 5) u33 33),Z6624,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2672,(R (R Z7511 u61 61) u125 125),Z2672,Z2672⟩⟩,⟨⟨Z349,Z4799,Z349,Z349⟩,⟨(R u89 Z1281 89),Z5816,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2064 112),Z6857,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,Z7746,Z2989,Z2989⟩⟩,⟨⟨(R u9 Z624 9),Z5068,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1533 32),Z6096,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),(R Z7046 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z924,Z5298,Z924,Z924⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6372,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z7232 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4096,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1131 118),Z5570,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1951,Z6724,Z1951,Z1951⟩,⟨(R u118 Z2764 118),(R (R Z7577 u61 61) u125 125),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z383,Z4839,Z383,Z383⟩,⟨Z1360,Z5870,Z1360,Z1360⟩,⟨(R Z2104 u33 33),(R Z6904 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3021 u51 51),(R (R Z7795 u61 61) u125 125),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z667 u73 73),Z5111,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1576 32),Z6140,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z7109,Z2295,Z2295⟩,Z3375⟩,⟨⟨Z967,Z5339,Z967,Z967⟩,⟨(R (R Z1787 u3 3) u33 33),Z6420,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),(R Z7276 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3765,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1017,Z5399,Z1017,Z1017⟩,⟨Z1834,Z6472,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7433 u61 61) u125 125),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z291,Z4720,Z291,Z291⟩,⟨Z1185,Z5692,Z1185,Z1185⟩,⟨(R u55 Z1993 55),(R Z6762 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2796 55),(R (R Z7631 u61 61) u125 125),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z478,Z4900,Z478,Z478⟩,⟨(R u32 Z1430 32),Z5998,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2184 u74 74),Z6972,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3092⟩,⟨⟨Z748,Z5208,Z748,Z748⟩,⟨(R u32 Z1636 32),(R Z6208 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R (R Z7162 u61 61) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3828,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1040,Z5484,Z1040,Z1040⟩,⟨Z1865,Z6572,Z1865,Z1865⟩,⟨Z2648,Z7476,Z2648,Z2648⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4774,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5767,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2029 u119 119),Z6821,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2946,(R (R Z7666 u61 61) u125 125),Z2946,Z2946⟩⟩,⟨⟨Z579,Z5001,Z579,Z579⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨(R u75 Z2228 75),Z7019,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5263,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z6340,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),(R Z7217 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3512⟩⟩,⟨⟨⟨Z189,Z3873,Z189,Z189⟩,⟨(R Z1091 u81 81),Z5548,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1906,(R (R Z6652 u61 61) u125 125),Z1906,Z1906⟩,⟨Z2676,(R (R Z7545 u61 61) u125 125),Z2676,Z2676⟩⟩,⟨⟨Z353,Z4807,Z353,Z353⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5827,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z6867,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2995 u121 121),(R (R Z7753 u61 61) u125 125),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z5078,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1547 96),Z6110,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z7072,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3326⟩,⟨⟨Z928,Z5306,Z928,Z928⟩,⟨Z1752,Z6380,Z1752,Z1752⟩,⟨(R u48 Z2462 48),(R Z7249 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3618⟩⟩,⟨⟨⟨Z247,Z4236,Z247,Z247⟩,⟨Z1138,Z5577,Z1138,Z1138⟩,⟨(R u118 Z1956 118),Z6738,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2773 118),Z7594,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z401,Z4859,Z401,Z401⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5942,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6910 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3035,(R (R Z7802 u61 61) u125 125),Z3035,Z3035⟩⟩,⟨⟨Z678,Z5142,Z678,Z678⟩,⟨(R u32 Z1582 32),Z6158,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R (R Z7117 u61 61) u125 125),Z2330,Z2330⟩,Z3388⟩,⟨⟨Z972,Z5359,Z972,Z972⟩,⟨Z1796,Z6428,Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R (R Z7282 u61 61) u74 74) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u81 81),Z5375,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,(R (R Z6446 u61 61) u125 125),Z1808,Z1808⟩,⟨(R u113 Z2507 113),Z7414,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4512,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1148,Z5597,Z1148,Z1148⟩,⟨(R u118 Z1962 118),(R (R Z6747 u61 61) u125 125),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),Z7603,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4866,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1399 89),(R Z5962 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2146,Z6937,Z2146,Z2146⟩,⟨(R Z3048 u121 121),Z7820,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z697,Z5160,Z697,Z697⟩,⟨(R u96 Z1603 96),(R Z6174 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z7138,Z2343,Z2343⟩,Z3403⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3774,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1024,Z5414,Z1024,Z1024⟩,⟨Z1851,Z6534,Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R (R Z7452 u61 61) u125 125),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z4743,Z296,Z296⟩,⟨(R Z1196 u119 119),Z5706,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2007,Z6786,Z2007,Z2007⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7649,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u75 Z548 75),Z4931,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1445 96),Z6024,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R (R Z6981 u61 61) u125 125),Z2189,Z2189⟩,Z3103⟩,⟨⟨Z765,Z5225,Z765,Z765⟩,⟨(R u96 Z1646 96),(R (R (R Z6230 u61 61) u74 74) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R Z7192 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3489⟩⟩,⟨⟨⟨Z178,Z3849,Z178,Z178⟩,⟨(R Z1064 u17 17),Z5514,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1870,Z6592,Z1870,Z1870⟩,⟨Z2660,(R (R Z7488 u61 61) u125 125),Z2660,Z2660⟩⟩,⟨⟨Z336,Z4780,Z336,Z336⟩,⟨(R u96 Z1236 96),Z5786,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R (R Z6828 u61 61) u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,Z7675,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z600 75),Z5030,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R Z1516 u125 125),Z6074,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u75 Z2233 75),(R (R Z7035 u61 61) u125 125),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5280,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6354,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),(R Z7224 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1121 u54 54),Z5560,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1920,Z6704,Z1920,Z1920⟩,⟨Z2681,(R (R Z7566 u61 61) u125 125),Z2681,Z2681⟩⟩,⟨⟨Z374,Z4818,Z374,Z374⟩,⟨(R u89 Z1337 89),Z5837,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2086,(R (R Z6883 u61 61) u125 125),Z2086,Z2086⟩,⟨Z3005,Z7769,Z3005,Z3005⟩⟩,⟨⟨Z654,Z5093,Z654,Z654⟩,⟨(R u96 Z1558 96),Z6120,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z7080,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3337⟩,⟨⟨(R Z934 u81 81),Z5328,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1760,Z6402,Z1760,Z1760⟩,⟨(R u112 Z2474 112),(R Z7258 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3715,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z992,Z5379,Z992,Z992⟩,⟨Z1814,Z6458,Z1814,Z1814⟩,⟨(R u113 Z2516 113),(R (R Z7422 u61 61) u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z4576,Z283,Z283⟩,⟨(R u55 Z1161 55),Z5668,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1968,(R Z6752 u74 74),Z1968,Z1968⟩,⟨(R u118 Z2784 118),(R (R Z7611 u61 61) u125 125),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u9 Z463 9),Z4875,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u75 Z1403 75),Z5978,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2165,Z6944,Z2165,Z2165⟩,⟨Z3054,(R (R Z7831 u61 61) u125 125),Z3054,Z3054⟩⟩,⟨⟨(R Z720 u74 74),Z5185,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1607 96),(R Z6186 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2347 u125 125),Z7145,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3437⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3818,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1029,Z5424,Z1029,Z1029⟩,⟨Z1856,Z6542,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7459,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4754,Z300,Z300⟩,⟨(R Z1200 u119 119),Z5744,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2018,(R (R Z6792 u61 61) u125 125),Z2018,Z2018⟩,⟨(R u118 Z2878 118),Z7654,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 Z558 75),Z4942,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1452 96),(R Z6034 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,Z6999,Z2218,Z2218⟩,(R Z3184 u54 54)⟩,⟨⟨Z774,Z5231,Z774,Z774⟩,⟨(R u96 Z1650 96),Z6302,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7201 u61 61) u74 74) u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3498⟩⟩,⟨⟨⟨Z182,Z3858,Z182,Z182⟩,⟨Z1070,Z5529,Z1070,Z1070⟩,⟨(R (R Z1893 u5 5) u33 33),Z6606,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2664,(R (R Z7500 u61 61) u125 125),Z2664,Z2664⟩⟩,⟨⟨Z346,Z4790,Z346,Z346⟩,⟨(R u96 Z1244 96),Z5810,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z6854,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R (R Z7740 u61 61) u125 125),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z619 9),Z5062,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1530 32),Z6089,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R Z7043 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z920,Z5289,Z920,Z920⟩,⟨(R (R Z1734 u2 2) u33 33),Z6366,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),(R Z7229 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,Z5564,Z1127,Z1127⟩,⟨Z1931,(R Z6714 u74 74),Z1931,Z1931⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7571,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z379,Z4825,Z379,Z379⟩,⟨Z1348,Z5857,Z1348,Z1348⟩,⟨(R u9 Z2096 9),Z6895,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3012,(R (R Z7781 u61 61) u125 125),Z3012,Z3012⟩⟩,⟨⟨Z664,Z5106,Z664,Z664⟩,⟨(R u32 Z1573 32),Z6134,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z7100,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3352⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5334,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z6414,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z7269 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1010,Z5391,Z1010,Z1010⟩,⟨Z1821,Z6466,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7428,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z4624,Z287,Z287⟩,⟨Z1175,Z5681,Z1175,Z1175⟩,⟨Z1977,(R Z6757 u74 74),Z1977,Z1977⟩,⟨(R u55 Z2790 55),(R (R Z7617 u61 61) u125 125),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z471,Z4880,Z471,Z471⟩,⟨(R u32 Z1420 32),Z5992,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z6964,Z2176,Z2176⟩,⟨Z3080,(R (R Z7852 u61 61) u125 125),Z3080,Z3080⟩⟩,⟨⟨(R Z745 u11 11),Z5198,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1629 32),(R Z6200 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z7152,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,⟨Z1035,Z5436,Z1035,Z1035⟩,⟨Z1860,Z6564,Z1860,Z1860⟩,⟨Z2645,Z7471,Z2645,Z2645⟩⟩,⟨⟨Z320,Z4768,Z320,Z320⟩,⟨(R u32 Z1215 32),Z5760,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2026 u119 119),Z6816,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u49 Z2895 49),Z7660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4960,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1466,Z6050,Z1466,Z1466⟩,⟨(R u75 Z2225 75),(R (R Z7008 u61 61) u125 125),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5248,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z6322,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),(R Z7213 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3505⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨Z1082,Z5541,Z1082,Z1082⟩,⟨Z1899,(R (R Z6628 u61 61) u125 125),Z1899,Z1899⟩,⟨Z2673,Z7522,Z2673,Z2673⟩⟩,⟨⟨Z350,Z4803,Z350,Z350⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5823,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),(R (R Z6862 u61 61) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7747 u61 61) u125 125),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z625 9),Z5072,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1534 32),(R (R Z6098 u61 61) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z7047 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3318⟩,⟨⟨Z925,Z5303,Z925,Z925⟩,⟨Z1749,Z6374,Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R Z7235 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1133,Z5573,Z1133,Z1133⟩,⟨(R u118 Z1953 118),Z6725,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2768 118),Z7588,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z386,Z4848,Z386,Z386⟩,⟨(R (R Z1381 u11 11) u25 25),Z5871,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2110,(R Z6905 u74 74),Z2110,Z2110⟩,⟨(R Z3023 u51 51),(R (R Z7796 u61 61) u125 125),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z669 u73 73),Z5114,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1577 32),Z6142,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,Z7110,Z2313,Z2313⟩,Z3378⟩,⟨⟨Z968,Z5342,Z968,Z968⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6422,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R (R (R Z7277 u61 61) u74 74) u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z5404,Z1018,Z1018⟩,⟨Z1845,Z6484,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7446,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z292,Z4735,Z292,Z292⟩,⟨Z1186,Z5697,Z1186,Z1186⟩,⟨(R u55 Z1994 55),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2797 55),(R (R Z7632 u61 61) u125 125),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u75 Z544 75),Z4906,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1431 32),Z6002,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2185 u74 74),Z6973,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3093⟩,⟨⟨(R Z749 u11 11),Z5211,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1642 32),(R Z6210 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R (R Z7171 u61 61) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3829,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1041,Z5487,Z1041,Z1041⟩,⟨Z1866,Z6574,Z1866,Z1866⟩,⟨(R (R Z2649 u50 50) u51 51),Z7477,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z4775,Z329,Z329⟩,⟨(R u32 Z1221 32),Z5770,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6822,Z2030,Z2030⟩,⟨Z2947,Z7667,Z2947,Z2947⟩⟩,⟨⟨(R Z588 u11 11),Z5002,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 Z1503 89),Z6064,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2229,Z7020,Z2229,Z2229⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5267,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z6346 u61 61) u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R Z7218 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3517⟩⟩,⟨⟨⟨Z190,Z3874,Z190,Z190⟩,⟨(R Z1093 u81 81),Z5550,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1911,Z6664,Z1911,Z1911⟩,⟨Z2677,(R (R Z7551 u61 61) u125 125),Z2677,Z2677⟩⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨Z1307,Z5832,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6868 u61 61) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u121 121),Z7756,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z634,Z5083,Z634,Z634⟩,⟨(R u96 Z1548 96),Z6112,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z7073,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3328⟩,⟨⟨(R Z930 u81 81),Z5309,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1753,Z6392,Z1753,Z1753⟩,⟨(R u48 Z2465 48),(R Z7250 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3619⟩⟩,⟨⟨⟨Z261,Z4288,Z261,Z261⟩,⟨(R u118 Z1139 118),Z5580,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨(R u118 Z2774 118),Z7595,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z403,Z4860,Z403,Z403⟩,⟨(R u89 Z1390 89),Z5954,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6911 u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3044,Z7805,Z3044,Z3044⟩⟩,⟨⟨Z679,Z5143,Z679,Z679⟩,⟨(R u96 Z1599 96),Z6160,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2332,Z7128,Z2332,Z2332⟩,Z3393⟩,⟨⟨Z980,Z5360,Z980,Z980⟩,⟨Z1797,Z6438,Z1797,Z1797⟩,⟨(R u112 Z2487 112),(R (R (R Z7291 u61 61) u74 74) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u81 81),Z5376,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1810,(R (R Z6448 u61 61) u125 125),Z1810,Z1810⟩,⟨(R u113 Z2509 113),Z7416,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z4516,Z276,Z276⟩,⟨(R u55 Z1155 55),Z5610,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1963,(R Z6749 u74 74),Z1963,Z1963⟩,⟨(R u118 Z2781 118),(R (R Z7604 u61 61) u125 125),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4867,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5970,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2156,Z6939,Z2156,Z2156⟩,⟨(R Z3049 u121 121),Z7821,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z705,Z5164,Z705,Z705⟩,⟨(R u96 Z1604 96),(R Z6178 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2344 u125 125),Z7139,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5416,Z1025,Z1025⟩,⟨Z1852,Z6536,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z7454,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z297,Z4745,Z297,Z297⟩,⟨(R Z1197 u119 119),Z5707,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2010,Z6787,Z2010,Z2010⟩,⟨Z2840,(R (R Z7651 u61 61) u125 125),Z2840,Z2840⟩⟩,⟨⟨(R u75 Z555 75),Z4932,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1446 96),(R (R Z6026 u61 61) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6993,Z2200,Z2200⟩,Z3104⟩,⟨⟨(R u75 Z767 75),Z5227,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1647 96),(R (R (R Z6232 u61 61) u74 74) u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R Z7193 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3491⟩⟩,⟨⟨⟨Z179,Z3852,Z179,Z179⟩,⟨(R (R Z1065 u5 5) u17 17),Z5522,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1871,Z6596,Z1871,Z1871⟩,⟨Z2661,Z7492,Z2661,Z2661⟩⟩,⟨⟨Z340,Z4784,Z340,Z340⟩,⟨(R u96 Z1238 96),Z5787,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z6841,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R (R Z7677 u61 61) u125 125),Z2962,Z2962⟩⟩,⟨⟨Z611,Z5053,Z611,Z611⟩,⟨Z1519,Z6076,Z1519,Z1519⟩,⟨(R u75 Z2234 75),(R (R Z7036 u61 61) u125 125),(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5286,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6356,Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R Z7225 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,Z5561,Z1122,Z1122⟩,⟨Z1922,(R (R Z6708 u61 61) u125 125),Z1922,Z1922⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7568,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z375,Z4819,Z375,Z375⟩,⟨(R u89 Z1338 89),Z5847,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2087 9),(R Z6884 u74 74),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3006,Z7770,Z3006,Z3006⟩⟩,⟨⟨Z658,Z5095,Z658,Z658⟩,⟨(R u96 Z1559 96),Z6122,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R (R Z7081 u61 61) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3339⟩,⟨⟨Z936,Z5330,Z936,Z936⟩,⟨Z1761,Z6404,Z1761,Z1761⟩,⟨(R u112 Z2475 112),(R (R (R Z7264 u61 61) u74 74) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z5380,Z993,Z993⟩,⟨Z1815,Z6460,Z1815,Z1815⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7424,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z284,Z4588,Z284,Z284⟩,⟨(R u55 Z1164 55),Z5669,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u118 Z1969 118),(R Z6754 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2785 118),Z7612,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u9 Z465 9),Z4876,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1404,Z5980,Z1404,Z1404⟩,⟨Z2167,(R (R Z6945 u61 61) u125 125),Z2167,Z2167⟩,⟨Z3075,(R (R Z7832 u61 61) u125 125),Z3075,Z3075⟩⟩,⟨⟨Z721,Z5186,Z721,Z721⟩,⟨(R u96 Z1608 96),(R Z6188 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z7146,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z5425,Z1030,Z1030⟩,⟨Z1857,Z6546,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R (R Z7460 u61 61) u125 125),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z4758,Z308,Z308⟩,⟨(R u32 Z1203 32),Z5745,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,Z6808,Z2021,Z2021⟩,⟨(R u118 Z2879 118),Z7657,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4952,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z6042,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2219 75),(R (R Z7000 u61 61) u125 125),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u118 Z3201 118)⟩,⟨⟨Z777,Z5234,Z777,Z777⟩,⟨(R u96 Z1651 96),Z6310,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z7202 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩⟩,⟨⟨⟨Z183,Z3859,Z183,Z183⟩,⟨Z1071,Z5531,Z1071,Z1071⟩,⟨(R (R Z1894 u5 5) u33 33),Z6608,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2670,Z7504,Z2670,Z2670⟩⟩,⟨⟨Z347,Z4793,Z347,Z347⟩,⟨(R u96 Z1245 96),Z5813,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R (R Z6855 u61 61) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z7741,Z2985,Z2985⟩⟩,⟨⟨Z621,Z5063,Z621,Z621⟩,⟨(R u32 Z1531 32),Z6090,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z7044 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z921,Z5291,Z921,Z921⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6368,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z7230 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1128 118),Z5565,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1948 u54 54),Z6716,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7572,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z380,Z4828,Z380,Z380⟩,⟨Z1351,Z5859,Z1351,Z1351⟩,⟨(R u9 Z2099 9),(R (R Z6900 u61 61) u125 125),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3015,Z7784,Z3015,Z3015⟩⟩,⟨⟨(R Z665 u73 73),Z5107,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1574 32),Z6136,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R (R Z7106 u61 61) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3357⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5336,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6416,Z1770,Z1770⟩,⟨(R u112 Z2479 112),(R (R (R Z7271 u61 61) u74 74) u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1015,Z5393,Z1015,Z1015⟩,⟨Z1822,Z6468,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z7431,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z4632,Z289,Z289⟩,⟨Z1177,Z5684,Z1177,Z1177⟩,⟨(R u55 Z1989 55),(R Z6758 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2791 55),Z7620,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z472,Z4881,Z472,Z472⟩,⟨(R u32 Z1425 32),Z5994,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,Z6969,Z2179,Z2179⟩,Z3086⟩,⟨⟨(R Z746 u11 11),Z5202,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1632 32),(R Z6202 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2361 48),(R (R Z7157 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3456⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,⟨Z1036,Z5453,Z1036,Z1036⟩,⟨Z1863,(R (R Z6568 u61 61) u125 125),Z1863,Z1863⟩,⟨Z2646,Z7472,Z2646,Z2646⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4769,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5764,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2027 u119 119),(R (R Z6817 u61 61) u125 125),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u49 Z2901 49),Z7661,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4971,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z6052,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2226,(R (R Z7015 u61 61) u125 125),Z2226,Z2226⟩,Z3211⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5253,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z6324,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7214 u61 61) u74 74) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,⟨Z1083,Z5543,Z1083,Z1083⟩,⟨Z1901,Z6632,Z1901,Z1901⟩,⟨Z2674,(R (R Z7530 u61 61) u125 125),Z2674,Z2674⟩⟩,⟨⟨Z351,Z4804,Z351,Z351⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5824,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6863,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u121 121),Z7748,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z628,Z5073,Z628,Z628⟩,⟨(R u32 Z1535 32),(R (R Z6100 u61 61) u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),(R Z7051 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320⟩,⟨⟨Z926,Z5304,Z926,Z926⟩,⟨Z1750,Z6376,Z1750,Z1750⟩,⟨(R u48 Z2457 48),(R Z7236 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4216,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1134 118),Z5574,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1954,(R Z6731 u74 74),Z1954,Z1954⟩,⟨(R u118 Z2769 118),Z7589,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z391,Z4851,Z391,Z391⟩,⟨(R (R Z1383 u11 11) u25 25),Z5879,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R Z2130 u121 121),(R Z6907 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3031,Z7797,Z3031,Z3031⟩⟩,⟨⟨(R Z670 u73 73),Z5117,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1578 32),Z6146,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,Z7111,Z2326,Z2326⟩,Z3384⟩,⟨⟨Z969,Z5353,Z969,Z969⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6424,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7280 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3769,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1019,Z5405,Z1019,Z1019⟩,⟨Z1846,Z6488,Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z7447,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z4736,Z293,Z293⟩,⟨Z1188,Z5701,Z1188,Z1188⟩,⟨(R u55 Z1996 55),Z6780,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2803 55),Z7643,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨(R u75 Z545 75),Z4911,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1432 32),Z6006,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2186 u74 74),Z6974,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3098⟩,⟨⟨(R u75 Z761 75),Z5213,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1643 96),(R Z6212 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R (R Z7172 u61 61) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3830,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1042,Z5505,Z1042,Z1042⟩,⟨Z1867,Z6578,Z1867,Z1867⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7478 u61 61) u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z4776,Z332,Z332⟩,⟨(R u96 Z1229 96),Z5775,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6823,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2950,Z7670,Z2950,Z2950⟩⟩,⟨⟨(R Z590 u11 11),Z5014,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u89 Z1504 89),Z6066,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u75 Z2230 75),(R (R Z7021 u61 61) u125 125),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5269,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6348 u61 61) u125 125),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),(R Z7219 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩⟩,⟨⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R Z1094 u81 81),Z5556,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1912,Z6668,Z1912,Z1912⟩,⟨Z2678,Z7554,Z2678,Z2678⟩⟩,⟨⟨Z356,Z4815,Z356,Z356⟩,⟨Z1327,Z5833,Z1327,Z1327⟩,⟨(R u112 Z2074 112),Z6871,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u121 121),(R (R Z7758 u61 61) u125 125),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z5088,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1549 96),Z6114,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z7075,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3331⟩,⟨⟨(R Z931 u81 81),Z5313,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1754,Z6396,Z1754,Z1754⟩,⟨(R u48 Z2471 48),(R Z7251 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3620⟩⟩,⟨⟨⟨Z262,Z4344,Z262,Z262⟩,⟨(R u118 Z1140 118),Z5581,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1958 118),Z6741,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2775 118),(R (R Z7596 u61 61) u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z404,Z4861,Z404,Z404⟩,⟨(R u75 Z1394 75),Z5956,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2136,(R Z6914 u74 74),Z2136,Z2136⟩,⟨Z3045,(R (R Z7807 u61 61) u125 125),Z3045,Z3045⟩⟩,⟨⟨Z680,Z5147,Z680,Z680⟩,⟨(R u96 Z1600 96),Z6162,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z7130,Z2334,Z2334⟩,Z3394⟩,⟨⟨Z982,Z5362,Z982,Z982⟩,⟨Z1798,Z6440,Z1798,Z1798⟩,⟨(R u49 Z2499 49),(R (R (R Z7292 u61 61) u74 74) u125 125),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33605 ok33605)
