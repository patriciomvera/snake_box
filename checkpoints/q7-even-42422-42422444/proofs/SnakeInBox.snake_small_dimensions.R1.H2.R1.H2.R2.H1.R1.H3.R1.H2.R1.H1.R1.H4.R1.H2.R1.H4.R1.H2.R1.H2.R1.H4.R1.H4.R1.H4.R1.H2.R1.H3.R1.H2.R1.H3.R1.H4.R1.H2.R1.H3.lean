import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s41460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 6272631656766815633428) (lf 57349)) (node (lf 10773132750418941878276) (lf 8043600154838469885976) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035941177416278150) (lf 9150666020136072118318) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445732885817342951584) (lf 1098968479837356068) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171595) (lf 3277139) (lf 9224317882944665042980) (lf 1171595)) (node (lf 12684992653) (lf 7379481341585722294300) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 9371846811632964010042) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017710) (lf 1157560360539963508) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187857) (lf 7895891089861657165840) (lf 9224444004624952574026) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9372026940224896368670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449557) (lf 9372026969911710318676) (lf 16443449557) (lf 16443449557)) (node (lf 9372058511608756486326) (lf 9076707886164538376200) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 828750302635262088) (lf 6346391613663047041048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 16846119115) (lf 88520082128908) (lf 16846119115) (lf 16846119115)) (node (lf 140204310257855) (lf 8781596011980690964492) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 73735) (lf 3440941) (lf 7453376399873705295892) (lf 73735)) (node (lf 126455515512966) (lf 8855337958876459368472) (lf 126455515512966) (lf 126455515512966)) (node (lf 50033081294923) (lf 9371864822732938641460) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 1098971778372239402) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 9224263843047671382058) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 9298122869240100470812) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 9150666026733141884986) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 9224002615577585745928) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 9371702673355143708688) (lf 1108019656671527016) (lf 14161191059)) (node (lf 3825541145) (lf 7379508369780556333096) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 9372081016405773746266) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 5460875833932270125068) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12550660235) (lf 6420223625954293252120) (lf 12550660235) (lf 12550660235)) (node (lf 12819226783) (lf 9371846803936382615596) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 891801246435426318) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 7305577264003856629774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209157) (lf 3375425) (lf 9224317874148572020756) (lf 40133852209157)) (node (lf 1342097980676988938) (lf 9371900836136794882072) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12249052440094493458444) (lf 9372080995515052818484) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250187) (lf 1157560357452955718) (lf 16846250187) (lf 16846250187))) (node (node (lf 918828892453732493) (lf 3309943) (lf 9224480015829785559082) (lf 918828892453732493)) (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 9298140907827865796680) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 7748299118475156291592) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626131) (lf 9371846788543219826704) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624193450027) (lf 7822257249148155150376) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 1157506477221642248) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 9002677717688710758412) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164998020239958028) (lf 7527046284777389129752) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 8043591159733843034158) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 1125988427059118094) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 7305676343195658960910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 7748524313849688014884) (lf 110512261243017)) (node (lf 90671650296583557193433100) (lf 6715326497336932417564) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832738445) (lf 8043744286519220420662) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 1157555960211685458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96216999387271) (lf 3441021) (lf 9003083073541012045894) (lf 96216999387271)) (node (lf 7852171285) (lf 8855256897381701435422) (lf 7852171285) (lf 7852171285)) (node (lf 1089990970954121427) (lf 9298122896727891165262) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672243) (lf 7453250292487068925960) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3691241479) (lf 6198808653873847435288) (lf 3691241479) (lf 3691241479)) (node (lf 4094074925) (lf 7822347321140702724136) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195859) (lf 1125988426656464904) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 9002776796880513089548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619609742) (lf 9150368770466037219352) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1736908) (lf 8043708253324154880046) (lf 1736908) (lf 1736908)) (node (lf 729169) (lf 1157559254585868308) (lf 729169) (lf 729169)) (node (lf 3522833) (lf 9076707889463073259534) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 738671709728833556) (lf 1138823)) (node (lf 12081004709) (lf 7379535382582227583000) (lf 12081004709) (lf 12081004709)) (node (lf 57729796874311) (lf 9372080992216517935150) (lf 57729796874311) (lf 57729796874311)) (node (lf 16242262246) (lf 1125990077601628196) (lf 16242262246) (lf 16242262246))) (node (node (lf 1663115) (lf 3424597) (lf 9003083054849314373668) (lf 1663115)) (node (lf 61026184060971) (lf 7379517370382741323804) (lf 61026184060971) (lf 61026184060971)) (node (lf 131406606491851) (lf 8855364999165921312826) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372022478413690945710) (lf 1157562559697469558) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 26939175837705) (lf 5829873768000938803216) (lf 1071972167417921618) (lf 26939175837705)) (node (lf 516151) (lf 7600833269868454576168) (lf 516151) (lf 516151)) (node (lf 16443416725) (lf 9298140915524447191126) (lf 16443416725) (lf 16443416725)) (node (lf 113643749955258445950812216) (lf 9002956938666584981512) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822190145161560200) (lf 6862900447727854010392) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 6862999537914772619308) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1098966829160628236) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 1071933684510949388) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 581639) (lf 3162419) (lf 9002902902068126203924) (lf 581639)) (node (lf 57727112224777) (lf 7600977376260437671960) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360156401674) (lf 9371873829932193398836) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7047028777) (lf 1157562554597195818) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787531) (lf 3285391) (lf 9076707904856236048426) (lf 112709673787531)) (node (lf 16040452239) (lf 9372080982320913285148) (lf 16040452239) (lf 16040452239)) (node (lf 5436448841) (lf 9372062984415078187066) (lf 5436448841) (lf 5436448841)) (node (lf 8389599349) (lf 7305550239107557474312) (lf 8389599349) (lf 8389599349))) (node (node (lf 46731190542357) (lf 9297933711458680799248) (lf 9224480053213180903534) (lf 46731190542357)) (node (lf 12416639145) (lf 8043591156435308150824) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 9372081032898448162936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702428837122097210) (lf 7453124193896525578252) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14698373259) (lf 7379454317788934766616) (lf 14698373259) (lf 14698373259)) (node (lf 516157) (lf 7896161321232462676012) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 945844441963970574) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 8781316789903305113614) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 1125981278891212820) (lf 40134926082057)) (node (lf 96218878664843) (lf 9371909843336049639448) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027432139) (lf 7896107283534492270646) (lf 14027432139) (lf 14027432139)) (node (lf 16980467917) (lf 1157540566511796298) (lf 16980467917) (lf 16980467917))) (node (node (lf 25840603766799) (lf 3449251) (lf 9002920943954426413126) (lf 25840603766799)) (node (lf 11879686289) (lf 7895990176750040891422) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 9298276015816687157320) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 9076464691784659927048) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525703317) (lf 7896134284241535614992) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393259) (lf 9150422822457658785832) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 1157533965012746248) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084829) (lf 7305649320498383061004) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14832345237) (lf 8855211858086892765208) (lf 14832345237) (lf 14832345237)) (node (lf 1515697) (lf 7896026214343152943150) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 765700457271476244) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 9002776797980024717326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900812294652502150) (lf 3260747) (lf 9076689887159191650340) (lf 900812294652502150)) (node (lf 11879686315) (lf 8043492070646436053020) (lf 11879686315) (lf 11879686315)) (node (lf 44535523139599) (lf 9371909859828724056118) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648379043718479918) (lf 1157560358258262098) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198713999) (lf 3359103) (lf 9224480031222948347974) (lf 113811198713999)) (node (lf 101716973625493) (lf 7896044219945569435678) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954113170) (lf 9371927887421373104206) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672215) (lf 9224137723566407106568) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252030385236410374) (lf 6715317487938654404632) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 8389107757) (lf 9371873823335123632168) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 725160913262510092) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634747966) (lf 891789699013197836) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270361) (lf 7379508360984463310872) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 9371873826633658515502) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 1157562553120800788) (lf 1827025) (lf 1827025)) (node (lf 3293461) (lf 9076743918260092289038) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 872488965) (lf 3309861) (lf 9224110708565712601108) (lf 872488965)) (node (lf 12282306695) (lf 9150422813661565763608) (lf 12282306695) (lf 12282306695)) (node (lf 12101532535098593320968) (lf 9371765743541136310324) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 195720855224356) (lf 909820594022334506) (lf 195720855224356) (lf 195720855224356))) (node (node (lf 15944059559941) (lf 3539291) (lf 9224471005331995918372) (lf 15944059559941)) (node (lf 11142328850567662002190) (lf 9150485866255372320796) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609439662223) (lf 8043735281518988918842) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161131920359472) (lf 6272523563778688778248) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849055752) (lf 9371648630159615164432) (lf 9003083080138081812562) (lf 82209907429036952849055752)) (node (lf 16577454263) (lf 7600842277067709333544) (lf 16577454263) (lf 16577454263)) (node (lf 6376054867) (lf 9298276023513268551766) (lf 6376054867) (lf 6376054867)) (node (lf 1153058410315284696) (lf 1098953083654569992) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698143901) (lf 7822131139562495524888) (lf 14698143901) (lf 14698143901)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1125988426924900364) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 9003083041655174840332) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1171591) (lf 3309875) (lf 909808495569223700) (lf 1171591)) (node (lf 11342749833) (lf 7896134288639582126104) (lf 11342749833) (lf 11342749833)) (node (lf 120410282221707) (lf 9371900851529957670964) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500509225) (lf 1157540566243360838) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 3441009) (lf 9076743933653255077930) (lf 95118293082253)) (node (lf 7583703087) (lf 6715371534432717832222) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 9371873840927309676616) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 8781289765007005958152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 7895990169053459496976) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 7822239234749645635624) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 108862456733766) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067229403) (lf 9076437672385918910476) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 981886983952629898) (lf 7895963151853741735960) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 499745) (lf 9298122878036193493036) (lf 499745) (lf 499745)) (node (lf 1826911) (lf 1071945231530573838) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 7305649321597894688782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760605869319544422404) (lf 3227975) (lf 7453250307880231714852) (lf 79791760605869319544422404)) (node (lf 1053944579064430763) (lf 9371927857734559154200) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13758980237) (lf 9298059833138968330294) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 1157555959674814538) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863667727) (lf 3219847) (lf 8781596043866528170054) (lf 43433863667727)) (node (lf 16174686353) (lf 6715425577628246376478) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 9371900864724097204300) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982617780) (lf 7453223270889304653832) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 954848893111279762) (lf 9298122862643030704144) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16845889723) (lf 7600959370658021179432) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 1157540562082611208) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 8781388846397831544844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 6715398552731947221016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105521) (lf 9371783754641110941742) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 909815645347594260) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 7748524301755060109326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 5033271307) (lf 3391821) (lf 8781559996377811468324) (lf 5033271307)) (node (lf 12684992683) (lf 6420223628153316507676) (lf 12684992683) (lf 12684992683)) (node (lf 61028197556239) (lf 9372062982216054931510) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 141303216980072) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113810124955783) (lf 5756068777307456864272) (lf 9076743951245441122378) (lf 113810124955783)) (node (lf 134702859460773) (lf 7896134291938117009438) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200349672429731860) (lf 9372062995410194464846) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805995245751) (lf 8781541966586139164680) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 7600761203478323494936) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 8855401018067335692328) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 1157515273583230988) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 9224263826554996965388) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319065) (lf 9150395792063801491480) (lf 1319065) (lf 1319065)) (node (lf 1468220762757849094) (lf 9371900848231422787630) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1810641) (lf 891802894830452772) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 1107963581578412046) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483134469) (lf 3260715) (lf 765693307493105684) (lf 2483134469)) (node (lf 15503646895) (lf 7600959361861928157208) (lf 15503646895) (lf 15503646895)) (node (lf 14027399305) (lf 7896107282434980642868) (lf 14027399305) (lf 14027399305)) (node (lf 16577781959) (lf 93469293740074) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 3440993) (lf 891806191687614506) (lf 42334217707533)) (node (lf 16040468655) (lf 9371873816738053865500) (lf 16040468655) (lf 16040468655)) (node (lf 8781587041621250719886) (lf 9298122885732774887482) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577896691) (lf 630578721601978376) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 7526983229984559317008) (lf 9224480037820018114642) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 9150368779262130241576) (lf 3825655833) (lf 3825655833)) (node (lf 7986733143) (lf 9298239996915272777818) (lf 7986733143) (lf 7986733143)) (node (lf 1153058410180837560) (lf 9076870015751124008968) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14698127499) (lf 9150296712871999160344) (lf 14698127499) (lf 14698127499)) (node (lf 17114325179) (lf 7822320301741961707564) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 738678859104550926) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 9224470992137856385036) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541129293831) (lf 3473717) (lf 9224281845351552991252) (lf 22541129293831)) (node (lf 101716168319113) (lf 9371873814539030609944) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576194228362) (lf 9298140896832749518900) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1925291) (lf 1157555959406379078) (lf 1925291) (lf 1925291))) (node (node (lf 774704907479523466) (lf 3539313) (lf 1107978974741200938) (lf 774704907479523466)) (node (lf 3288670225) (lf 7822176178857304195102) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 9298122893429356281928) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 6051198663690790535176) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645284720644) (lf 7600878292670588829712) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622809) (lf 9150404808059149271080) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 1157502079175065608) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 7453151215494289850380) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51131384569877) (lf 9297915701458217795608) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564857) (lf 9372062976718496792620) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 1098956383061966862) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370119) (lf 3408201) (lf 9002776810074652622884) (lf 110511187370119)) (node (lf 1417261) (lf 6198817663272125448220) (lf 1417261) (lf 1417261)) (node (lf 1712333) (lf 9150512902146787754038) (lf 1712333) (lf 1712333)) (node (lf 131957100478636) (lf 1157560357721391178) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 81605370723245044522893318) (lf 3342715) (lf 1071965570348154950) (lf 81605370723245044522893318)) (node (lf 20535787574) (lf 6863008537417445982238) (lf 20535787574) (lf 20535787574)) (node (lf 133605361361107) (lf 7896161339924160348238) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440148023) (lf 9002749773083725561864) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691241497) (lf 9372026932528314974224) (lf 3691241497) (lf 3691241497)) (node (lf 4094124085) (lf 9150485872852442087464) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1098966828892192776) (lf 16711884953) (lf 16711884953)) (node (lf 16980599005) (lf 7305676342096147333132) (lf 16980599005) (lf 16980599005))) (node (node (lf 10551960982613844549646) (lf 7600842268271616311320) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14228750536) (lf 8855337970971087274030) (lf 14228750536) (lf 14228750536)) (node (lf 9371950412022486253726) (lf 141297177133076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408145) (lf 9224263827654508593166) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597722763) (lf 3457359) (lf 945846088681275428) (lf 9597722763)) (node (lf 11879686285) (lf 7379472334386467536924) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300615) (lf 8043681238323460374586) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452463) (lf 141304022384744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842263877932630150) (lf 6715299469142098378768) (lf 1107996566927245386) (lf 7600842263877932630150)) (node (lf 1098981675520925860) (lf 8855401012569777553438) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 9298122900026426048596) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363702) (lf 7748542312855034740744) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3825410057) (lf 8855139800492854706200) (lf 3825410057) (lf 3825410057)) (node (lf 16980091061) (lf 9298140890235679752232) (lf 16980091061) (lf 16980091061)) (node (lf 16846151899) (lf 1157533965281181708) (lf 16846151899) (lf 16846151899)) (node (lf 140204578824383) (lf 9002920912068589207564) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3557105701) (lf 7527091320773662916632) (lf 3557105701) (lf 3557105701)) (node (lf 127008023060679) (lf 9371909855430677545006) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 1157540563961659428) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 9224443971639603740686) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 7305649324896429572116) (lf 90117)) (node (lf 99517413531813) (lf 9150404799263056248856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 9372026949020989390894) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925351) (lf 1157559255659610148) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3293523) (lf 1071946878650482724) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 7527055294175667142684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439695047) (lf 9371864826031473524794) (lf 122609439695047) (lf 122609439695047)) (node (lf 8855513644349823500462) (lf 1126034058066739316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 8043465042451602014224) (lf 9076897073632771997770) (lf 9346855575561)) (node (lf 1499191) (lf 9372062969021915398174) (lf 1499191) (lf 1499191)) (node (lf 14564368533) (lf 9372062998708729348180) (lf 14564368533) (lf 14564368533)) (node (lf 66528440393833) (lf 9224281838754483224584) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972865490711117960) (lf 6420178589958019465240) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341791) (lf 9372062974519473537064) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 141296640262156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140203773386943) (lf 9002956940865608237068) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 7748524305053594992660) (lf 4764803079)) (node (lf 126456052383878) (lf 9150485864056349065240) (lf 126456052383878) (lf 126456052383878)) (node (lf 1486237360290627659) (lf 7896134304032744914996) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584161833) (lf 1157559256062263338) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 7748542331546732412970) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 9371909845535072895004) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 9298239979323086733370) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 5460875831733246869512) (lf 16846315731) (lf 16846315731))) (node (node (lf 1728659) (lf 6420241635954756255760) (lf 1126034055449444456) (lf 1728659)) (node (lf 8120639529) (lf 7600869298665473605672) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 9298276037806919712880) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 6051171644292049518604) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698143883) (lf 6641584554839210524696) (lf 14698143883) (lf 14698143883)) (node (lf 17114325167) (lf 7600977387255553949740) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1157533965415399438) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 7453151216593801478158) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 1071938082557460500) (lf 22541666230281)) (node (lf 1342104577746755594) (lf 8043744270026546003992) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12249052440094493458444) (lf 7896044233139708969014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250155) (lf 1126008769299300422) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3375481) (lf 7748542346939895201862) (lf 1171471)) (node (lf 11879702673) (lf 7600833264370896437278) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 9371927884122838220872) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 666607518621007880) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 7600977371862391160848) (lf 117108525670547) (lf 117108525670547)) (node (lf 8254873643) (lf 7896044225443127574568) (lf 8254873643) (lf 8254873643)) (node (lf 5973286937) (lf 765700456466169864) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 9076464693983683182604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 7600833261072361553944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 9150395804158429397038) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157562552718147598) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 7453250295785603809294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 756688309946753158) (lf 3162443) (lf 891802893152731172) (lf 756688309946753158)) (node (lf 11068316686594672459788) (lf 7526983236581629083676) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679501) (lf 8855401025763917086774) (lf 1679501) (lf 1679501)) (node (lf 69826572574767) (lf 1098993768604794962) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113809185431687) (lf 3473789) (lf 9224444002425929318470) (lf 113809185431687)) (node (lf 64325524299813) (lf 9150404802561591132190) (lf 64325524299813) (lf 64325524299813)) (node (lf 981902380739747986) (lf 9371909873022863589454) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775538391) (lf 7748398197666958622728) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838725127) (lf 6346382606463792283672) (lf 5838725127) (lf 5838725127)) (node (lf 4094074909) (lf 7896134297435675148328) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 1157562552315494408) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 9076563773175485513740) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 9297942723055982067736) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8855364992568851546158) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 1107974028952256532) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178773) (lf 945833994053369870) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 8781388850795878055956) (lf 1204359)) (node (lf 12282355881) (lf 7600896311467144855576) (lf 12282355881) (lf 12282355881)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 958569) (lf 1157562554194542628) (lf 958569) (lf 958569))) (node (node (lf 13624500363) (lf 3490133) (lf 9076870031144286797860) (lf 13624500363)) (node (lf 34637770743823) (lf 7896026204447548293148) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439694991) (lf 9298086856935755857978) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 5239505895649074839560) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 6420169578360718196752) (lf 1098993765584797778) (lf 44531361882121)) (node (lf 974903) (lf 6641611585233067819048) (lf 974903) (lf 974903)) (node (lf 9003002018649834406036) (lf 9371927891819419615318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445145505848) (lf 9076743914961557405704) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671595667) (lf 7379409281792660979736) (lf 10671595667) (lf 10671595667)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 1157559254048997388) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 1098955282677825548) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 9076689878363098628116) (lf 9597689991)) (node (lf 10920724719606218129416) (lf 7896125281440327368728) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1486237360290619402) (lf 7896161325630509187124) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66528037642313) (lf 909835987185123398) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049483) (lf 3309935) (lf 945849387216158762) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 6346436652957855711262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965261) (lf 9371864833728054919240) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 7453124191697502322696) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29138736029701) (lf 9371720687753653223440) (lf 9224480056511715786868) (lf 29138736029701)) (node (lf 12416639129) (lf 9150395800859894513704) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 88519813898248) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1702429936633724986) (lf 7748272099076415275020) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 837756402579685514) (lf 7527028270378879615000) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 516129) (lf 8043735273822407524396) (lf 516129) (lf 516129)) (node (lf 14832738461) (lf 1157540562485264398) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 9002677718788222386190) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 9224443974938138624020) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 8855419023669752184856) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 8043681236124437119030) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772262573) (lf 111061479784522) (lf 15772262573) (lf 15772262573))) (node (node (lf 43432789811215) (lf 3473785) (lf 9076707920249398837318) (lf 43432789811215)) (node (lf 16174686381) (lf 8855220868584682405918) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 9372062992111659581512) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 9224038644374604775432) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117110136316053) (lf 9371873810140984098832) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845873339) (lf 9297996775047603634216) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 909815644542287880) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 7453223273088327909388) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12684861581) (lf 9297933715856727310360) (lf 12684861581) (lf 12684861581)) (node (lf 1515681) (lf 9150404811357684154414) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157518572655034388) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 9076563774274997141518) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3293515) (lf 9224263839749136498724) (lf 1138699)) (node (lf 103915460059301) (lf 8855148809891132719132) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104534087) (lf 9298140897932261146678) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740299874350) (lf 1126015366369067090) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113810124955787) (lf 3383707) (lf 945866979402203210) (lf 113810124955787)) (node (lf 134702591025317) (lf 7600959365160463040542) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 9150666037728258162766) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 7453376393276635529224) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047977422454790) (lf 6862891440528599253016) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 14832853203) (lf 666609719321985036) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634616894) (lf 8781541968785162420236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 7600869289869380583448) (lf 270353) (lf 270353)) (node (lf 12027664488512367419398) (lf 7896161322331974303790) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105567) (lf 1157518573728776228) (lf 2105567) (lf 2105567)) (node (lf 3162391) (lf 9224317870850037137422) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1409359877) (lf 3457321) (lf 7305676346494193844244) (lf 1409359877)) (node (lf 15503646889) (lf 9297996766251510611992) (lf 15503646889) (lf 15503646889)) (node (lf 14027399367) (lf 7896044232040197341236) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 1157536166317735978) (lf 16577847527) (lf 16577847527))) (node (node (lf 42332338626565) (lf 3318163) (lf 9224480012531250675748) (lf 42332338626565)) (node (lf 11879702699) (lf 9371846795140289593372) (lf 11879702699) (lf 11879702699)) (node (lf 131405532684431) (lf 9298113878533520130106) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 7305541231908302716936) (lf 16175194321) (lf 16175194321))) (node (node (lf 79724190736521) (lf 6346391609265000529936) (lf 9224444009022999085138) (lf 79724190736521)) (node (lf 135252682408119) (lf 7895990182247599030312) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003847) (lf 9372062999808240975958) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284664) (lf 1107960283043528712) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550643859) (lf 7895918115857467949080) (lf 12550643859) (lf 12550643859)) (node (lf 12819325111) (lf 9371765739143089799212) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 1157562552583929868) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 9076870017950147264524) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 8781559987581718446100) (lf 13355835527)) (node (lf 11879653513) (lf 8043708241229526974488) (lf 11879653513) (lf 11879653513)) (node (lf 129207314800843) (lf 8043744285419708792884) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958123) (lf 108862456528966) (lf 1958123) (lf 1958123))) (node (node (lf 112710479126669) (lf 3457393) (lf 9224317886243199926314) (lf 112710479126669)) (node (lf 3288703017) (lf 6862945487022662680606) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 7896161336625625464904) (lf 7583965201) (lf 7583965201)) (node (lf 8389566517) (lf 9002650693891923230728) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801122309) (lf 8855220860888101011472) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622837) (lf 7896026211044618059816) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 17247830049) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067229371) (lf 6051198665889813790732) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 981886983818330250) (lf 8043537104443686584344) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 466993) (lf 9371909854331165917228) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1157555955648282638) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 7453223274187839537166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3260743) (lf 7748398213060121411620) (lf 84122371432583)) (node (lf 1053937981860438154) (lf 9372026936926361485336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738507) (lf 9371846809433940754486) (lf 14832738507) (lf 14832738507)) (node (lf 16980222125) (lf 1098989370558283850) (lf 16980222125) (lf 16980222125))) (node (node (lf 81604190059559036492267526) (lf 3244411) (lf 9002956972751445442630) (lf 81604190059559036492267526)) (node (lf 3959873589) (lf 7600869293167915466782) (lf 3959873589) (lf 3959873589)) (node (lf 185823505596499) (lf 9372026965513663807564) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023543) (lf 7748371176069194350600) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 9150566924451595370512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16845856939) (lf 7822320299542938452008) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 88519813693448) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 9002749775282748817420) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1302559) (lf 6862972505321892069400) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 7600959373956556062766) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1157536164841340948) (lf 17114587343) (lf 17114587343)) (node (lf 3260687) (lf 891790798524825614) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2885804043) (lf 3457357) (lf 9002920925262728740900) (lf 2885804043)) (node (lf 11611234445) (lf 7379454319987958022172) (lf 11611234445) (lf 11611234445)) (node (lf 61029271330887) (lf 9372080996614564446262) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507191861423) (lf 141303619682408) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198828687) (lf 5829855753602429288464) (lf 9224317903835385970762) (lf 113811198828687)) (node (lf 134702859460757) (lf 7896161313535881281566) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632852) (lf 9372081009808703979598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 9002902895471056437256) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1677893641) (lf 7822122132363240767512) (lf 1677893641) (lf 1677893641)) (node (lf 16980091067) (lf 9150548923247225389096) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 765700456734605324) (lf 14967070931) (lf 14967070931)) (node (lf 140204578889951) (lf 7748542315054057996300) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319057) (lf 9297969744653746339864) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 8855401021365870575662) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 1157533966891794468) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 1125977980356329486) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 2483200005) (lf 3309867) (lf 8781415872393642328084) (lf 2483200005)) (node (lf 15503581319) (lf 7822320290746845429784) (lf 15503581319) (lf 15503581319)) (node (lf 14564270217) (lf 8043681235024925491252) (lf 14564270217) (lf 14564270217)) (node (lf 2023655) (lf 141298653528106) (lf 2023655) (lf 2023655))) (node (node (lf 42333143932933) (lf 3473761) (lf 8781541985277836836906) (lf 42333143932933)) (node (lf 12819226795) (lf 7896161312436369653788) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297806) (lf 9371909862027747311674) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 8781280757807751200776) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850312) (lf 7600770206279531741200) (lf 1099009158747635816) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 9297942731852075089960) (lf 8120639543) (lf 8120639543)) (node (lf 7986667591) (lf 9372026973210245202010) (lf 7986667591) (lf 7986667591)) (node (lf 2056315) (lf 9224443968341068857352) (lf 2056315) (lf 2056315))) (node (node (lf 14698373277) (lf 9297870665461944008728) (lf 14698373277) (lf 14698373277)) (node (lf 12819292335) (lf 7896107278036934131756) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1157515273717448718) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 9224479999337111142412) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13745036271621) (lf 3506485) (lf 945837292588253204) (lf 13745036271621)) (node (lf 828759099802157192) (lf 7896161310237346398232) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1053962173263995018) (lf 9371927873127721943092) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846282987) (lf 1098987171535028294) (lf 16846282987) (lf 16846282987))) (node (node (lf 918820095555379338) (lf 3211639) (lf 1125993373519118378) (lf 918820095555379338)) (node (lf 7583703081) (lf 7895963155152276619294) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 9371909869724328706120) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320661) (lf 6272559592575707807752) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645553156100) (lf 7896026197850478526480) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1531963) (lf 9371765736944066543656) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 725157614459142152) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 7748299120674179547148) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10478020867438799912972) (lf 9371702677753190219800) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564849) (lf 9372080991117006307372) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1157559254183215118) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111943) (lf 3424585) (lf 9076563786369625047076) (lf 110512261111943)) (node (lf 26941055131661) (lf 6346391615862070296604) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432077) (lf 9371873831031705026614) (lf 14027432077) (lf 14027432077)) (node (lf 138554170245292) (lf 1157562556744679498) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 96216999387275) (lf 3375485) (lf 1098987168515031110) (lf 96216999387275)) (node (lf 1482805) (lf 7600878300367170224158) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 8043744299713359953998) (lf 120410819158163) (lf 120410819158163)) (node (lf 69826975031351) (lf 9076536749378697986056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725145) (lf 9372062961325334003728) (lf 5838725145) (lf 5838725145)) (node (lf 4094124077) (lf 9298059825442386935848) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 1157559253780561928) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 7453250294686092181516) (lf 16980598973) (lf 16980598973))) (node (node (lf 12819095695) (lf 7822203197156533583896) (lf 12819095695) (lf 12819095695)) (node (lf 14228750536) (lf 9150485876150976970798) (lf 14228750536) (lf 14228750536)) (node (lf 778329) (lf 1071945231933227028) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 7748542316153569624078) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155211) (lf 3162451) (lf 8781596025174830497828) (lf 1155211)) (node (lf 103915460010125) (lf 7600833263271384809500) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 8855337977568157040698) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 1157559260625666158) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842271574581174410) (lf 6862873421732043227152) (lf 1126010965705162826) (lf 7600842271574581174410)) (node (lf 1098981675520925844) (lf 9150548917749667250206) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785941) (lf 9371909876321398472788) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372063017957968232630) (lf 909801898499457032) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5972893705) (lf 9150287705672744402968) (lf 5972893705) (lf 5972893705)) (node (lf 12684992669) (lf 9371927866530652176424) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 909815644810723340) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578693311) (lf 9076707888363561631756) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3557138469) (lf 7600878297068635340824) (lf 3557138469) (lf 3557138469)) (node (lf 118210990497927) (lf 9150566940944269787182) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 90170758856740) (lf 1777825) (lf 1777825)) (node (lf 3473689) (lf 9076897040647423164430) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 7453223277486374420500) (lf 90119)) (node (lf 11544101029) (lf 9297978751853001097240) (lf 11544101029) (lf 11544101029)) (node (lf 1035945575865442438) (lf 9298276001523035996206) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1990887) (lf 1107975679092113444) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3342675) (lf 1107975676206317604) (lf 13624270987)) (node (lf 1433647) (lf 7600842270470639566876) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 7896134307331279798330) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762365821102) (lf 1157562559563251828) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 26939175854089) (lf 8855121781696298680336) (lf 9224471026222716846154) (lf 26939175854089)) (node (lf 466999) (lf 9372080983420424912926) (lf 466999) (lf 466999)) (node (lf 16443482325) (lf 9372081013107238862932) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077785) (lf 945830695518486536) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 972878685320454292) (lf 6641539518842936737816) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8523341883) (lf 9372080988917983051816) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1071945231396356108) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 9076743917160580661260) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3506477) (lf 891794097059708948) (lf 122887)) (node (lf 126456052433030) (lf 9298059816646293913624) (lf 126456052433030) (lf 126456052433030)) (node (lf 12175256455500821782538) (lf 8855364995867386429492) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121032777) (lf 1107978977626996778) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136196747268) (lf 3211631) (lf 909820590197129258) (lf 81000834017453136196747268)) (node (lf 12819226767) (lf 9372026939125384740892) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 9372026955618059157562) (lf 7583965263) (lf 7583965263)) (node (lf 1126035163149394130) (lf 6051171642093026263048) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1220629) (lf 7600833256674315042832) (lf 1126035154961088616) (lf 1220629)) (node (lf 8120639513) (lf 7822230227550390878248) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 9372063014101892137072) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936701104218) (lf 6272532573176966791180) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14698373279) (lf 6715371531134182948888) (lf 14698373279) (lf 14698373279)) (node (lf 17114325151) (lf 8855364991469339918380) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 909815644944941070) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 7748299121773691174926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3440961) (lf 1098959680724336660) (lf 40133852274697)) (node (lf 1342104577880973322) (lf 9150548914451132366872) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1495245659191222284) (lf 9371783759039157452854) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 15772246187) (lf 1157562556476244038) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204107) (lf 3408249) (lf 909835983359918150) (lf 17043571204107)) (node (lf 16174686383) (lf 9297933719155262193694) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 9298239987019668127816) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 8781316786604770230280) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283283) (lf 7896125277042280857616) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751533025091626) (lf 8043618178033072422952) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901657) (lf 1157518571849728008) (lf 8120901657) (lf 8120901657)) (node (lf 9372076526007534436538) (lf 9224038646573628030988) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10537312397) (lf 7895981166252251250712) (lf 10537312397) (lf 10537312397)) (node (lf 1548449) (lf 9297969756748374245422) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 738678859507204116) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 7748398200965493506062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900803498022609030) (lf 3195211) (lf 8781541981979301953572) (lf 900803498022609030)) (node (lf 97318390292645) (lf 7600770212876601507868) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9150548930943806783542) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 1157559258746617938) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938927759) (lf 3506557) (lf 9076897071433748742214) (lf 96217938927759)) (node (lf 64324987297813) (lf 9297978755151535980574) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 8855419053356566134862) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775538359) (lf 765686710423339016) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838921759) (lf 6420169582758764707864) (lf 5838921759) (lf 5838921759)) (node (lf 8389107765) (lf 8855364989270316662824) (lf 8389107765) (lf 8389107765)) (node (lf 12765570287955625001034) (lf 725157614727577612) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 69827243729007) (lf 7453376395475658784780) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 9371729699350954491928) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 9150512897748741242926) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 1157560354097512468) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 8781596013080202592270) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 9002749779680795328532) (lf 1204363)) (node (lf 11745435783) (lf 7896044216647034552344) (lf 11745435783) (lf 11745435783)) (node (lf 12101532535098593321030) (lf 7600878312461798129716) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 860197) (lf 891806195512819754) (lf 860197) (lf 860197))) (node (node (lf 1155085) (lf 3539285) (lf 9224443983734231646244) (lf 1155085)) (node (lf 61027123585067) (lf 9371765730346996776988) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 9371873833230728282170) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323012656) (lf 5460866824533992112136) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072140) (lf 7600761199080276983824) (lf 1108000964973756498) (lf 82209907429036952849072140)) (node (lf 7986470967) (lf 6715398561528040243240) (lf 7986470967) (lf 7986470967)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 9224317867551502254088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10671595659) (lf 7526983234382605828120) (lf 10671595659) (lf 10671595659)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1107974028415385612) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 1107962482066784268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122439) (lf 3227955) (lf 9224263830953043476500) (lf 1122439)) (node (lf 11879653541) (lf 9371864807339775852568) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 8043735278220454035508) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 1157536168196784198) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093899) (lf 3375473) (lf 8781596028473365381162) (lf 112710479093899)) (node (lf 3288719405) (lf 6420223629252828135454) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 8855365006862502707272) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 7748272096877392019464) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46730922074117) (lf 7379481334988652527632) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 88520082333708) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204713140467) (lf 639588119879991308) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 981871590655541386) (lf 7600815246673852039192) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 499769) (lf 9298113870836938735660) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 88520216346638) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 9076464695083194810382) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 9224470996535902896148) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 9150566928849641881624) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738507) (lf 8855337975369133785142) (lf 14832738507) (lf 14832738507)) (node (lf 16980517069) (lf 141300801011786) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863553039) (lf 3506553) (lf 9224281872839343685702) (lf 43433863553039)) (node (lf 11879653521) (lf 9297942726354516951070) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 9372081006510169096264) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 6272631650169745866760) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 117110136348821) (lf 7896161305839299887120) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325099) (lf 9371783751342576058408) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 1157536164036034568) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619420) (lf 7748371178268217606156) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345229) (lf 9371720692151699734552) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 7600896323561772761134) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 891801246838079508) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 9224137726864941989902) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006739467) (lf 3342667) (lf 7748542328248197529636) (lf 1006739467)) (node (lf 95119232770189) (lf 9150296715071022415900) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 9150666024534118629430) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735783) (lf 1157562557281550418) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198697611) (lf 3473791) (lf 8781596046065551425610) (lf 113811198697611)) (node (lf 134702591025301) (lf 7600977379558972555294) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 9298239990318203011150) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 7748524298456525225992) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1252047979033067526) (lf 7379400274593406222360) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 12685107381) (lf 9371900844932887904296) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 1157506477490077708) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186097745982) (lf 9002902897670079692812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319071) (lf 7896017195049270280216) (lf 1319071) (lf 1319071)) (node (lf 1468216364308684806) (lf 8043735274921919152174) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1826977) (lf 891802890870751265) (lf 1826977) (lf 1826977)) (node (lf 3211543) (lf 1071934784022577166) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 7453250299084138692628) (lf 2483101701)) (node (lf 15503532167) (lf 9371783742546483036184) (lf 15503532167) (lf 15503532167)) (node (lf 14564270279) (lf 9297996781644673400884) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 945849391041364010) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3375457) (lf 7453376411968333201450) (lf 24740957921293)) (node (lf 97318524510351) (lf 7600977378459460927516) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 8043744288718243676218) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194289) (lf 7453115184498247565320) (lf 16175194289) (lf 16175194289))) (node (node (lf 6493974569610265067656) (lf 6641539514444890226704) (lf 9076897078030818508882) (lf 6493974569610265067656)) (node (lf 1515577) (lf 8043564134837543878696) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 9372081014206750490710) (lf 5839151175) (lf 5839151175)) (node (lf 1121531563521802424) (lf 1125974681821446152) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698127507) (lf 8043492068447412797464) (lf 14698127507) (lf 14698127507)) (node (lf 12819325103) (lf 7379535393577343860780) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 725160913396727822) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 9224443970540092112908) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1630343) (lf 3391797) (lf 9002920916466635718676) (lf 1630343)) (node (lf 12416524425) (lf 9150512885654113337368) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173398221003) (lf 9298122882434240004148) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2056427) (lf 141300532576326) (lf 2056427) (lf 2056427))) (node (node (lf 112711552868493) (lf 3482023) (lf 1071950177185366058) (lf 112711552868493)) (node (lf 3288702993) (lf 7379454321087469649950) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 8043744296414825070664) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9076437670186895654920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182836931263069331460) (lf 9371729694952907980816) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416524441) (lf 8043600163634562908200) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 141303619682337) (lf 1777753) (lf 1777753)) (node (lf 140204578857179) (lf 6272559594774731063308) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 981886983952547978) (lf 8855193843688383250456) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 96718788214909369626001440) (lf 9298140892434703007788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1098956382188871694) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 7748371179367729233934) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 765702103586127908) (lf 110510650499207)) (node (lf 1053944578930204810) (lf 9372062965723380514840) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793849485) (lf 9371864823832450269238) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573144268) (lf 1157559258209747018) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 81605370651179753903570950) (lf 3277179) (lf 9076743949046417866822) (lf 81605370651179753903570950)) (node (lf 20535754804) (lf 7822230222052832739358) (lf 20535754804) (lf 20535754804)) (node (lf 120410953392339) (lf 9372062994310682837068) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511255) (lf 738665112659066888) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 954862087519248530) (lf 9298140877041540218896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004373065261226) (lf 7896107275837910876200) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885001) (lf 141296371826696) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 9076536751577721241612) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 4228112399) (lf 7379481339386699038744) (lf 4228112399) (lf 4228112399)) (node (lf 9445588753034933305504) (lf 7822320302841473335342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 945844442366623764) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 9002902898769591320590) (lf 3293455) (lf 3293455)))) (node (node (node (lf 5033287691) (lf 3490125) (lf 9076707901557701165092) (lf 5033287691)) (node (lf 97318390243469) (lf 7600815248872875294748) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 7822320309438543102010) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407411798191) (lf 135250735710312) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6420178585566483398790) (lf 6346364587667236257808) (lf 1071967769371410506) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 8043735266125826129950) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262711230484) (lf 8043744303011894837332) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310192311) (lf 9076689871766028861448) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825410069) (lf 7895909108658213191704) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 9371909852132142661672) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 1157518572118163468) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889919) (lf 909804097522712588) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351717) (lf 6863008534118911098904) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 9150548926545760272430) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 909817295487451172) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 9003083042754686468110) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1105927) (lf 3326251) (lf 9002776801278559600660) (lf 1105927)) (node (lf 100067236446342) (lf 7896107267041817853976) (lf 100067236446342) (lf 100067236446342)) (node (lf 972891882211819656) (lf 9298059832039456702516) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892551) (lf 1071950180607967274) (lf 1892551) (lf 1892551))) (node (node (lf 42334217805837) (lf 3490145) (lf 9002902914162754109482) (lf 42334217805837)) (node (lf 11745452175) (lf 8043735265026314502172) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092566125265038) (lf 8855419042361449857082) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 9002641686692668473352) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252833928) (lf 7895918111459421437968) (lf 1108016358136594536) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 9371729708147047514152) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 9298276025712291807322) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 9076897037348888281096) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12550660243) (lf 9371657641756916432920) (lf 12550660243) (lf 12550660243)) (node (lf 12819292319) (lf 9150485875051465343020) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 765700456868823054) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 6051198666989325418510) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541129293829) (lf 3506491) (lf 9002956945263654748180) (lf 22541129293829)) (node (lf 1400875) (lf 8043735262827291246616) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 9150666023434607001652) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943819) (lf 1157559257941311558) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401546) (lf 3252619) (lf 9076897056040585953322) (lf 918828891648401546)) (node (lf 7583703057) (lf 8043537107742221467678) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 8855419050058031251528) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 7305577260705321746440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516071190675) (lf 9371765723749927010320) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124075) (lf 7379535391378320605224) (lf 4094124075) (lf 4094124075)) (node (lf 8120901717) (lf 1157503178686709768) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134042) (lf 666609717644263436) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10478164982626875768844) (lf 6420241640352802766872) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564833) (lf 7600869301964008489006) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 1107974028549603342) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 9076536752677232869390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3457353) (lf 9224137738959569895460) (lf 110511187435657)) (node (lf 24741897609229) (lf 6420178592157042720796) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 7896161326730020814902) (lf 14027432077) (lf 14027432077)) (node (lf 138554572898476) (lf 141301337882706) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113809185431691) (lf 3391869) (lf 1107994367903989830) (lf 113809185431691)) (node (lf 3557072917) (lf 7822239229252087496734) (lf 3557072917) (lf 3557072917)) (node (lf 133605361377491) (lf 8855401038958056620110) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 9224110701968642834440) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 5838675975) (lf 9372080975723843518480) (lf 5838675975) (lf 5838675975)) (node (lf 4094124061) (lf 9371846801737359360040) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 1107974028146950152) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549853) (lf 7748398199865981878284) (lf 16980549853) (lf 16980549853))) (node (node (lf 14966579343) (lf 7895990173451506008088) (lf 14966579343) (lf 14966579343)) (node (lf 1671368) (lf 9371846805035894243374) (lf 1671368) (lf 1671368)) (node (lf 778321) (lf 1157555956050935828) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 909805197034340366) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11476770955) (lf 3195219) (lf 9002956954059747770404) (lf 11476770955)) (node (lf 12684992677) (lf 7895981168451274506268) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 9150485882748046737466) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 1157560360137310318) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600842271574581174406) (lf 7526956208386795044880) (lf 9003083075740035301450) (lf 7600842271574581174406)) (node (lf 1098979476296204436) (lf 9298122870339612098590) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16443416787) (lf 9298140914424935563348) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 8781559980984648679432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107194376) (lf 9371648634557661675544) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 9298239969427482083368) (lf 16980091053) (lf 16980091053)) (node (lf 14698569931) (lf 945844441829752844) (lf 14698569931) (lf 14698569931)) (node (lf 140204310388959) (lf 9224281840953506480140) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3020201989) (lf 7822239225953552613400) (lf 3020201989) (lf 3020201989)) (node (lf 1035945575865450695) (lf 9298140893534214635566) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105553) (lf 141298250874916) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 9224470993237368012814) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 141837671120900) (lf 3473693) (lf 7748371182666264117268) (lf 141837671120900)) (node (lf 12080971941) (lf 9371765728147973521432) (lf 12080971941) (lf 12080971941)) (node (lf 1646665) (lf 9372062977818008420398) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1157560355171254308) (lf 1990891) (lf 1990891))) (node (node (lf 1400971) (lf 3391829) (lf 1125990074984235044) (lf 1400971)) (node (lf 26941189349391) (lf 9297969746852769595420) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 8043708259921224646714) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762097385646) (lf 1126035157578367094) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 44531361898505) (lf 9371630615761105649680) (lf 9224480033421971603530) (lf 44531361898505)) (node (lf 7986421815) (lf 7379472340983537303592) (lf 7986421815) (lf 7986421815)) (node (lf 14832803989) (lf 9150566962934502342742) (lf 14832803989) (lf 14832803989)) (node (lf 113643749955258445950943288) (lf 8781596009781667708936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320454280) (lf 6715326495137909162008) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 1157555955514064908) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 9224317869750525509644) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 8781541973183208931348) (lf 4764852231)) (node (lf 1384489) (lf 9371846792941266337816) (lf 1384489) (lf 1384489)) (node (lf 1486230763086635018) (lf 9298086853637220974644) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8121032745) (lf 1157560355573907498) (lf 8121032745) (lf 8121032745))) (node (node (lf 95117487743115) (lf 3244399) (lf 9002920928561263624234) (lf 95117487743115)) (node (lf 16040583343) (lf 9372062967922403770396) (lf 16040583343) (lf 16040583343)) (node (lf 5436465169) (lf 9298276008120105762874) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 6272532570977943535624) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 7895981161854204739600) (lf 9076897093423981297774) (lf 29139004497941)) (node (lf 12416639157) (lf 7896017203845363302440) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 9372081028500401651824) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936701104186) (lf 7305550241306580729868) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14698373267) (lf 6862945483724127797272) (lf 14698373267) (lf 14698373267)) (node (lf 9371806279240076607646) (lf 9371873825534146887724) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 1157536164438687758) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 666610817155891214) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926016521) (lf 3473729) (lf 1107966880113295380) (lf 40134926016521)) (node (lf 102816082665643) (lf 9298122867041077215256) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432139) (lf 7822320307239519846454) (lf 14027432139) (lf 14027432139)) (node (lf 16980517099) (lf 945866983227408458) (lf 16980517099) (lf 16980517099))) (node (node (lf 25839664226315) (lf 3424633) (lf 8781560015069509140550) (lf 25839664226315)) (node (lf 11879686313) (lf 7379481342685233922078) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 9372026963314640552008) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 9002677715489687502856) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516339658901) (lf 9371864802941729341456) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107371) (lf 8855274917277769089064) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 891801246032773128) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 6272631652368769122316) (lf 2072701) (lf 2072701))) (node (node (lf 12684861589) (lf 8043555118842196099096) (lf 12684861589) (lf 12684861589)) (node (lf 2105533) (lf 7600878309163263246382) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1157515274120101908) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 765690008958222350) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294115631238) (lf 3244363) (lf 9002902910864219226148) (lf 900812294115631238)) (node (lf 97318390292621) (lf 7895918118056491204636) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139655) (lf 9298122883533751631926) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 1108000967859552338) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124972175) (lf 3539325) (lf 9224471024023693590598) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 9371765731446508404766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970819895442) (lf 9298140911126400680014) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672231) (lf 9002776794681489833992) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838921735) (lf 6641530511643681980440) (lf 5838921735) (lf 5838921735)) (node (lf 4094009373) (lf 9150512894450206359592) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185298) (lf 1157503178955145228) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69826975227999) (lf 7748524300655548481548) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270365) (lf 6715425574329711493144) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 9298086850338686091310) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827033) (lf 1125988427461771284) (lf 1827033) (lf 1827033)) (node (lf 3277077) (lf 9002956941965119864846) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9799024774) (lf 3178789) (lf 9076536755975767752724) (lf 9799024774)) (node (lf 15503581353) (lf 8043618169236979400728) (lf 15503581353) (lf 15503581353)) (node (lf 99135754527527676485877768) (lf 7896026217641687826484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 958501) (lf 1157533967294447658) (lf 958501) (lf 958501))) (node (node (lf 15944059559947) (lf 3359067) (lf 9076897052742051069988) (lf 15944059559947)) (node (lf 61026049810447) (lf 7379535384781250838556) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491847) (lf 7896161328929044070458) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 6051162634893771505672) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 7895909104260166680592) (lf 1126015363751673938) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 7379481348182792060968) (lf 16577405111) (lf 16577405111)) (node (lf 5973401683) (lf 9372026971011221946454) (lf 5973401683) (lf 5973401683)) (node (lf 136905775554777) (lf 1071931485487693832) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550660253) (lf 7600770210677578252312) (lf 12550660253) (lf 12550660253)) (node (lf 8523341871) (lf 8043591158634331406380) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1157560353560641548) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1125976880844701708) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 7748542319452104507412) (lf 13355786375)) (node (lf 12416524453) (lf 7822347312344609701912) (lf 12416524453) (lf 12416524453)) (node (lf 129207314784459) (lf 9298113875234985246772) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 945864784204152902) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835723) (lf 3408241) (lf 9002956957358282653738) (lf 112711552835723)) (node (lf 3288719377) (lf 6641584558137745408030) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 9150512912042392404040) (lf 7583965257) (lf 7583965257)) (node (lf 8121131061) (lf 639585920856735752) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801155093) (lf 7527055287578597376016) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 7600878305864728363048) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 88520216551438) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204713140411) (lf 9002650696090946486284) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 981886983952629906) (lf 7822176175558769311768) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 499761) (lf 9371900847131911159852) (lf 499761) (lf 499761)) (node (lf 9298154428528259072156) (lf 141296774479886) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3318163) (lf 6272631653468280750094) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 7305676355290286866468) (lf 79791760605864921497911300)) (node (lf 837765199746654346) (lf 9298140881439586730008) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679563) (lf 9150485880549023481910) (lf 1679563) (lf 1679563)) (node (lf 16980517037) (lf 1071967772794011722) (lf 16980517037) (lf 16980517037))) (node (node (lf 43432789794827) (lf 3187075) (lf 945864780378947654) (lf 43432789794827)) (node (lf 16174686377) (lf 9371729702649489375262) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 7896161338824648720460) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135041812513849524) (lf 7305649318299359805448) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 810733705035423890) (lf 8855401004873196158992) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 138001528610987) (lf 7527172394363048755240) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 945844441561317384) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 738667311682322444) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14832607389) (lf 6641611576436974796824) (lf 14832607389) (lf 14832607389)) (node (lf 1450145) (lf 8855274920576303972398) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1157533965818052628) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 7453376396575170412558) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2885787659) (lf 3375437) (lf 909817291662245924) (lf 2885787659)) (node (lf 11611234469) (lf 9297870667660967264284) (lf 11611234469) (lf 11611234469)) (node (lf 43435743043599) (lf 9372026953419035902006) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735759) (lf 130852689133672) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96217938911367) (lf 3539327) (lf 9002956974950468698186) (lf 96217938911367)) (node (lf 103915996881045) (lf 7896125284738862252062) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262711230546) (lf 9372026966613175435342) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310421687) (lf 891787499989942280) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1252047979033116678) (lf 7526974227183351070744) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 12685107373) (lf 8043744278822639026216) (lf 12685107373) (lf 12685107373)) (node (lf 14832853195) (lf 738678858970333196) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711701987074490430) (lf 9076689873965052117004) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319069) (lf 8043591147639215128600) (lf 1319069) (lf 1319069)) (node (lf 1468220762355195910) (lf 9298113871936450363438) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1810649) (lf 891802896977936420) (lf 1810649) (lf 1810649)) (node (lf 3227927) (lf 1098956382189453326) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1409392645) (lf 3244331) (lf 7748398204264028389396) (lf 1409392645)) (node (lf 12282355847) (lf 7527172385566955733016) (lf 12282355847) (lf 12282355847)) (node (lf 13490512009) (lf 7822320306140008218676) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 1157540564364312618) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 3408225) (lf 7748524317148222898218) (lf 42333143965709)) (node (lf 11879702671) (lf 9371864809538799108124) (lf 11879702671) (lf 11879702671)) (node (lf 8191291231262545068174) (lf 9150548933142830039098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731607728) (lf 7748263089678137262088) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674566190327676371080) (lf 7379409277394614468624) (lf 9224471030620763357266) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 8855220874082240544808) (lf 3825655861) (lf 3825655861)) (node (lf 7986667603) (lf 9150666044325327929434) (lf 7986667603) (lf 7986667603)) (node (lf 1153058410315055288) (lf 9003083039456151584776) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550643851) (lf 8855148807692109463576) (lf 12550643851) (lf 12550643851)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1157506477624295438) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 9076897039547911536652) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1122313) (lf 3424565) (lf 9076707892761608142868) (lf 1122313)) (node (lf 97318121808009) (lf 9298086838244058185752) (lf 97318121808009) (lf 97318121808009)) (node (lf 981897982156300426) (lf 9371909858729212428340) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1925323) (lf 1071965573770756166) (lf 1925323) (lf 1925323))) (node (node (lf 112711552966797) (lf 3506545) (lf 1098971775352242218) (lf 112711552966797)) (node (lf 7583703085) (lf 7600815249972386922526) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 8855401035659521736776) (lf 14027448521) (lf 14027448521)) (node (lf 7852433461) (lf 9224011622776840503304) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981046451145187332) (lf 8043591143241168617488) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622825) (lf 8855256902879259574312) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 725156514947497992) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857147) (lf 7305577262904345001996) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1286173) (lf 9150341748868272947224) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9372026947921477763116) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1098966829294845966) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 738668411193950222) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 8781415881189735350308) (lf 92919001325703)) (node (lf 1053944579064422538) (lf 9372080980121890029592) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13758980237) (lf 7896134305132256542774) (lf 13758980237) (lf 13758980237)) (node (lf 138554573144236) (lf 1107996569813041226) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 81605370723237347941498886) (lf 3309947) (lf 9224317901636362715206) (lf 81605370723237347941498886)) (node (lf 20535787572) (lf 7896017198347805163550) (lf 20535787572) (lf 20535787572)) (node (lf 118211795902611) (lf 9372081008709192351820) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511223) (lf 8781388844198808289288) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 954862087519273109) (lf 9371927853336512643088) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 8043681228427855724584) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1157555955245629448) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 9224110704167666089996) (lf 16980599029) (lf 16980599029))) (node (node (lf 6375596047) (lf 7527055291976643887128) (lf 6375596047) (lf 6375596047)) (node (lf 14295867593) (lf 7896107279136445759534) (lf 14295867593) (lf 14295867593)) (node (lf 17114587295) (lf 1157540562887917588) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 9076689875064563744782) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033517067) (lf 3359055) (lf 9224281854147646013476) (lf 5033517067)) (node (lf 11879686309) (lf 9371702679952213475356) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 7896107285733515526202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 141303753916520) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600770206283894702214) (lf 6420151563962208682000) (lf 1098989367538286666) (lf 7600770206283894702214)) (node (lf 846777897163456660) (lf 8043744273325080887326) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368595) (lf 9150548947436481200212) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363734) (lf 9224263824355973709832) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5972893717) (lf 8043483061248158040088) (lf 5972893717) (lf 5972893717)) (node (lf 12685058205) (lf 9150566937645734903848) (lf 12685058205) (lf 12685058205)) (node (lf 14967070923) (lf 891801246301208588) (lf 14967070923) (lf 14967070923)) (node (lf 140204578824415) (lf 8781559983183671934988) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3020234789) (lf 7379517368183718068248) (lf 3020234789) (lf 3020234789)) (node (lf 113812943986823) (lf 9298122879135705120814) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 1157536165915082788) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 9076870019049658892302) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1006706695) (lf 3391789) (lf 9076563777573532024852) (lf 1006706695)) (node (lf 126456052433064) (lf 8043681219631762702360) (lf 126456052433064) (lf 126456052433064)) (node (lf 1663051) (lf 9371846808334429126708) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1157555957527330858) (lf 8121098345) (lf 8121098345))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 9076689890457726533674) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 8043744272225569259548) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 9150566947541339553850) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846348531) (lf 9076428662987640897544) (lf 16846348531) (lf 16846348531))) (node (node (lf 1220755) (lf 8043492064049366286352) (lf 1126030756914511976) (lf 1220755)) (node (lf 8120639541) (lf 6715425583125804515368) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 9372063002007264231514) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 9224470989938833129480) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14698143891) (lf 6346436649659320827928) (lf 14698143891) (lf 14698143891)) (node (lf 17114325175) (lf 9298059827641410191404) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1157518572252381198) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 6272559595874242691086) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 9076743921558627172372) (lf 40133315338245)) (node (lf 32438747504683) (lf 9298113859841822457880) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1107994370789785670) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707914) (lf 3277175) (lf 9224471008630530801706) (lf 918828892453707914)) (node (lf 11879702701) (lf 9150341752166807830558) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 9150566955237920948296) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 7453151213295266594824) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235091) (lf 7600959357463881646096) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341803) (lf 7600896320263237877800) (lf 4228341803) (lf 4228341803)) (node (lf 5973385241) (lf 725160912994074632) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134010) (lf 8781316788803793485836) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10478164998020239958036) (lf 7379472332187444281368) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105535) (lf 7896017207143898185774) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 1157560353694859278) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 9224110705267177717774) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 7453376408669798318116) (lf 110512261177481)) (node (lf 33538124898317) (lf 6641539521041959993372) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810637) (lf 9371900852629469298742) (lf 1810637) (lf 1810637)) (node (lf 1957999) (lf 1071972170840522834) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 3416479) (lf 1126008766681907270) (lf 87420906365063)) (node (lf 7852171301) (lf 7896026205547059920926) (lf 7852171301) (lf 7852171301)) (node (lf 120410953375891) (lf 9150548944137946316878) (lf 120410953375891) (lf 120410953375891)) (node (lf 1684415537855774774) (lf 7305676339897124077576) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5838921753) (lf 5829873772398985314328) (lf 5838921753) (lf 5838921753)) (node (lf 8389107771) (lf 9371864816135868874792) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905995) (lf 1157560353292206088) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980549821) (lf 765688909446594572) (lf 16980549821) (lf 16980549821))) (node (node (lf 14966841503) (lf 8043564126041450856472) (lf 14966841503) (lf 14966841503)) (node (lf 1736904) (lf 7896134300734210031662) (lf 1736904) (lf 1736904)) (node (lf 761945) (lf 1098966829697499156) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 9002920913168100835342) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624254603) (lf 3227987) (lf 9076743930354720194596) (lf 13624254603)) (node (lf 11611185293) (lf 9371720694350722990108) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967751) (lf 9298059835337991585850) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017742) (lf 1157562559160598638) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600842271574514024582) (lf 7600743184681767469072) (lf 9076870052035007725642) (lf 7600842271574514024582)) (node (lf 1098981675319459988) (lf 9371909846634584522782) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14295916693) (lf 9371927890719907987540) (lf 14295916693) (lf 14295916693)) (node (lf 9372063017957162926262) (lf 9002920909869565952008) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119307280490633) (lf 6198817661073102192664) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091037) (lf 9372026945722454507560) (lf 16980091037) (lf 16980091037)) (node (lf 16846119123) (lf 1157540562351046668) (lf 16846119123) (lf 16846119123)) (node (lf 140204310388927) (lf 945832894541742092) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3557072901) (lf 7896026202248525037592) (lf 3557072901) (lf 3557072901)) (node (lf 963883583378350214) (lf 9371927869829187059758) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1712289) (lf 1157555957124677668) (lf 1712289) (lf 1712289)) (node (lf 3522841) (lf 9224480000436622770190) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p41460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7842eb85d10b9617ac2f285b103d6311c4d18961137626cc4d8836303761e3c2c6880110062a043df87b5135e223c44b850f0ace1c6c391871d134e26e41b98c4b8d861d82623c0c303da07842ea85d10b9617ac2f485e702022c945a0800b17362f569178b9d84162d0a5cdc41d23621c5a5a1c9f713d20b4c5044b41829e06cc03d92111e662ca6163827d07a92c960f6819d03422a24163836f07a92a2605c9210900b07b40e9803f007a041408381eb0186004c0088015006e201418a83b907920cc419a832b067207842f385e90b9617442ea85d70306047c5ea8a89031e05245928b2905a62cd45998a8116612ca65a18b4515022d02592cb29164a2a045934a89807a2f5401f803b020a07ac061801300222a2460b81b306762e745908a7306c62e6c0dd4c178012021c155861704452f563c7879317052e7601b92249737000440187b510860ed4184816905b22e668b287ec972b1edc4634a91837a2a3e2f1880311be225a544c1eb15122a3c1b181bb10061ed442183b506122cec1c78b0c951f29d40668a7095132c2c0668b22900b07b40c091cf0a6a179c2a985570ab215340f0811f072e0e741d083a5100a06440a38a89151e2a443c7879319952a465488587249630641698c489523306c1698c4a951f305c1698c46951331f43c98c7518ee31e4540c587249520161c08805167a2d645968a7306ba1e4c18d8a79a3de06ea402c15507760e044028a8115122a4c5488a8f0f1e0c6c11d820314f20d6c11f83b504c2210c46f881e900b0eec5ca81bb1006201440387b50f6e1ee444b8889104608ec1018b990b2613c41318b9b173a1e4c2874b99973231d45ea823f04c12e561db83ad06ba0d9c63a8c7718fa2e542c9921f04061a9c17c52538b0a16842d389951322492e2d9924aa4a30f5c05e430d8f260b9c41a87b5108623141da830d0e11493e25e924d88a2125a412c8251319492e29b84cb0bc613c4924c89711be221a44ec7bb113a178a923c39513120e6c1698986a48b12dc1fb841c904b163c41252438bce125a410c7990f36266c4cc859106d21aac29e84f504c622244648820a483483491fc0b707c148f61bd8209047521d62ca882584c61114412889f10e948ee1da91ad2473210491bc8eb11d148d646887eca4671e343cb87990f3626744cd8999071e48c61b2831f24431ab4910522f93aa033450c522d8dae1b6c522522b91be20d2914c9e5019a28e2913c9d1019a27ea912c00f244700d420e4971939e03344f5496592ca03344b8522185ce0ed441a88df1085487e3c984f5110e1ed444b88c50bc61464384521d8aaa1c5a90dc31f2355486631a865aa42f142417c521593020d9c1eb898d0b2e070c40387b91046098a909c6350cb148460a7920f84123cca906c2c706ea080c905cd711ade0f52904c2c706ea080c1414e099c12382c1ea520783e2473c2fc83d4a40b080c11d5203919220da900c69f0c1147fe3218608a3fb080c1ba82f8a3f7187430451f986ea47de16383d4a3eb07c40c051f38c6a18228f8ca0b019a274a559cab3066a26228f7c809076a1eec42451ed8c2e0a9c3bc8688a3d726e48e88b5aa3d31de434051e7806a003a8f2c2e923c708bc10351e1829e475c0aa51df958e47444c151dd89a646068c087eca3b722a440c51d9887e10a28ebc553239d372e6e48dcb07a947560019149884e452412151d38c2e087a8e8c1f10aae061a8e7c1f1030d4736001800101b2109c3e7c7cf11a221928e5d17f10fd472644988d6a38f460c26951c58c2a18228e1c6450c1147061b591aaa37f18fc8dd51bd917a1f423b7c645087914463c785bd0edd143e288850f0bc546ee3098608a373213c3d28865084d46de3b886130e0146d600083eca36718ec30451b18c321012220c421088146be3c785bf0edd46b63c7876ea3571e442cc83b50386210c8d4c8df1005469e1da88b3116a211a8d2c4ff09cd468e43f88d3917a234a8d0c07d04da02e243bc8eb10ed467e8a4914ca33b0bd410447f191521fc28cdc79d0f321e5c679866319d92d262fe83d307a202d408c4b478f3a1e6c5a48b3d0c562d1a42ac89310a946662159197a29209128c2c41d07bd20763ce879b23091ece3d9881ca32b182c732519390361eb600387af0f5944fe89f83eca3230fc43d98856a31f23443e7518d880e0f728c5c84f0f4a21942154c6d8f3a1e6c317863118d946262699187a3060fc28c2c62f0c6234328c1c84f2303234443e517f917a219a8b5c79d0f3245aa8bec45107c145ee43f84d0a2db1e743cc916c8fc7233c3f151798c3e31ba8bbc60b1ce145d635686ab22e70b5c8b8d16709a1220e4498882a2df22a4440516d84de195a8b5c44f0ca945a626982d922cf220c4498830a2cb234441551639cfa11b47205161825e37828acc12122b1457e414880f919e203a8aec2df05ad456e46787c8a2b313fc0aa5157915220ba8aac00710ce22f43d3515380aa046a8a8c113005601e407c514f8db6301a8a6c0770851452e36c8cf0a25b01dc89651499036451e449886aa28b11b48a1c42b22830fc489fd13710c944f63cd87970a4a1bda075c0eb001d44ee03c800ea273206c122513791a2213a89ac8bd102d44ce29586f6a26311b41f8512f8f3a1e5c14f8680987b1e743cd86310c5e30f2896c46d0855) (q (ReplayFast.packedGroup 6 0xe1601b83848acf155c1ef43db8012022424b849b0c2a100a1c2d1cf0aae154c1ef437386e603340658ac686e72bac0648bd2831b00fc01d803d020a041c0f580c30026004401b81ed100a0dcc18a83b903c216c42e585d10baa175c1ed818f031606342b389a9137626cc4d889a70f1e0e1439186ff065a0c9c4db89a30daa0d64461c76b111f48e41da46ff93761e3c4d88a81135e1c8c1c289a50db60b4c3b589a311d20ccc3df89b7112a14e41eb85e30b1226aa2b3c32f065221bc37f43db818607b41dc81e10bae17442e585e50b620f341e081eb07b625844dd89b313621e3c2c68a81037a26bc40088030f7e1ed444788970bc6143c29c8567136e1c6c38e8c4b13710f6e06181ed077207842eb85d50ba217a42f3832f06520cdc62383db11862d0c0ce81a110dd230e461800b18e9230e437800918e921be106800e87b725944b8836323ed0dce402803f007600f40618373073a0e845ea83db1352268406689ad0baa12dc0c5818d2356474c24e43db97aa0dcc1d283a1073a0e5c1df8381100a07b401f803b020a041c0f580c30026004450a85d5031606340c88f85144e28244ea89f71686287c3c787230b6e0f6c43786010a6a285c51186d706361dac47487bf1082230c1da870906b61a9c8fe89be942f15442a58a1b15022872437c5b70f1e12e425a8a21142e198c2c4876d11d21efc437844487b7169c2d583da9f0b12dc8d59258942b0dcc0ef803b100a0dcc1d0801500260e5c8f8839d244e0e9491482d312e200fc917803717aa0efc0e981010022062c0c68191244a15242aa854f245a1bec92a843f1f0a071405b8a15049e10548be901f205640dc11f846f23993e162a7854923e23d5420a820309c63dbc50a824f1f0a3d8c28a823f13b9489691492270202492c912925b24ba12f436b9254a4bb1bec30d86f90d42003c1fd852aa4ab49548078f43040602f292ac14d07c1492e38c87170d8e1af430d82250e020fec273852a97ab0dcc1d283a1073a0e5c1c08805007e00ec08281eb0186004c00891ef249617545ea524b874a0e841ce839724b947be4b68a27141227dc3c7835d23de06ea5eac03b0202004c0088bd50a92155437d924b001a047c0918415249e3d0c79d8517061627fa925c54f24aa492a92fc6990df12f5625b803724be2f54912525f806e00245a0525da45247c44b2878f06ba47da92dca35019a278292cc497093a18f492bc44f0875493e92780baa4ab12dc044921aa49712dc0d9920f2437105424b520f885a0f828d5c3f7001d2f560058b409737125c24e863d0d012d0625b841d12cf0fd411246ffa44e47c4169897086e720140f6803f007600f408381eb0202030c0098011002a00dc0f085e50bce17a42f585cb0ba217542eb8373031606340c7896706ee0f5437f89a9137626cc4d889ad0f1e2a0406689af1342053415f925103a11bfe1bb83d5058248bc3f686fe964b118c05e46ff858248a41bb922722ca48b459281c516821bee37d86050dfd2d061168f54964b08b417b496792ce268c4d689a7001e033416989a1042e26924b3d22517a91fb6108800e86e7030c0f681e10bae17442e585eb0bca16c4402803b007a041c0f5801300220dcc3f68961137626cc4d8878f0b1a2a040de89af1002200c3df87b5111e225c2f1850f0a72159c4db871b0e461c7436389a713720db43b047ed818607b40f085d70baa17442f585e90bce201401f803b006e1fb43c78c4712ce289a3f6c0c303da07841b985d70baa17442e585b1100a00fc01d810503d6004c0088015006e2d043f6922f04162e6a3f6d1ab006e00540088013020a00ec01f880506e62d0406181ed03c217ac2eb85d50ba2172c2f485e70b62074c0008b25060605a43f687a510560b6c16a4b25a3f207ac90782c12452259450a922706ce06ec4008803100e1efc3da87b911d2210c4118b2504c1483e1ea835724360024907521b86ae06cc005920f98ea47de0f5922912ca489c0dd838b23df0c148f751ab806e00540088013020a00ec01f880506e62d0406181ed03c217ac2eb85d50ba2172c2f485e70b6207ac8d58967041648ba8d8c07b017146ae5cd91658e32107438b86bd18fb18643804b9b943a25b450f8a27141227dc36d858d070a1c8c0de876b246e20025a0c0c303da07842eb85d50ba217ac2f485e70b6207ac1b683d5058e0b04917922912ca259c50a83670376200440188070f7e1ed43dc88e91086208c130823d164a489c18983550c361a7c37b4b25871648b48d683b5051e0c6c4f04a15937a03344e14967883a00d45cd4373818607b40f085d70ba2172c2d88805007e00ec01e810703d6004c0088015006e0dcc6238967134625844db89b313620d8c63e49678076201406181ed03c2175c01b80150022004c0838105007a00fc1b98c470ba2172c2f585b103d604045928b410016047c50a8966988f1e3c3c98a54942b030c0f681e10baa17442f485e7100a00fc01d803704160c4c917861b188d28461a182d892cf27c48fb835712ce0df450882d3140e280c4b48a05070a486a508c96b142227d450a8a13063e0e2c8d549f1801a02e4907496793de259c4f689f118fb16340dd8539151d31de3de88a09683005400880130202201406181ed03c217ac59285cb168131d61078c47880a10721b9c0c303da) (ReplayFast.packedGroup 6 0x26fc1b78b9c958f46c45638b2917a92b1e00980150e662b1c5ce430792da047c625830714421c56130920d137d0c1e03d886e83630e140c6803b0202030c0098011060e06c41de83bf0e2a2ca46b589d1035e0e545758009001606b26b5c3070e2a00440098101031a06c45948385007e00ec01b87af07460e541cd81af151247bc0d5800901123ce46b585490aaa105437d8f371e8611bc28d8a309ad7156c01b803b007e06343d7801300220efc1de800300020a9c1078f3f1ad611c4209842b227e3cda8f7c01300222a2401b803b007e06343d7839b07460efc1de83b70016048c17d8f3b054e083c79f91ef07c212f46b58549082a3cdc28a8475146147be2ad8013002200dc00084eb0a9e1b0436384d11ad61be443e84131e861e9479b85171b97213c1f74b29876e46c410182f68e2b06c41df83bd070a063401f803b006e047c0a8854f0e2a00245948395035e166c6e584b723ab171c3004dcb870a047c0a8818d036200dc008803b007e0c1c38a800900f62ca41ca81af0736021c90483bf077a0414009801503d647542e28dcaa3ab13fc2cd854f03d61804209852b1b97372c06589fb02ca28c26e5d21512bd2ca62a783bf077a1ebc25b8b29035e171c2cd86009653153c1c98b408e2b047c0a881ab072a2ca43d741b1860e0e140c6803f007604040098011002a00dc38a81b10e6646c46b68d690f5e372c16083d49b9700dc01d803f031a0e140d887af060e005438a80110026040439991b11e660db417881af041a083c6e581230afe06ac7a280871e6a0d0c4c480cb1415372e5448d691ada3cec63a83e1097a35ac2a484151e6e14544c980cb146135ae300841d0b8a101263ac54f0a151ebe3d789d88e670b1c39941b18e2a0c1c0c681010186004c008801503620b1c8d8822d1e6506c639991b11ada35a41ea836d13a206be0d8800d035d274625b8dca92cf153c1f0473384060dd47c24715860e0e140c6803f007604040618011002a00dc08f81510a9e259c6b582c10e6606bc0d5859b0012021c04482ab041e082c63a86750b8e274417782f50c1213fc2c1869f0e2a47bc1ea8d8b1b1e47546c151ef9b1236346c091d586161c0c5014c7582a20b040618c750475407e2e2860098eb0b0410782ab0b36153c17791d309fe160c31d86090d3e1cd4296867f098631d2399c2c1002a0044906811f07ae21bc04382ab041e0db41aa863b0c121ccc32d4d6b823e054406187af13b235ac0d781ab0012022480f49d19ae235bc4e8501f8b8e166c2a784ff203e160a6b5c11f02a2030c1b68d6b0012021c04491d5045a485a8eac36d0a9e474c80f8354a3a717ac2f683d4a03f12dc24d84970c2a18ec3048b410d3e0c4a6b5c11f165312dc2a789f1a35610724b3c07b07ae02ea183c385031a00ec0618307001a259c4f883bd077e0e541cd81b11652032c80f84b70b8e285c1f08a8923a5285e2e384b7085a285a4f8c967002a00440098101070a312c18389f1058e00340c6803b0186082c8ea8d6d1ad20f541b781b116522a24065901f096e35aa8eac2c7006e09fc11d501f93d6282c16989fa958f0b1c009801506de09fc7c24967806e0054008801302020e14625830713e2048c006800b031a00fc01d80c30f5e276425b8ac7077a0efc4b38aeb203d35ae2e38d6a92cf030c080818d070a312c183800b001a048c01b80150022004c4f8803b007e1ebc4ec8ac7077e0ef405d89670362171c2ce91cd885a27424b3c101060e0034061818d070a312c0058123006e0054008801313e200ec01f87af13b22b1c1c991cd12ce493a8e6c0370bce2d02563c4b7058e004c0088ac71ada35a41ea836f203f06c46e5c5c7151235ae8f789d0958f12dc1638037017625940d8859d0b8e10b424b849b0b0618ec1fa86090d3e10541898b4092cb10fc12c8013002a0cec1b78f852342372c8ea896507aa11446e9496588a237423d7c0cd0196477a183c3851896063401d81050026004400a800312ca0c1c1428395035e06ac2ad807b010e02249088f351e720964120881b0f5e21ac563842a860f0efc1de8c4b01864734004807b011235ac1838aeb203e06ba575c393100a0c2c5758f42a39b0efc1de80c3035a06ac1cc91cd096e46ac2e384970ade47be90791d38a9e18028e6c3070f1e48a24b2c3851896063401d81050026004400a800312ca0a14160886f00f6021c0448d6d242235a479a8f3904b20f54105836f048206bc40d855b0f5e21ac21580cb1653261c4c482d313092596625896500f635b479992111ad22ca280fc5c713a22a262cd859d07c125966258101035a06ac544836f058e3e144b28d6d1ad20f527c2cdc71b8a0f524b2c0c3020202ec4b8836f234225924b8c4bd2356171c216849692cb25944b8836306aa1ce4914878f001e08448fb4c4b823e053a5eac39507362d0a575c61b044927664c780c913b12b1e065924713090c1e1c081eb12ca25c4183836303761554401925b0f6a0c7c42183b494430e8c1ca839b23dd285e153849a942b05944fd4307877e0e040f5896512e20d8c0dd88030f6a210c1da8317063e489c92d83110e2d098616083670376200440188070f7e1ed43dc88e91086208c130823d0556082c32f867d13ee289c3c791ad060e0ed24e8c4b724361802402c9870192274237fc3d70181))) (q (ReplayFast.packedGroup 6 0x16445384a7386ee07bc16083d5074626743c7820b130e264c36d86bd0df620944c88a15950226544e9c195033221ba4dec5bf0f1e12f4261898d132e163c33089718bc646b444ad237112920961bb81ef0b4e05340e8807b07ae495235ec7190d7a1c5c1078700904307ac08080c30f5e20842f385f90a9215542a78993133226443c98a81132a065441289710fdb06643f64971832a26644c989870db226f44e94825832a26440f791f91302066c0cc898912e20d6c41249d383360e9a4dec4b7033225c48d592550efe1272410c4b70fa2264c4de89990f26273c4c88a81132a1c541df8821248226024e7c37703de169c0a681d100f60bdc1019250937b12dc3cd87190d8e1c543628991132a266c3c88a8090871e5c37d89d6906b1ccc03d92508e2b07bc42146eb896e07bc3cd871922ca1b1c2e985b187c216ac3004385806e00540088013020e041401d803f031a06c40de81eb018616c40ea81d701961bac38a85350bf215242aa854f137a230c10582c103de20d44ff8a4514760c5c35882d3061a28341ab8384906b0b040f78165140627f43c9831f106a1ac454083d5243e28042c78a1713f1230e518820b14291c5616089cf0e2a12dc46187d1041607bc4e989ff148a0b4c5068371072a0f543cb86fb14921b5c4eb49d382ca280c41a89d30f2e281c37d89e58daa275e6f281c51b1d274e0f783d507460e5450389f50daa1fbc50088438b42475241ac31f0f260d5c1bf83b5140a210c35687b5106a0b9a38ac2c103de082c4fd831713ae1c5451a879305a6282c1b883d50f32274c51b49d7872a0b4c50549cf93d61f444dec9ed02ca082c4f348c3896e0b043cd87190e2a19ec38b841d0d320e8c1cd8c7c8dd703240f781eb01861ebc4e786eb0a6a179c2f785f90a9215542a789dd13c2276c3c9831f0d622a0490f89df0b1e47344eb46eb896e03240eb81d503d61bac4f08793063e1f444ee8165100a26f4461879913c6274e1b29220918707bc4618600937b16842d389df1502276a461c31f0f26171c2e989df13ca1b543f789d312da0b1c4de8361103f0ed442187b5103e098a3f7c31f0f26230a3e8c4b707e61072375c0c903ae07540f781eb01861e6c38c867b0e2e1a9c4ee86d302ca274440289df0dd627943c78a8113b61b0c53989e28b6300dc00a8013020e041401d803f031a06c40de89850b620a1416092470416261c3e8871513311f460d881ef031a00ec08281eb002600540018001063e0b4c53a898901b20dc43e883d50f521e643f7899b02d60d943568539061929d618f879303de0b4c4c4837107aa1e5c3cc879d133a266c4cb838b0dae0d94330888f235d1c560f7879b247a0f522d8c98503d6030c3d791df0b6214d42a485550a9e264c4cc89910f260c7c3588a81243e26542c78195033225c44c645b1930a48cc25b81ef0cf6264c38a8a7513321e4c2d84a758e321c5c35386d30dd627444ce89950f1e16dc1c78a8113221b0c4cd8a7386ca162c38e8a718ed61d44510c8e911d6236a4f8c4b70326065c4f84715896e10741fb8b408b6316c492986008b630c7c3c985b10b8e174c4ca899d0daa0e3c38a896d1312230e1ac8723118525b60f7837107260f5238ac38f063e1e4c16382cf1302265c1b08663247519ee25b81ef0b9a18042d385ab07c10d762848309823e054a0dec1ef030247440a483de8363063401f803b007a04140f58013002206c418a81bd061226a455a8a7306620ce40ea8b210cf62d62184c315065e0cd419b89e9131625b438a8a22837b06c41e483b9062a063401d803d020a07ac0618013002200dc0de830912fe258406481d5019626844d689bf14f20d741b18367134e268c4cf83270666091c4d282ab02ca185c33e89b1044615242e683f30a620024005925c937f12dc1e683c90f1e1e544dd89b50cfa1a5a184c3cd07960f241dc831503d6030c2ab833106560ce40c189bf061207540658a21023e305c4e881ac94432c8c5b3867b14e90c2652c8aaf157e2ac41b187930376200c3da884306120ed24dfc1eb137e03240ea8b0b14e219ec58c49bf94b22abc55f8ab1155a0d8c3c9838714f106f60d88013002200540de89bf045e3cca4dfc10112cb01ec439c46301751c560ea867b86c61e4c53c4261819a032c4c141bd83620cd41978c4a8363063401f803b007a041c0f58013002200dc0d881bd13522ad453991cf03ae14d42a9855916a62d642c98793152106f60d8818d007600f408381eb0202030c0098011002a00dc8e8897f019207540eb80cb134226b40de82611ada3ccc6b48207040a27441ba82bf035e0e161ca83d484c300dc8e8897f135a12dc03d80bb04c2268c1c283bd077e0e541cd81af134a171c2ce81650c0215244d84385a3620dd415f807b0176004c00a89651f0a474c0d781ab23421674216812305560bec2c1867b0cea0c1e34d860884c32584009801106c606ec40087bf11d209841ca839b134e0b4c4d24261a3620afc03d80bb135a25940d789a70356171c2ce842d05a6048c24d89a50b0619cc33e83130e3626d44dd86d30f2a1daa0ded1d112c2047c0a883d71356165c0de88070f7221cc22241b1831a00fc01d810503d604040618013002200541c281b1131625b406481d503ae032c4ea8a19060e2b1c6b68d6914420b04130871507aa) (q (ReplayFast.packedGroup 6 0x26ec4d88165134a0cb419389b713461b543f789a7042e065a169c1bd03d6030c1978329070a1fb40ea81d701960b4c2d88b42832f065c33d42d3866e0ca419783cd062a1f442c282d3088a20844ff89ed148a14f4358830d06c227143628359048e2832362c3c9078208bc91f828285a70cdc194832f07920f0418a89eb13f628d4517853d0d620b4c1868a0b06c21ebc4e1458583de14340b2882113f6279c501853d0d62487c3c985850b1e1b144fc85c723991f46194832f0a9e201440f87d113fe27b416985b11419207e194832f13d627ec16985b1141520162a785a7066e0ca419783cd03de05944fd89e7140612dc38a86011402174c50386d50fde16c44fa47ed86520cbc4c2898705a616c455947af841a091c1178283015619ee0c9800e8b63065c0c9886e870b0ca40de8261100a27641c280c902ca27544ee84458a921f421c2c1bd04c227641948805066e0cbc1e681eb131626144cc879305a62acc1c28991088a15244c98a8103362652222c4b70cf61c544c98a8113290e1613089d90a9e27c20dec3cd07920f0418a81ef03d60cc419a832b067206f422281d7019616c45908b2d16b205945aa82d30a9a2cf40c1814916a614f4358830d06c20e1458345b186720cac19a8331079a0c540f78557030605243d784b70e2a1fb42d88b2716e62dac5b787930a7a1ac42c388248fdb059459a8b1f16622ce42c3853d0d62487a3d7c3c907820c545b38b23165e2d8429e86b105a60c3459f8361070a2c22222c33906560cd419883c907820c540f78ab5155e2ac455f855703060b4c0a48ab3157214f4358830d06c22aac1c2c247038a081c14141bd837a2ad40648b0e837b06f40f781eb0aae060c0a4838501922c340b285b116250e1625b8715157e2ae455e85b10f262a0455d41bd837a03240658b10837b2ab40668ab6830306c40c6803f007600f4082810703d6040406180130022005401b81bd030225fc4d480c903aa075c06589a1135a0e14222878d0f321e6c8f589b70f5e210c4d747af829a35b46e386bd84fe0812222c6bd088a26bc39985491362059454089a5136606540cc8217001d11161bb84b703de169c2a7814d0c0207442e6807b136205944d2839b07aa0afc928438593460e143c687990f3647ac91889b6870b268c4d484b703de1af422289af0e6614d42f385490aaa26c44db816515020c7c35889a51366487c1cd85910b1e26e41c289aa8e6726bc25b87150b6226cc54089b0888b26a42a784448b6312dc0f785cd0b611af625b878f0f2a26ec4da867d058a1a5a222c9a3135212dc0f785a70c02174c2e689bb13621e3c0b289a5073611141ea82bf133e0d8435e89b7063e207a35ec5a703de1af41eb81d10dd701ec05e46bd8a121c62222c9a906ae0dec1bf899f23d621d41eb89aa830307bc0f580c30302473c8e88147029214d42f385f70bf215642a68ab516422d4c5ac8b550192032c3588793063e05945408b0f16a2487c5968b570b22163c1cd8b5b169e0e161bf842d07aa0a6424d41bd836207bc0c6803f0076041408381eb0202004c0088015006e06f41c2898b019207540eb80cb13aa2864160844506ee1bac1ea86bd07460e541cd8535144e28244fb8165143a151c2a58a1b14461b5c44a89d3143d1bae3c687990f36289451186eb029a210c50d46eb877e35b4399807b16491af61bb82c103de0f541cd89f702ca28742e683df03de169c30084b507b9111616081ef13d22f5422283d50f1a1e643cd8a252462288a222c37117390e1601b80150022004c0838105007600fc0c681b1037a07bc0f5810101860e141bb86eb03aa075c06584450a6a17e42a485550a9e1af416088c307aa0e8c1ca839b0df620843f689ff1492283491688951486285c3d747ed87460e6c37d8c4702ca1b145038a03142e1b543d7c19924a91af606481eb13ba27844ed81650f26201454089df032a1fb2222c0cb03ae07540f581010f5e11143c687990f361af441a87d1146a28dc51788438a7a210a41ac20b0f361e5c37d883513fe292491689d6906b1e6c3cb8165140e2794501482193fa059451d46bd877e053441a8d6c888b0b041bb81ef07aa0e8c1ca839b0d7a311c41087d11472282c4fd8a350dae273c517853d112a28cc2d085c50c0212f4514858f0bc6225c3da8871088920861bb81ef05820f541d1839507361af462388c3096e1c544e786c513fe29145248a0d1476290c29e922d11291b160b289fd1502280235ec7190d8e1af438b86a70d8a1f443698a371472282c517879114e11ebe0eb80c903d604043d787d113ba273c4ed853710421e343cc879b13c62784421c6ab0b2220962f1924909e9208625b871513be2a043c8879313c6278436287188dd707ac08088210dd615242aa854f132626644c8879314291bae105898711d2263c3e889930dd6266436c8843130e264c4cc86d90f2612dc160837703de0f5438a83a3132a1bec5408825132123a61058987058226f43c687970f321e6c3ce899d133626644cb85bf07160c6c36b8661235a23a43df8841076a0da49028980937b082c4c382c106ee07bc1ea838107460e544ce89890b7e29cc53a89990dae273c4c8853d137a22544ca85a1203d22563c785870e46178c44a876a94eb1e3c38c86c70e2e1a9c36289910da6266c538c35f0e3e) (ReplayFast.packedGroup 6 0x1e6c3cb8cd50f32335c2f086ad134a30822f0c7990f3a197413f879b0f2e335466983d1079a08ec5af862d1ce6195430386cd00f61782471c7970f32335c3c681e70b320dac3aa88e50f7620240e045e18f321e7432e879b0f2e335466b8cd30f1a0c8c15d862d135202c454b859906d625fc3aa85e111c61a444d6c7b9116526a63cd879719aa1e74669862d05760c8c3c685f907a60f344a380bb09661a4445887b7118e1c3429e854519a228b40a68188934b1e5c3cc8cd70f3633543558cd1079a1e7432e827f078e1a9c180814d028a17f41e983d100f6003c05d80310235268e2a2897e927b0f441e381b10505230e38688598822232c45a885c9047101c1ef440d8062003a1d9c2030601098e044800e81bf037c3cb879b18e21e743cc86551186208c3ce879901be195413187970f3631c463989a3024a0ecc35586ad18be30440a5814d07ae281c5468c5303d216641b5840d0f6a200c0df440d8f2e1e7463784af0f3631c4192878d0bf217ac42c88c5081a1c2c28d86d30a5a31a21d9c9a3024a098c3cb879b18e21e74637879918e61e342fe83d307a2269454681e70b320dac4bf875507660c8c19288dd11ca2cec50387b50f7622bc4048691038612bc259808d18a624f4030811c934b268c092879d0f32037c32a865704c61e5c3cd8c7118de1e344d2870d118a231c46687b50f6e1eec46e88b10ffa26a450381e902fa00dc44a893d13570af4259869093531e643cb8c730f1a05240a38c5f182216444d3c3650ea92696192831f140e051c60849a390461e743cc80df0caa195c3cb85f307a60f1c4d189a5151a02dc0e849a584c61e5c3cd8c710f3a31bc3cc8c730f1a17e41e983cd0b320dac3aa897f11ba0ecc19183250f6a2cec50388af03121a4403084af18a5268e3cb879b18e21e6463985f90be61a9c355850b18bd25fe1b585990e1a1d54474c8c5119f237c46e48c38a7a150462f83d718a522562fe83d307a202d408e48238f321e6c41188378d3a13f436548238f2e1e6c638879904c631cc3ffc6a91ce51ef63de87fe84c71e5c3cd8c710f3a45e206fc79b0f320f341e3860701be098c46182f70d99098e3cb879b18e21e6463986a904c5207e6f287031bb1098e131879d0f3223a2131c26301be18d431c86070f2e1e6c638879d18de1e64639878d0be60f4c1e381d1151a16641b5875511ba1ed445782b70d96207c1eb865d18aa080c2558b3b057618b434842b7878e0f3417d426381be181c3cb879b18e21e646398c110d9a1ab4131889481bf1e5c3cd8c710f3231cc3c6812501be07d415b8c1104121ab41b2831f0c960b9c62a88370b2a1edc4708754856f037c15b86350c721e5c3cd8c710f3a31bc3cc8c73078e0efc1aa8c4513421aac62f881f07ae19741018b3b0c5a205a40fc797077e0f1c1aa8c450f3631c43ce8c6f18a618ac40bce1b068639e215bc6070f361e6417a86cc81bf18d431c86070f2e1e6c638879918e60f1c1df82b701be304436686ad1d0a388c1a1835518890ade303879b0f320adc28486ca856f18e415b881681bf181c3cd8799079a0f1c06f86cb05f1037e3cb81450296053406f8a06856f04943cb879b18e21e6463985fd07a60f441e686ab0d5a317c6088145029605345038a8d03d20c942a2859906d606fc40187b50fee05f401b881f01bf1e5c3cd8c710a8a0c9409281e90f3231cc546859906d606fc40187b50fee05f401b88970f3a31bc3c685fd07a60f4403d800f056e192c62a80bb0956046c2f180e301be316c2e08ae6856f1e743cc88ce84c725fc09286350c7202343cb879b18e21e74637879918e60f1c1df81f504fe2e4c10482b706d2098c41183550f72311440389a10d56317c0a5814d140e2a340f485990385268674283431c4525fe3ce8799118623a613f88cf88c61972461c7970f3631c43cc8c73079a0f1c1808c110d5a380c16e8de08d0f46a446246858d0e180c34248958f2e0f1c2f983d303a22a346f083cd10ea281c09382fb182121d62fc83d3079a0612437c083001d210e2f983d3078e047c0e848179c46362c3cb83d1078e205c70148358b320dac412c1bf10121eec47287549043021c007481f823a24f4021823b1675205e141825d1725201603a84268fdf39142368e7e8fdb0d0c8b4430d861a1f463ce87990c6619523e0c4d30f5f001c44088a90f551ea60d48733834e003a38ac61508091b16122913510fd19ee12c86ea8b63233c3e043858f321e5c2bf873c862b048c007430d836239443ce87990caa18d473f86071c3e01dc32e82590482205c3d4887f062a1e9c1c283e109d613fc18643859cf61e643ce865d0caa180c2fc85f31bba183c6ff827f1b0e005c003801d07c2142c1c2858582461116040800e870b00741e883bf1b660aac00f8d570462088218ac79b0f321b2c27584fd061b3984169c56309a106f63cd87990d9a0b6c1a182d683631e743cc86390ca906363cb85d30c0106061639204820f1e4c29c85b30bc504162f58797173500f601f803b007a041408381eb0186004c00a8037031a06c40f78181062a0f340de82d312fe26a406481d503ae032c4d089ad137e0c344d787330a6a179c2f785490aaa26c44db8165150226944d9832713461ac490f858f239a26aa186c4b7079a07bc2d3854f0c021c542e985cd1366)))) (q (q (ReplayFast.packedGroup 6 0x1e743cb85eb07a60efc8d5803319de34f40f080cb160129e60f4817d02221fe446487da94eb34040a68c3e94e707140a8488b8f76222a538c7990f2e1e74693879b1a4a1aac3568d01029630fa522c3d1079a0f1c1df9207011a1e743cb87991a4e1e6c69285f907a60f340c2812500f62914007805700b20374029802b16fe176c5808959064634cc6d782b903aa47040e28aa4948b0f4c1e685f9023e06123ecc79d0f2e12c40f387d90bf20f340888037008a473c52945b983ce16e454781c0946b0c94384817d119a27e644f87fc93d30ac434847bf810a1032235c79d0f361e5c2fe85f90bd60f4c1e8841d07ba0f7c2278463023a11ac665895b13d228d46a489f91aae18cc30b87bf092e19fa4fcc79b0f2e17f42f5865f13f212546784a358f361e5c20580451af22954081813f13ae11146d149e987a21e6c3cb85fd0bf2107466583d3023a256c6aa8d83020601146d78a55006204fc22249b98c5e27a2235c5fd0bf210741ee844f0bd611ac4d4c497092a18cc3dfc79d0f2e185c15486808f430514007446b8f3a1e5c23586330e0b185c33f446b8f7e17f42fc841d07be0f441e983dd08c604744dc844f0f3a1e6c3cc8797079a26a411d89f1146a331c4a081eb057a11ac3328bdd041e082c3d0846d1c7a1ab43818c1f0e0a39023d0c79d0f361e643cb8e550d5a1c0c60f8e590e0b080c3d086f888d71e5c3ce8cc7094a1e3473d8e391ca21a34356870508d622cc60f87b9029a226c54985990bc528d63ce87970c56256451a840b13f2355a51ac79d0f2e38f46a486ad008a30fc0a58a5293f3102c2368d4c93e338d4726846d1ce126e63ce8797196233bc4a5862b1aaa39cc02286ad1472052c61449a98bfa17e420e87970bb638d46aa8e4d1ce211b46588b69008e252a2efc6ad063e1f242ef870c934f0dac0e148878f3a1e5c25584a119dd1fde09084e48f931ab44d347bf8bfa17e428491848f4b1e743cd87990d961e8630386568bb71e743cb85db0c5627e22edc79d0f2e27c466344f187a20f3490244678c5a26e21d8c79d0f32195a1d6c11f02a103c63dc87dc81bb17e42f583d3079a0efc8e7802b03c1029651684eb0f361e5c2fe83d307a2118c1ef80a501ba07a40f58a5512b6017408e40dd8f361e5c05284eb07be28b42278591024a17f42fc85eb079a03742ed85370a7e344c52a80eb0a6214ac8e786a100b20174273800f12b603c40cc81a901022c0c5538ca9092e0e0c1b581bf19e2200406587bf101607620c7c8eb101503ae2fc85eb024214aa06ec79b0f2e02943ce8d25145a113c2c881250f1a17f42f5818f076203ac06e85e281d728b422780a509d60f7c3cd87970bfa17e42f5811f01d6347c0788b030b8233c424b8081001e00ac20e40f1823e17e41e681a30322003c0a88059239d03ae3cd87970bfa17ac2da85b919e22c0c24b80f101d5037625284b3075a33c44ad849701ba28221d8c591024a1e6c3cb878d0bf217cc2f588970f6a221c46e84f10ea6132438d85831a3e132c2958d12831f1e6c3cb85910f1a17e42f5836b06be2a9c654819b031e065c68f8b030b720eb42f18a81112e344c3da888709e2132429543ad8f2e1e6c3ce8d250bfa17ac25284b319e2256c0718496814b13ac1ef8407145a118c227843f0b2204943cd87990f1a17f42fc85eb079a0efc355853d09ea221c44487b50f6e1fdc44b88c511c21d541d683b106d60da438486d3083a00dc0be80a50d961a7429484670db226a2233c7971546052452440a58f1a38f472a8d8b00e2119c213886310ca1e843d287c9109e46d4052446788ce11ac2f14a2d89d60f82514c6df105622ee46888ba944708c41034a198f361e643cb86990dee1be4366850d06060b6c50bc4cf22ce0b5250ac30b01bd282e3cd87970c321be2504c11f001d1fb62b187ec93f318c45bf49f18c5a2d720a4c79b0f3205240a386d093d3011c6aa49e594aa1b6452449e18c56276e0228d5493af0f441e683c7077e00b490349d5864a25fa024c79d0f361e5c6928a5316fe331c31880491aa9274e1aa81aa939f14241f049c3879a0efc18949bf8d5a45824dec3cd078e485c17b49b9808635524dbc3d1079a0f1c1df82ab006201e4007814505f526d62fe83d307a2030405f8079023526a618980de927b0b9c91587f691c718fc89748478bfa17e402d9222902f17f41e983d100be04723a7c3530e7d0d063cd879719aa1e746698799078e0efc32e83410e9e19540d8863524122d7c1aa862d102e320a3a7c3410f321e5c3cd8cd519ae17f42fc85f307a60f4461089b30d5a362c2f08207046204746ad8947020636ec040803107c2003c08f81230a1517863cc879d127a19721a0c7990f3a19743cb879b19aa335c669878d011a09fc13985e1006e26a44718c2106ca0c7c4d98e231ce634d4315862d19562d7c02f805b128e0af425981110fb21f743da87b911ba211c3aa874f076a16641a08a97032e320a4d9c79d0f361e6436686070ca9238e04687990f3a197413f85e1006e26a43cb879b079a0f1c4d986550c0e1b2c4718a97029a0bda4d9c7990f3a197413f89b1879a0f1c17c49af80f6003a4d4c79b0f2e33543cc8cd7079a0f1c35386ad0d5630846688301024a05340a58a97145a079c2cc836b03861514192817d134b200c46f87f68bc3) (q (ReplayFast.packedGroup 6 0x16641b5853f0252010c19081be82930f4c1e685f9031201243cc87970f1a0ecc2a28325029225740cc8920876701243cc87970f1a29044dd8a570a7a0c8c0ccc62d12fd052602487990f2e119c5bd8b6d170a2d3439081291bd102c6024879b0f2e2a9c53b891108ce25f2052c79b0f320f441e385090da21e9417a828280931e743cb85fd0be60f4c1e883c70162012455281d110861ee40cc8149014a00bc00780810232105c03240a5878e02c42f983d30f2e1e740248aa503a206643cc8d270a12029468041998f7200b405887970f3a012455283b310861e64693800f032e06646528d1b0e423a143ecc6350e811ee61d980b10fb21ee46c547d981621e5c3ce8049154a0f1c2f983d303a21e643cd81050f2e1e740248aa5078e02c42f983d303a2210c1e8814d05ea1f6401a800f010e0a0c3d247d98f3a1e5c1e380b10be60f4c0248aa503a205342fe85f923091ee63cb879d0bfa0f441e980b1023a25641d98d5b020636ec3cb879d016201245528081108610321d9c3c7016217cc1e987970f3a012455281d10f32349c3cd8d250d561ab453a42b78f3a1e6432e404981621e643cb879d1a4e1e6c69285fd07a60f441e683c7077e0adc08e920712b2294c0248341012e34e40b980431ada2dfc4e78d8b0d5a30fc32e81b1241101263cb879b0f3a34941e883bf078e0f3415b920714a60c942a285fd07a602c408e89590f32349c1b585990f721f6435586ad1a0230fc1eb8cc70092011469c81bf012a04941d98bb68fb31ee42fe80b10f2e1e741e883bf078e0f3415b920714a60f4c08e8959036e356c6c58173008a010c04a8de1198e2dfc5db83d709e2055a3dcc5fd01621e5c3cd879d1a4a0f441df83c7079a0adc9038a53064a15141e9811d12b21e64693836b0b32079c3c685f90bd61a9c41b875511ba1ed444b88c50e121b4c2968d0f0a2e14646bf8d510216178a343c4a104390ade3cb879d0f32349c2cc836b0d0e294c3cd8d250a8a0c9415b86a70f1a0f341df875511ba1ed446287090da60c4c50a42b78f321e5c3ce8d270b320dac01b868714a61e6c6928545064a06fc0938c3f024a0ada3dbc02b088906fe0f381be8d0f1e643cb879d1a4e0dac2cc81e70f1a17e41e983cd030a29c40928824837f05f44d281be89430f341df861b062511ce1b585990ea20ae64748708856700ac437422b8116003a0e1c1e7037d041628486d081631e643cb879d1a4e1e6c69280b1187e1ab43438b01020a291452983250a8a02343c683cd077e056c0ac8d0f01be0c4c36986f10e1223143da880303862a9403d81c5001e048c3668472838707a42cc8127134d051640f8de081631e5c3ce81c30d0e2c045228a53079a0f1c05882fb05f208140a289be816304143ce8797038617f415c85f90162107430e82230d0e2c043cd8d25148a294c192854503d21e64693878d079a0efc35383130da61a6437b87090d960fcc46383d719de1edc1a085c10942226454640b183860414522803700c608ac0898aab106e070c3cb879d079a0efc102826d01622d24552834107c21b04159861b06262a02159c7990f2e1e74693836b0b321a1c58081050f3634945228a530a8a02343c685f30bd60f441df82210c120aac31e863b0cea160c44385b91a3508ae3cb879d03862dfc3438b010f3634945228a53064a15140f483cd078e0bec17c812503ea05f44df87fb028a1ee45db8813056608aa15cc105148a01a40244145820a1e743cb861b04461b4c0928b7f0d0e2c043cd8d25148a294c2a281e90f32349c3c6826d02b6343c3788609028a34043558a350086256405a83e0828b04143ce8797044204945bf879b1a4a291452983250a8a02340a289b7001e19d405380af19de25641a084a100860ae453c41c38f2e1e741e68aad23fa2edc1e382f904622a5c3438b01148a294c3cc8d270f3634940e18d010d5621120e1c7990f2e1e746938bb706d204940828a4514a607a40468145029a003c55289b5015216640e183d712b2200c66382b511be1f624dfc3cd077e26fa556ca9705ea2aae3cb879d0d0e2c045228a530f361e641e683bf137a1b2c34c89bf862626fa54bc7970f3a1a1c5808a4514a60f341e382f705f6080c3538bb7108b21144df4a918f361e5c92f48378f361e6441b48458f321e5c3ce8d2706d21a1c580879b1a4a291452983250a8a07a43c683cd077e082c601838d055a0ed442287b7118e1c2436983128ff323243fc4687879a0efc540831300f6041400787970f3a041403d8a090da61e6c6928a4514a60c942a281e9011a1e64693878d0316048c55284730b320dac35381c10d0e1c22540c07b020a1e5c3ce8a4514a61e6c540861b0df21a643508a0908e71e643cb879d1a4e1e6c69285f90be60f341e382fb0a1611ca540c0df00f60414540800e951f21141da4a818f2e1e745228a530bf217ac091852d02be343a4dfc15901bd11ce68089bf187d041608280310bfa0f4c1e8802d0235041654087970f3a25642fe8035151e331c2588031041a08540828472951f211c540447395021e5c3ce89590f3634945228a530a8a07a404687991a4e1e34677820d18061a1406682af1b66368c086847308da1f746d387b908a2226c1a08a8d8b2a178a540c7970f3a25645228a5316fe00b402480430bfa17e420e800b0012) (ReplayFast.packedGroup 6 0x2022287c5151cb9119e3cb879901ba21d452b879b1a5201241e985fd0bf20f444438ccd108e10745c2803308ce046c4ae405d81ba1e643cb879b1a5201241e985fd07a2204c43a8a5700ba221c2878ccd023a211c4ae8467170901763cc87970f3634a406e887514ae0c9455486a700921e3401b805d1187207c666450f8f2e1e6406e881310ea295c0048aa907a617f42fc83d1110e333420e850f0066046c05d48878f2e1e6406e887514ae1e6c69483250d4e01243c6862b103e05cc6ec483580f60c52409c7970f320374353879b1a5201243c683d30bf20f344098ccd106a00dc40f8325030a295a41ac0490f321e5c3cd8d290c563764412c3d30bf20f340c48d5502e6295a409c7970f32204c6208aa901ba1e6c694804907a617f42fc83cd00ba062420e8a57014a143c4da84f1170a18b428ccdd902e63552287c83701ba1e6c3cc87970be617ac1eb84511a0a1b2c094869b1bae37a46e985830ac6348202ec7990f2e1e6c694805d06460c945c2806114ad017620b8037106e037435387990f2e1e6c69480490f1a17e42f5805d14ae1514287862d170a017c4ae82bd096620d438486d30a52345428c8cd707ae34140948dd7104a373a28cc1e70b2e025c08887e1109a228428c85e2906b012425982bd0f321e5c3cd8d290a8a079c46388cd1192227c3ed87fd022205f404b812919ae0f5c682450f8f321e5c3cd8d2900ba295c2a28417106e079c06e86a700921e342fc85eb1bb239743868129118e341446483d71132335c25585970a1e1c1e2958d1480bb105c01b883703ce1a9c3cc87970f3634a4024878d00ba01844ae8b85057a12cc3168e5d1c6a209473b87070d32231c36588c907ae1f6c66b8097022120963cc87970bf217ac36985130a523452409c7990f2e2aa406e86a70f3634a4024878d07a617e41e682db063e1b444098a57031200dc40f8ccd07ae26ca40fc4af0c56150446148138f361e6406e87971a520124093861f1bb1202671a87bb9cba10c628a8d1481bb037428487a4820b160c2188a0881bb1e6c3cc879707a617ac1df81050a121b2c34e86990f761e643cb85f90bd60f341df8529037e0c4c5828c7301ba204a3ddc033037e1ee60f08b04820b1424082879b0f320f441e386d105ea0a0c1d4c087141104163cb8799139e02d44ae80af020a1ee450441bb83d6032c2e0810d0fae1f7447588b51016201c0ec83a903751ee601a802d0f7104163cd879905ea04123dcc0490f321e5c2fe85f907a20f3411d841d06372e144dc8ccc837f1e643cb85f90bd60f341df852d062634540b280de8163079c41a40a5814a28243cd8799079a0efc05880df106e0c4c25086990d9613ac0df8a191afd06fe2f985fd037e0f1c1e981d1106e0adc05880df079a0efc18986990f361e5c3cc86cb07ae0f4436689bd040a08c408e89210bf20614353831b0f72202404a87bb008a2e82404c0490f361e5c55389e115251ee63cb892b0f7224423ddc1bf078e17cc1e981d1056e01243cd8797177229fc0948baf07ae2e843158d54863727344be8095120d0ae620b83dc816320dc18180b107a60f342fc8185078e17cc0e881bf0d4e1e5c2f5852d05720c6c0af8aa286370c0c05885f90bd614b435381bf078e17cc1e981d1079a061415c87b50f361e5c18d815f1a251ed63cc879702be345218dc545063207a402487970f1a20d42cc836b110e04a43aa862d0c56237447287b50f762314404870903821b645d98cfb16ea32ec04a809d102e0f5c4a342b98f361e643cb878d139a25f452a8a571492207c1b48599063614e415c8754837f0294353879b0f321e5c3c685f90be617ac1e983cd078e28240e8800f024606144ac897d14aa295c2cc836b0eaa23743da88c5037e037c058831b0a5a292440f85390e1106fe3cb83d3079a02941e383d1037e28242fc800f030a17cc0e8895912fa079c3cc8a570b320dac353878d0eaa23943dd88090382048c2fe83bf062612844128699006e182408e864b120e025c1a0495982e20f1c0df80a51412003c09189210be60f4c0e886a700921e6c3cc87970f1a17e42f58173104a037c058815f0a5a34546898aa3110e049c3168c3724122dd2412c79b0f320f341df831309421a6436686cb241213ac4128a191aa124863cd8799079a0efc6eb861d1242037c18986991283286427586ca92430c0c18580b11bc906fe0528a09037d23a644f8808910f0c944d148458d3218220dfc26f037d209620b8068903f1e6c3cb89e4902734542f0c15f14ad06fe1e3879b0f3217e42f583cd0bc2192c30e86090d3a1a6417b86d107ae06fa401c7990f2e1f623dcc0490f361e643cb878d0bf20f4c1e687b9031202544ad895d1282241c315854113a91ee62fc83d30d230f340c2806487671e743cc86390cad0c863168323234e1a420ccc0490f361e5c654862d169902c634c8a0a814b1e743cc83d1077e020404380a51366197490486550fa2180c1558220814b0f4c04480870bfa0f4404081190f3a1e6c3cc85f90bd620dc05283d70332195c05886cd0c0a1a640dfc52d080506662fe85eb0c0618cc0a4c49b080102c6360864b23f502962f98837078e0f4c05281d10d4e1e6c3cc87970bf217ac1e683bf0da21e941ef86cb2412105c34d81890b060d5405881491a52340c4ad8b8314aa))) (q (ReplayFast.packedGroup 6 0x46c4ae804704762e12054c0dd0f2e1e642fe83d107a602a408d895d00ae17e42f583cd077e061c0f08a57160a01140218ccd170a062c1f981bf02b2082c639418b8f321e5c0ad8d1481bb02a43cc879707a617e41e6818714ae01243cb87990bfa0f441e980a90236257415e80dd024a0efc0b8818b0cbe0c6c15583238c7245b218dc65f1a7a1e5c3cc85fd07a20f4c08d895d0bd630240df828f0936351415bc64522d502a60888053015208c403340a981ba014c1e985fd07a204641ef83dd015202d43d0820881bb015c02e87990f2e0f4c2fe83d1079a0f1c06e895d0236046420b83dd016a06ee17d820881bb015c06e841707a6037408080530bf21a42088c41700ad037602b80dd0222051602e8de10f321e5c3cd8d290bf217cc1e683c7028a186417d8c410d62341428581b98d4244f2088c7990f2e02340888ccd00a606e2088c7970f320f4c1e685f90312295c3cd8d290222012206ec7970f320f4c1e685f90312295c0fa80490be60f1c0e881bb155204a40938d051882037404a80971776335c10183d7063503763cc87970f3634a402483cd077e34e40888043199a2e141eb920d056d015e2fe80dd0bf2107402b87970f3217f41e883d301ba046c4ae879b1a520124666862b1b5e35540818d82837735b46a081031b2d015e3cc879707a617ac1df87b900ae17f41e883d301ba046c1fb8323024a1e643cb80571552023402485fd07a20f4c06e811b12ba12cc15e85eb092e06ec67943f788a201fc05d43238f321e5c04685fd07a20f4c06e811b12ba1e6c69480490bf20f340c48a570222107466641118a8a12cc15e81eb0c56011408884110fc22134430405780a6015c191800e86030f4c2f583bf03c1015e3cc8797060233342fe83d107a6037408d895d00ae01743cc879707a617e42f985eb079a062452b8123032a0114285852b1a42354468284cb1a29015e02487990f2e1e6c6948ccd0c56015a191c7990f3a02ac056865c860303742fc85fd083906e602e87990f2e0f4c2fc85f3079a0f1c092818914ae01ec007812318ea0bec0a1cd05025e310206ec0530f321e5c3cd8d2900920f4c2fc85eb077e00dc06e862b0c5a33345c2846700c2017c52b895d03d20c942a284b30286044453c87df0fc2227c426884911420784582815b1a2a14ac41a87990f2e17ac1df83d303c22c14092878d0be60f1c6b381d103aa075c55483b50372178a0a1c7970f3201243cd8d2901ba18b45c282310285062e02484b30f321e5c3cd8d2914ae151419281e90f1a05f43fe889f116e1a320a1c08d00921e5c3cc879b1a5203743158ccd0c5a2e1402f895d00c2295c029805d03160c040a189b102a6210c0ab4143811a1e643cb83d1078e0f5c66b809701322aa45dd814310420a0a180c05d0f321e5c1e683c71bc20c046e382df1881062e02e87990f2e0f4c2f983cd078e04940e883011552049c62040dd8646119c02487990f2e1e341e985fd0bd60f446d78e3507ee037434784b3094a12ac4ae8cf319ae493408c40dd8f321e5c45988b50316037452b42e59bb20c041728c408317232c71a87990f2e1e6c694878d0bf217ac19285450315119e02487990f2e0aec15e8b8500be25721fbc7990f2e17f42f5865f08ea127467943238f321e5c666803707a617ac1df81e1160a037428c8a5681bb0f4c2fc83cd030a015e3cc87970bd6014c2fe8daf1c6a047c007808907ed014e3cc87970f3634a4024878d07a617f42fc85eb077e037466684af0c5615042338037005e07845828daf1c6a146452b805300ae25745c282bd01960c8c679849d0cbe1a3c45988b51196062e0c5870a8a331e643cb879b1a521504024862b095e1e342fc85eb064a056c68a85310da62164385418b8da6146c0c5446780921e643cb879b1a520374666862b07a617f42fc83d1079a046c4ae818713b6295a1fbce4d092e11bc67941bf8f321e5c6798049181219943da40dd8bfa17e406e83f7083a0374233865f07ee01243cb87990a32257425982bd0f3634a43c683d30bf217ac1df805b00b207845c28a57160a18b419185450d1e22cc45a88cb0e161b4c0df47b58f321e5c679879d18121a140668db281bb1e643cb8cf301ba14644ae83d30bf217ac1e683bf030e078452b8b05019634f402188471709037606e8049094a1e5c3cc851912ba0af40f5879b1a521e341e985eb077e00dc02d81e1170a2c1431680cb0d1e043c45b8707913e1f7a28cc3d30bfa0f448a940dd801600243cc879700921e6c2fc85eb0cca30244eb8217006a295c639925d01b9119e2fe85eb07ee1272220c2bd096604320dfc15b031714c468a40dd8a621ed202ec0dd0f321e5c3cd8d2900920f4c2fc83cd0e0e062452b805d199a18ac28c405d8f321e5c3cd8d2907a60f3406e85f90e0e062452b8545064a119c1e385f300ba0744046807b0d4e01243c685fd083a20dc007818b032a2c1469081bf0da61a6430c87090d961bdc46283d707e6237c66b8cf310e212ac2c484408e0f119c1e380dd0be60f4c02e81d100f61a9c3cc87970f3634a4024878d0bf217ac1e68037001e048c0c58b05030a295c192881f199a056c20b870688cf037435387990f2e1e6c69480490f1a21d452b832508ce00dc4618467005e1e643cb879b1a5201242fc85eb00b620dc5c2852b0c5a) (q (ReplayFast.packedGroup 6 0x2282461c259048522ce1f888a5800e213c46887a29143180c3ce87990ca9202e4688dca8d1f1e743cd868f18da31343168c4e8fbb18845ac468f8f3a1e6c59b8b390c562cb20d1c6050c061e743cd87990f2e068c7148e130c2e387c30e861b0fba386c7078e2708da1d940248cf10c561c0c6588e230caa0f5c36541a38c2e068c72d8e510c3a186c3ee8e4d1cb21d944058887041e1a3a443ce591c5a1e5c2fc85eb0a62146c5fc480b9cb238b43cb85f90bd61994298880a8347186c0d1487580ee1e643cb8be917ce218638f871d233120961a18bcc90032d945b3862b16a11b663cd87970bb62e0a0d1c6170c3a1f7436c81a3104a0864107880090b71d9433548018bf217ac1e383bf06aa14c443088591002216a430c7ef10c1219e0d0800e90c339142fc85eb0a62217628d830b18ad209630e85f90bd60f341df853106260b8e3cd879705c5068e30e81a31d11207e3ce879b17ca2f8c3158bd28db318742fc85eb0a62207c412879b0f2e0f1c1df83550942216c332876501be33c436c8ce290b738e428d83430616310a42cce710eca2852412c61d103e068e8b181a2903f17ac2fc85310f3a1e5c73f8e891c8a1fbc28d881399c6198c66e42e385c6204c36b86d51791204e3cb879b05c6037c36c8bf89017146c671480991a22292400c765068606623fec60d1c111f8674088371cd11f7e684871f1a150c368a6843f0619068e1a181a28f77348c5be86311989068e301879d0f32195432b843f04b2068a348c7230e42014a314c79b0f3218943148b808d1f1e6c3cb80490c46187c5c14519886233a438f8ce689b7188c68b44318f321e5c6438c8d0e3a322a0dec8371cd9068e03b914883431a3c0438691037a14640448e5109b60a3c72d80c30f760f441e985fd00f604641df82ab0f2e068c30d8e590eca2fa449a84310196068456744318f2e014c5ff872117a1068e0448e5b01860f441e985fd00f604643ce87990be617ac0d48583034620dc72a87df08622f9c38f8bcc8fbf1e6c3cb80530d52301a218c6611266032c56541bd8c061e743cc86570d1e021c26d80c3083e10c4348806b0c0a180c3ce879904b2195421f87df100a219c43588bd112620b440d8241051e39fc0de87e08fbf136c061841f08621f7a3fdc60b1cf51f868bb8e7a8fbf11c4237861d1c711f762fe85eb0c2e187424a47d78c163a123ddc5fd0bd610c424d44db8102136a3dac60b1ca9136e26d80891b4d136e26d86030761136e26d82590c061e743cc8655087e02043da47b9a33e090a332c6670cca01223dac06b1b661a3c6e187b5084e11b430e8da28f6b021c348806b10d6224c40d83430485136e20f84da8e1724bc4a180d112311c161188d568d231814301879d0f361e6432a844f087e384c28c8e1f0102367c238880510ce22f443f868f1c521a4471188370d96385c27582d28d23182c70d468f8c0a180c3cc87970e7e06a439e45198f3a1e643018655089e136e04084308957180c3ce879908c61952218c6030bfa17ac2188615092d12965e98cb10cc632b2233c373127d10c63ce87970e09103e35f8608875f0b2408c431b8cd2109c8a388aa85cb17243c542e39796453c5fa42b1898e0b4408d410d83b2202c47587d7100204341d781c083a312f42ce8600837f1e5434741b9898a04620cbc2b10d19062e36485a50ec1061e0f781d081c303840cb41438a92173425b8600827f18cc34441078ca60f82075c7910b221ad43aa405d80fe10da02dc69f0e7d014e02980c300ba1e643cb879b1a5201242fe85f9079a0f1c0a1805b1a0a14f4075862b0c5a33345c2841d00be018401b846712ba295c0f584b3021e0c943ee88b50ff605f4092812f05f63102075c18702861e643cb8e35020e376409f80eb001d04fe018805280b7061c0a180530f321e5c02d813f03163764007802b1049062e0a1805b1c6a1e643cb85f90bd613fc72e852b086104fe71a87990f2e041c6ec80eb824203ac3dd410780ba39cc3cc8797079a0f1c092813e80b7061c0a18053018601743cc87970f3634a402485fd0bf217cc315862d199a2e1420e83d700b6017c01b846700c2335c007895d14ae12ac0f583250a8a043c3f087dd109a22d445087fb02fa049428584d709b634546908589020d051614e82568287014c019844500a600cc02e87990f2e0f4c2fc85f3079a0f1c0068a09024606140a282fb0a16050c52b41878102014a09fc2fb05c23102054c6190371014e05480531b3601743078dba822301f400740dd882e08ea029c0530f321e5c3cd8d29009203743168b8501520f441e681110475037602e8e730152015e3078dfc80a702a402b83e30f321e5c3cd8d2900923334257862b0a820374207885d116a1fec6998187024a014c52b832502f9014e3cb879900a6310405480490f3634a4666862b01ba061c69984af0a82015c1f1840f10b6232444c878d07a617ac1df814b028e07846828aa9160a075c2c985e280a7037402487990f2e1e6c6948ccd0c5602a40c381251a6601747398dfd095e150402b83e3081e217445a87fb10be227c42480530f1a0f4c2fe85eb07a20efc18f86b105c605f46828a57027e003c0f0807b160a075408c83b5057a25720c3c05d1ce637f43cc8797079a0f1c17240dd8f321e5c66680a907a617f41e883cd006e) (ReplayFast.packedGroup 6 0x213c402843f0361213e3ce879b10ca234442783ed0c4a1884675481d93720fc42ad918a8fbf1c6c2fc85f30bd614a43ef88810c8a2072440d16b110124be01384752311221e08289c314e922063ef85f90bd614a438d85f3103b160c40e85fd094217ac24a89b9122219942368da71cb20a743b288868fbf17e42f585290942398473e89590c72251c045892f0fbe095c12a855b053a134c6d9916d04e622040138dff1b0e22a403680190f571eac003492f879a0efc189833b0116128408285fd0bd629d424e843d0ab624bc8b449479cc21c6c3cd87970be617ac2c18e510fbe158c19d8d07128e342a53ac29d00620892317c62f168d14661a9805b8f321e5c02d443188621a4428c495d8c721822490c0490f3a1e6449045198f321e5c28c492199121c7c67648dd8d1e39c2433c08301fd216608180d6904b45b46f947d5a26e20aa3d3c6990d1f182c306916d1c051a1e1a98740894304143cb879d0c7e1a0415185fd0cfe17ac250849689bf041430444a18c7e45aa0d1c8930fa9068628d83f0820b068c08281a1042a0c521e9cadf019624ea1c2c79b0f2e0e148a580de870b1b5436d8c588347068c06185fd0bd60f441e383bf0942185c30e849d05560e141aa83d309be29dc4908e1b14ea209473c44df87a212841df81a30186185c155800b0d0d0f4e30b84a103460f4c70d828f1ce10e1608286050c060e12250c95d0942086c43344a18c2e0f4c30d8e770342180c12b83531cf2128442c44ab8f4e001a1e9c61d0bd617f40d180c30c2e127430d810507a6390473e84750c62048c53b43d391ba086c10c861d0bd617f40d180c30c2e127408281a10c060f4c2ed86310d1e244436d843d0db2137c00743d391ba086c30e85fd0346030c08283d30bf20f441e6841d14ee04840c280630956046253cc4510871237630e85fd0bf2237420e802d0d0d23760d180c30c060684082861d0bd617f430b849d11ba18c253bc61d034217f42fc841d146b00b4007495d82460412400c7030db918c63ce880112ba18c43168cac92bb1e743cd8ceb0c5e32ba46ec91111ab15f421e48bf87e2228636e88530e9f22a445f46d791522352082c61d02090b8e3ce879b16222f943168be2820b186c40e83d10c2e0efc0d180c30e9e0aac2fc85eb0c3614a42fe849d0342181430187990f2e2284488843d0ab628d439f810504261b5c332847505c6390236bc79b0f2e39f47308e1f1cfe0d0c8b48c9b0dae325a082c5eb0be6180c2fe81a30186185c24e81a10bf2186c29483d1077e1d3c15588a1122210f43cb86050f3228d439f843914ea1e6c46e86d90cca10741eb8e7d005a0414365895c946b068c30b85eb0bfa030c24e85f90c3614a41e883bf0e9e0aac4508a351221228630d86170f3a1e6c3cb8cdd19c6337c4098e7d1ce21b5c3168c5704262d8a3a7c6050c061e643cb874f114129d671a84751ce124be1858e7c9143186c40e81a10c0624bc12b82190bf217ac30d85290c2e17cc53a88a10b0529d62f585fd0346030c24e81a10f361e5c3b787df12223a244d1c9a319c524be30d881d125d25664f28e7c925f180c3ce8799134e0cec2fc85eb0c3614a42fe81a30186185c24e81a10c06094c4ac8911087210f45a481a5125e0334068891c92b31e6c3cc879719c6337c67088131cfa398473f86d712b124863cd892090031e743cd880094e329547134a358c0a180c3cc8797078e0efc1aa85810e7928567228a151d1124c61398254925f030c3ce879b0f2e0f4c2fe83d117be2fcc5fc8bf5159219840658e7112622374315811b00be2f5a488ca35122238e2490c921125e2c643158b0e94ab385c2898e0e94a70fc4522d137102928d623884751c5928562898e6c93cb38e42898e60922311bc72841a383422444018800f0016187430b81a30342180c2fe85eb053a095c0ce80ff22d612524f0c60d1bfd276e3cd87970092347c3168b7a93af17cc2f589d58246160a4e6c79d0f32012468c871f193926fe21f83dc8fbb1e743cc89a68db31e6c3ee86d89377182c71e44a58f3a1e5c25249b98f321e5c6708ce30e3a336a4dbc7990f2e32ec65a871d19711f7e3cc87970fbe1a4464d871d1931229e45e88a6936b455421547dd8c3e188c3ee47df8f321e5c3ef8c949363187c64f49218f3a1e6c49049a7848e195a4d2d1911065256638e9168903b20744ac8e40903b146c40e49118346180c6d7860d22da366a409c79d0f2e204c5ef440d84ba090a0d1c40d0c321e5c30286030f32068c39e879b0bf217ac2bf84a11221268e62b86d719bd25fe3ce879b1a1a1b5c631495d8bf217cc285879b1ce238e47308ddd1cf6146c276870319ed256628b8e308db31e7436c440d8c3a185c3cb86050c061e640d1873d0ab61cfc19d81a10b02069c2bf840d12b1256e28a8029116525662fc85eb0a5217f424a879b0f2e36fc6d98da31b4e36ac236851319be338c4a3c6d722d124d628b91688f77176c3ce879b0f761c7c5a38ca10c6231ea3ddc79d0f361e643dd481d8a2a39a236ccb71103a32da2edc79b0f2e01242ed86d90c5e332a499c72b2346134a46ec79d0f362372497c62d0c5e2f6a495c7990f2e2c7458d871d162924866008b170c622f62488c52b0df5241e42c8e76834722840d148dd97ea2c4c3168bf2918f146c45948a1889e))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c17248d188de23424ecc02d0c3a0ae420b843f13b120be121882f05ad2d3e20b8402969b10fc1f04b478246139a468c8d107d92d0e2ad850d16792d062d28742967f13f41f04b3d8d4613a2548ca9109a52cee00884aa9673008400987aa966f007c7d84b3588da46e48984b31880e0f62597c46d03412cb621591cb09a12ca601183ee964f2c4c2134b25835a07bc0e68600964713b426741a38346206a590c7af099d2c7e3d98240963b105c1ef4b1b864a212a58cc41308012c4e5898868962f00f406b4b15851e0902589d16f099d0fa623683e8951b0054546483d8ab610aa406c80d10792c461ef83dd0a8e168c3004b0f85be0b52586c4cf1617101c27583de9613102c1f74b0786062c0e11382229603206c1204aeb804e11bc8a0842695cf0f741f0840709d60fbc8c184ce95bf05cc0098021159f05b43f887aa95970c2c53b4ac7803e1eb255fc7ad10620b5255ec4eb099d2aee112822103b62ae61948312956f185c55ac63b060d16b61a585ac95670bac8f14ab185aa04bc2674aaf8982046a2d6c35107a90bbe177820886ff16b41bf8186955b1ddc33f4aab8c2e0a64554c22d04412a9e23083e0954b0e740f04aa380261eb24ecc9d908012a5e18182249527143423284049523472c8a64a8d80421eb2540c2a9044129fe2a383de94ef13b41708a1694e3007c081801109561f2c0514a558c76185418349e9945a133a4ecc465084d26fe44184ce92ff090c16b88df84b20b6c10448d1884e232620389be917b00a41f7480b90161e8a346c0270d1922d603d811f038a06ca096c001026604b4454c2d5173205b2451c417005e0192346c46f07e1079e34689ad0bc504360f3810c86430aec19047df81121f7a239c79108e516e62c685b8913f197c53b41a1805206822efc7930bbd0f6e04083da84c309844ec489b856e29c244cc2b714a9065e3ca8196912f25fc02447c98f261f22449c79513d111ae235805290bf01ec504470d8f261c320e0c1e703811dae3c7876a8edb1e3c3b647698f1e1da2384c7930e1105f60f4817c8ea31e443a847558f221d523a6c7910e991d4e3c887528d1b1e54346483f913e217a406c89f10191ec641f87b0906720fc41947f5907e1fd23e3c83f0f8d1fce44987f28fd3224c3f447cd91261f323e2c8930f89184645a861090f322d443c488991922222438c8df10e11f9e45487e68f9722f43e547c391a21f0a308c8a30c21178e44d85e2909322642f1479f912e178a1dac8490769001e3cf80068f631ec400347a38f46001a0ecc1e503b1043e0f5810e85cb1e5c172418b8f32062a50ac79b24390ebe0f983ae837307cc0dc40eb86ca03aa220c1eb088126ae3ca89aa93cb0cbc8fe49b18cca466a08ec1f30239045e0f98116822b07cc08a411b83e6046a08cc1f3023107860f681e08d2f1e7434b418983e206220c1c1f1030506160f88184934b18dc8b547198f361c623c5c7970f151c5e3cd87168e271e6c38947118f361c423c4c7970f111e1e3cb87868f0b1e5c3c247618f321d82498c07d12610ac60f982b0928f0414548476f81161dba475c2b71c1d238e30b88e291bb0b64417824290970ed42f18c771095210642083b4909b0ed4426884a91ab0b64122882fa3b620ba443c61509262206019840490cf01e408980bc909f10fc516482789d6156c268449f8a26158c24f8005104b10ac409d1cb09a5127e28988668933127c2f484988f4f23ac413468788da10c2287ce590a26392215bc639056e38d43068824856f18e415b438581060a7401880fe856f04141c282b709431a8430441458106051215bc385020a1e6c3cb85f90bd60adc34f9132856f0e14082879b0f2e17e42f582b70c0e44ca15bc5f90bd614ac15b85eb0bfa1284343849d0f4e39e42878daf08ea204c4a347a78f4e0e1215bc4a10d0e0e1473f8e611b66213c28682b7004e244472888678ac64622427c1050f361e5c37b869911b91a1e1c281050f361e5c2fc85eb01061a1c14e803114ea095c181833b0a561bdc34c87df08ca1a3c28782d9005226923efc43d034a03fa3d3c1050f361e5c3d386f68d0f020c25085fd0bd6125414e803104ae219c0ce800e870b1a1c46a83848d0f0e14322808b0fbe1284427843d110e16043438e7e909f17ac25085fd13611a1e6e1847513c90e163ef84a1020a17f42f584950d0e0e144438a770e8239e472d8dc3004e22023a0c64313450e1634387df0bfa12842f584950f321e5c2fc8529110e29dc4f2864306a61d042ad89c3070a39dc72c8dbf00ea009c427842a90271e743cc89a7102527962fc85eb0a521e743cd8e891cf228541c28cdf10263374316820b16c51a1e3ef84a1020a39fc32189a3094239f432187990f2e279473088871b66009c48891890ab61a1a4d1c6a30c110e161c2879b0f2e268a3efc2b70fbd241e3cd8797009233c43158cb0903b009c8a147df8bd617e429884a10fbe17f42f58495110e29dc40e486b8e564724435481d903a0f341df8313120e29fc1c280271102396240ec79719c61d9472c8dbf00ea009c40e49318c7224c253fc51b1b7d29de488846d1b4d251e3cc879719c2321438f8ce28fbf1f7c2508e71128e2356322808b094217f42f588d51363221c24e4959936227324a3c4a11ca217f42f58495110e36cc01389111103) (q (ReplayFast.packedGroup 6 0x39542318d8b00e203e408280350442195c12c843f07a20f3420b88171ab608ec00883231c46090440d87cd228e028c213810308ca2dd46dd45418d4e1e643ce860701f2041401a82210cae27943cd87990a8230143578bc48a831aa43cd86b3178512be043835304ad1296216858288631bc44e1441180da29c2171ce290eca389a0cbc3231c35037e5eb80df134a394206fc0f9020a037c1818bb881bf107c07c8bd70f3a1e6c2f985eb08221b4c054869f0d32398473f85831cf6158c25780df05c60e3c0cb871f094a45a468b85bd096610c48d64197871e1b4c3ce879918d6346437884b31a12065c2de88ad246e46b2171c79b0f2e014c68f86ad0d5645c416a40df97ae03e420880a91cc21a7c73f85630be6107c2f585830f3a1e6430386570caa04143cb82e312ae150406f42e381f21e643ce86070caa195c20f841117ae02a4730869f1cfe158c2ef86991cf617cc2f58583087e1e6c38f84a505b2254c4188b49228e0b8c23284228bbf17cc05485eb0d3e160c082879912aa31ac2a0cb49112a1bc40198b4e895f1e6c3cc879717fe2fec5fe84a58e3e45d2208c0f9020a270c5dc42e381f200cc08284010f321e7430386550bfa0f442318417023a2dd2146c5631521043e3e3885681f326942fe8bd70bd6125415b81050f3a1e641e883c701f23944087828d0cae0a0c0f58e2d1c9a17f42fc8d4d083a102c252428d934a03e45eb8e511c9a17f42f58495051a2fd4252428d934a03e4146864b1c9a0f5c3d287b4851b269415b80f9021e39342fe81050bf20f7420e8bd90f3a1e6432e920913661ed2087cbd7134a0adc07c8e511c2638b472685fd0bd612543ce87990bf2118c32a83dd0c6a107472d91511b4e227c14782e3108e150207ccbd7021e39c42fe85eb134a125408280f91b6624441468bd917ae104207cc08101f111ae21f865c882308c44f040f9821e03e401884108863065c4d688ec88232f5c2fe85eb134a12546d98911005a0a366d98e711c7217f42fc83d1083a355c08d83dd0816118c49f81031b0d03e65eb810f1ce2269407c8db3001e244415b85fd0bd612541e383bf051a39fc4eb8355086103e65eb810f1ce217f42f589a5092a17e407c915108c610741ee40f98bfa2f5c2f589a5092a03e415b8e1f00ee04143cd87970bf20f341df828d1cfe0d0c208860708d60c4c37b85850a5511ae082822488230f442fe811d006e0adc70f879d0f320f1c32b82830e0a2e12146c1050c6a0c1c3fd410f934a17f45eb85eb092a17e420884a5083a043c23889f10cca11b43308da322a200ac04080f9102e0a2400787ef11d60adc3ce83c7077e275c49583550c5a0d0c5e74289820a18d418389ba821f17f42fc8bd70bd6269424a8411094a107415b81050f3a1e641e883c7021e18d432a865708c60a0c0f5c23117b1043e23585fd0bf22f5c2f589a5092a1044252841d056e04140878bd91c52386c252879b0f2e211c25780490c3e33c2087c5fd17ae17ac4d2849508d626c42fc8411094a107401b82b70f361e5c1468289051e07ac423805f00c2177c257804919e2043c30f91511b5d12be4d8879d0cc61c7449084af19c907ae0828bd8821f1e6c3cb878d0be60f1c0248cf1129628e40f584b3021e0c942a287db0e0e1fe41da817d06d604940c38a988bbf0a3c01b879707a20f1c5d28dc30cc645441188d930506382c12e8ba688d717f45eb85eb134a12543ce879b17c62f9430f846a8a831e645f3879717d21c7c38e8bcd17c212be4eb81a9001d11ae3cd85fd17ae17ac4d2849517ca1e645f382b7020a11aa208c9a50bfa2f5c2f58495056e04143cd8799080e30042368411103e2f9c5f2846b9c3621d473c8635060e1ffa208cc0108da17f45eb85eb134a125415b810513622fe470d828f1b5e00c411084110092300c6034411856e386c144828d1a6626c43cd87970f1a17e41e684af0cc6224c67888b7117222bc4588541107e233c5ca84110bbe00dc614846b09e206245d38a3906d20c944264c079cf20f1c1df835512412e963ce83d1078e38a46b1828f1b8645441188d930506382c12e8ba498071e6c3ce8ceb056e04143cc85f90bd618d432a8657060e182423186a30d3e48242948c2519ba1ab436a8e80980338d45fcc5fd17ae17ac4d2849517e91986332879d0f361e5c6008661180d2fd63ce879b0c421894600866519d52f7631b8a7980fe29e25ecc02d044112963ce8797094a19945ec866117b92fce037824097bf01bc1a188dc97b7008c5d04bd7820a1e743cb86330d012f56319867e97a718dc21c4bd18cfa1e2a5e5c32d0e2d2f26042800e977300d41124bb7855600d41608222976710541ef4b478d4615fc5a34ba1914a0fb25cec0ff01ee2e6e161811c952f0a1454b4b9988da109a5c9c7d505a92e16102820704b20b6c4174b8383b60a9407f4b81a326090a551c02115452dfe2868b7d8afe048c59e4b7b86160b625bac08101f12dce1ba82bf07a92dc630a840096df35fc6be83d496db18ec15391e896d7464c12048d1804e23425b4c4b908012d9e2e8852c911f223c3b64b6589d613425b1c2eb040d2d8626083ae96b7145c5ad4acb8a2e2b2a5afcb1f10d92d7618182d896b70c2c56f4b59804212aa59bc023166d2d5e8ab87aa96ab11fc58c4b53880e0fba5a8c7430e7e) (ReplayFast.packedGroup 6 0x29431a80f90d361cfc39e86cb0d9a0cec2ad84eb05b645ca07cc0f9014a187c31a860b0bbd187e31a81050c3e182c1838e808c3f01dc31a8053050a1e743cc87970cae195412c843f0482206c40c914722ae45342ad87d906762dea180c0770601029605286871d1213242f5879b0bf20f341df852d0626145c18588970c3e3192343c0a50d0e39b430588371d091c16082879d0f2e2f52343c0f90d0e465431a8053050a1e743cc87970d360ec432a873f0e7a0964123843f0ab6385c8a6807716bd1a1e31a810513450c3634d86cc81f302944d28e5b0c6a1c143da40a5878e0efc38d830d014a08f41aa80f889e318cc30440f98c1603e2180cb5f084d03e64d2823d00a60a14082879d0f321e5c30683011caa3a0403b80f90eca39ec319867f0fa2119421f84270cae21b412c8b1e86031c6c4d285fd0be617ac41b83010b0606643488203241213c46fb8463082e1f4424a8df30d0e37fa348c79b0f3226cc1eb86d086031e743cc865d07ae1e920ccc30103310b8e04082aa815f1e743cc8657015e1952052c053014a0adc31c82e3076209248f3419983321a444ed45298c721f7402942e3814a18e4029879d0f32269c4d2871b13ae0294029893110860b8c0d743018f3a1e6c3cc83010d221c746518ca70c5a2d2a180c799139a0c043168b790e3e2d12180c79b0f32347438f8c9e85c70a7418040a58e36269402983d1077e384c713860b1c461f6c1558e1f00620b8c0248529014a01e400789d70fc2187c3cd87971a3e1a4465447e1878e0efc1aa45298e3617f42fc85f30bd623ac24a883708da160c294889913711f6e4d28e13020a1e743cb86330cfe119421888eb106e127c70b44318fa210fc3cb8633020a1e7433f846507622694709871b0f361e642f985eb078e0efc2498d9f0c12201434e886906aa160c70b916f0ac6134421889cd09d6183430f86d11bd6080c5bb47cd820a0f441df82ab0062088a287c0530f3a1e6431c850f0cae091c3e6450f8e36269402981050f3a1e642f985eb0c72182432b82470a1e160c26c83de8f9b1a443cc87970f991a3e38d89a500a604143cc87970be617ac31c83b30c12091c34e85830a1e1a443e6450f8f321e5c63c8cc30e3e3302186c50f0c16183434784c90fc20c3441b8e030646388a186c60b0c1a1f6c3f78053050a01dc8cb830c8d1f182c30687db0fde1c6c4d285f30bd6160c3fc85630d1d1fe63ce879b197e187c65e468f8e36014c14281050f321e5c1e383bf1bf20c8c01a83551c2e10046408c7f08ca1a3a3f7c71b134a1e643cb85f30bd60f1c1df8e551bee20dc191858306aa31e43e6cc810e3a31fa287c71b134a17e42f985eb0c16143c3ed89a50c161f34029828500ee091440d9147061a1e343f0856308551f6e3cd87990f2e1f6c30f8cc90e3e332a3edc79d0f32012438f8cc4861b269402982850f3a1e643ed861f00920c3466247db934a014c142879b0f321e5c6648ccb061b1c743b2830c8a1f395441b85830a5226dc2878e2c8f9b0adc38d85f90be617ac71188370b0614a444d89b68f1b269472c81050f3a1e5c2328bd522c51c1e6ff8e0710b6382a382c105060d037e029879d0f32269c401405380a618dc06f84de8d5300bc201405381be04144ae80528ccb18e4139807d04a5198603b879d0f3244d48bf842b229a1994330468f80ee2182330c24108d709642354627806616122a0c8cf0f3d03e6024879b0f2e187c1a18ca880a703e40828bb900a61b4c4e1405380a603e406f81050c1218d45eb879b0f2e189c73f8e5b1c523a2403b80a914161bdc73683030a1a00d42a08661228e1a3c4ec84711ac6370c5518081141237a2330c79b0f3220c4330468fa28e220c331884f099d150603b879d0f321502313c6271c4e0d0c02980df020a182431a83c7077e0d5434784c90c161f82347ce590f3617cc2f585831cd2158c4ac462780a603e406f81050c1218d43cd87990f2e02a450586f7060614343138e131c2e158c2699169110a20cc330c2d50c160b6c36689a08c4f037c07c80a9020a1e6c3cc86271c92182c4a08e548c4f037c07c8a0b020a1e5c3cd86f70a1a0c0c0548bd70f3a1e6403b87ed1cc20d0c2a0c8d511ba0b643328259106219748a384db887e198a029c0f901be04143048635078e0efc1aa879b0f2e393470d8e7900a639dc0548a0b0dee3974181850d0fd9014e07c8e7906862f5c73880df020a1e743cd87990f2e1b4c3b28035195208840298e7306821b2c366843f137a080c32e44318f3a1e6c31384da80a7182c3548e771cf21d9402943419ce639e43b2834108c6029206fc0df01f21e643ce8607020a00d41108bb90cae0f441e6826f0476105c21840df81be1504330868f0c16065c14780811b5d1a3e06f87990f3a181c32a8657020a03e401a8221078e118c1e88283046222543308bb90606150412c8797001e182c0cb8d83051e2f7c03788dd1b5e39e419d80f5033e1f62331c077084d065e307860b032e37f2330c661020a03e45dc86991385198606f85410cca1e643ce86070caa10fc07c8105089e118c72a8d8b00e2109c8bf8bb90cc200d421846619b16105c6ad801116b1177e3478e228a83150407c810517720f341df85df0d320c4a2efc0f9020a00d45dc85df086310c420145df8f321e743038655089e))) (q (ReplayFast.packedGroup 6 0x11ae61789f302522a1a220ccfd187204bc527443196721fc40b443d182b22bf21e6ca6702b225d21e3ca6102b625a21dfc69f23fd0ece091857f03590ec651684d08683190c1a9825481e3070422080f1100d0c8e14288d485c713fc1f042b78c8612ba146c34311a90a2603e80bc8493020c12941bd972a21220d8c035044506668b784d0832f01cc06b4105838a047c0aa40ed8eca24ca06fc02b0b0902be044857d087502a65748ad902be2622052c08b04a9028e045825680b7101c2378027227e201202bc0350805014e1368204809300b4118806880731e743cc8053134a00e420380491c9a015c31c805b1cb6195c12380a50bb618a43dd871f0c5d016e02b8639020a18244d2804900ae18e406f80a91cb20c8c6fb8e4d00721e6c1e683c70d36395417c870305be029461e8b2a80af269402480571cb6393402d869b0f69016e02489a500ae396c31a84de80af1c6c4d280491c26393401c879d0f360f1c1df86250c420d541a18ca0809302bc05180570092016c3198105032e388c18384311c5102be471805a8147016c02b88e31c35015e02d86330092015c2328053050a1e743cc87d1015e195a02dc039080e016c1ee80530092041405186090c6a118c01a840300ae17f44d285eb093603cc07683df001e177c42187e1035d052603b80f9a32e198a051c039080e016c1ee8463087e014c0248105006a100c28680570bfa26942f5849b01da1194142879d0f32181c32b825906020f7c6ba800f09d6135c0388b271c2d016e02481050072101c0298035080626942f5879d0f3217cc31c8323014a182432b824700b6028c07c8dfd033213742c140f9809200d40828039080e100c02d86390c1206c421f823d0c1a065c7388e7306821a6473b40a387a20f341e383bf0ffa39e202dc639020a18242fc85eb0d3e1a8c29640578072101c08280350801012602d8e3500920a24722404980b638d402b87051c720adc01c879d0f36182c31286211c7a012467580f90eca1e3202dc0570e0a00e420389a500b627c41f2846d0816355c1ee84630146192c4f080dd84620812051c05307a20adc02b87050072101c082879d0f3217e42f583c70cae182414182310f9a1b64378853080b7014c142879d0f32016c05186570caa02be12c843f0601028e01c84070146192c1ee40a38c6a181c02d807700ae1c1401c8053050a04143ce879b0f321e5c32e843f0602109c432880908c602bc12e80a3040a08c410586f901ba39c42878e7881bb101c20589071ac6355c3b28d5e815f00e42038d83015e102c3188d71046234e2057c60d1b05028e31a86070e0a00e42038053050a04143cd87971bfa1c1c0de863080b7015c38282b70072101c02982851c360f74231843f1aea01c470f86210635015e4d285fd0bd626a201cc05b134a1e6c3cc8e4d00ae20dc72e80391c36028c30386330c6a1b2c7388e7909d6158c330917a8147269402d8e4d0072386c03b8057106e39740298285020a1e743cc83b10caa0c1c12c843f1cf209042b1919e8073016c02b88371cba26947268105056e18e419181b107660c1c6fe843f08c6096473c8d830d1e158c0388019082e1a442148d5505b6218c436915b101e1ec405180390401015e02d80530f3a1e647398057015e18e41248656815f016c7398057134a39343ce879907a20f1c70d80dd029218cc38284930fa202bc32b84651b5e10fc6c182830a3220120a4c05700a60f441df82e281bb016c739805700a60f441df80dd0e0a0b8a06ec9a500a617f42f580ed092d015e4d2805b1c9a015c15b80dd1c3605244288e3500520fb202bc057047a065a02bc05b0f3a1e64146846508d6118c32e827f00ad11ae02d8e1b134a39340a480771b06015c28c89d908d62cec6aa451980b6014c14281050f3a1e6c3cc879710ca21b440487b317e6096432b82050c0e18cc31a820b1ce239e437c850f90b639da235c9a500b6393470d807713b200846aa428d806a016c70d8105080a100420b805b1aaa14344d28e4d00ee003c14684631b0600440108123023e1ec472e8dd9110a2c8a146c50d134a016c726807700a60a143ce87990cba0f8412c84eb09ae090472e89bf1035052603b8053050a1e743cc913522fe0904235866281bb2694232870513e1016e305805a814b0c8c15b89a500a604142fe85eb07a20f3411d88e3053a083420b814880b7016c1468639134a029405480df056e0c8c08283d1079a182434c8e850a1e03740cc428d8a52016a054c2b7015217cc2f585190b05016e05289a501f2016c3da41bd84161be202dc0a5037a1e9402d8053050a1f6c3ee828d0fae082c0cc47d7860638a403b88d4851b1e9402d80f9020a1e743cd87990f2e1be437d86a10a1a195421f87d70c1639941468e228fbb02940de87a500b603e430589a08fb702940de87a500b6269408285f30bd612842c147a581f204143cd87990f2e0f1c1df833b06aa1a7c39e86f70df2156c2bf850d060645a48ca468780ee466230fc031088906f605280f9134a014c082879b0f2e17cc2f583d1078e0efc30386330c6a1be4155803104160d543eb81990b0a160a07cc9a500a604143cd87990f2e0f1c1df8699128e1bdc36584eb01f218d410583550bbe066450c81bc8bbf17cc2f584d50b0503e634c84de814b1e6c3cc87970d0e) (q (ReplayFast.packedGroup 6 0x300c275842d000a0f7420383ed0332214a601d20f17f52f8e5fd842d07c201ac6018c01177200d4504889917ae16045fd84850c3a10cc23284c90bf617d42ad84eb0a16134443e8609001e202434c81a717c636340518d851b220a1442d4b0386062c0c1004c0987960f141e783bd241601b46cc4c0183e607b40358be710063002601cbfb085a300a603c51701d930166b4806d1b29300e0f981ef00d602ea600ce0d00de35da5fdc06b17f6113c21c4bff8c2e0a7c3414bfb83e607bc0358645085e2fe405d8bd697f307cc0f6803101ed2f5e5eb8d7300e635925f1c06d17c52bfe0f681f118d22bfc0ac8a4897eb07b40f8898f02be2bc25f1cdbd099217ec2f683cb03e607bc1de852d0626145c1858be297af01bc0368d9c974f07cc0f681ef03e22e9a5dccd7700da36825d3c3cd011e2d6244ccba711322ee40f981ed00d62f84036880317ad2fa60f981f100c52f9e0f981ed17cb00cc24380f697c724ec0478a8a97af15f46d44ba7974e22625dcc89917722f5a5f0c3cb078a0f3c1de857d16dd2f5e44c857d1c292f2e0f981ef017122665e5889917a72f4c03b80751b392f4e70880731b4922665e581f317a6369403688991af52f4e5e5807100ea35940f9889988c622625e8c1f303de02ea5e5c1ed03de0f141de806b17a22f2c03b89d31c292f2e0f681ef078a0ef472389d382460ecc4e94bc397962f0a5e8c06b0062201a5e7c2dd05ad2f361e283bd06a9128630984a0979701dc0378d7a978735cc0388e1097730f2c1e283cf077a01bc2be8b6f174f07cc0f783f6974b088c5cac5fb0bda186c30e853096f32d5c16c4b7781ea3592195c32b04452dce197832704452da6303837506f2196a07ec27f041103ee07d800901f916860d585a1030d2d7e0318069098a0eba5acc91d02b22402299c02708de22ca0dfc2bd096606fa297c5330bce14ba5a7c5d703c12d2e22883dc9693153c2a38402968b17942f8849a84f709f413b82fe84eb09d413d82fe9677120424889d107aa1054201418b86f2062a596c44f0c6e0f741f086090caa196420a84130b4a1afc13e83d50ec2120c398843496570214243843893a30fcc4e883dd0b460f7a342c4050d061a1431d86f0964f25645b48696858b0b143f089590fb52a06018861715012c964ac8697098e019a591c1070da12c7e30d9200962314542674ad98c2e00b411880dd03d62aac10382a7150e00e254cc4c5023504d60b98134952321441f64a87805a29fc198820694ff018c0dc804894e3095412b826b04ca28b614d82fe8c5f09b43174a198fc209bc12949a184de1962317c25304aa18bc4d04a0b8b921ce43c349f18aaa15441ef49e187462442052c08b0c8a2694104820504aa0db405249db8ba627661cf878693af17141ea854914fd27460a185cd07be151c1ea49cd87c210ec1ee854f0b8e166c25b83d4938719144a3876f080210140e8c5c503a126fe260811c936309bc32d49a184da014c4d089b1041126f62b18b2c9377021c12a45418a821d424dcc009136709541298205041226941b689b293630db44d849b78c7e094a052c645014a094c4d9c39513630b0417f45ab8b56061a4d4c5a7030d2696104832f040908e611c8206934309b4029832f04111f6e01a87da92db040c027495989861a5a4abc3790fad2556118894a92a700c430b82a90449252e1028375040d252601a84048fa318e413583c304120de43e84947811610e24a0c56309a524fe25a849a92670ddc104492b8df21c042a587189243174c3c449118ba62f42483c0c9009523ae30e8bb891c705cc02848b98ac62092449c083053a00c431f8617112605121b7c25706de094a458c293059e0b2c110800904a522be14f82528f3b1e740b648ad8c7e185c34441d18a92074244fc471085512be321829f095d21d630e803510e9226e5e586e50c1121d6110887504ad22661398288912f113420a83d4912b022c322861d006a028c449c22110eb094c1c98863865220da430c257106e094a427c39d108717440f047cf8f9e036241fc63f053e185c41f8843108f0e5c0f048438c7e0a7c0438256907f17542eb8688814b19140524837858e0dbc17f481f8986107240bc221043a180c1c98256900700c4401480f83e607c4016823100c5201e0f981ed10070a7407a47ff80e61ec23fec1f3129207b448e87fb02b20f4c1e583bd06251fee0f981ed03e228c448080cb13251fe61bc864d03160f823f7c6570cb20de42d487608fc312e433987dd858a1a5a3edc61d08011f5e30187d18cb61f3632b87bb897e1a5a3dac29f0c2e095c00482248f4b05bc1f8879d8fea215a3cdc5470f3317341ea47978af610ea124c11d022e0b0c124478d810a190421d47078a961c5a26ac54709aa14b2382c3370e311bd618f86ad0e111bc62e7839f0dea1e1a36cc44f17a51a46168811c8d1f1a7c8dd4661853e1992318c46307b918be03e8253072a0952314c59d0b46139a300c0bf01760b2408d44fb89f617f60aa81510bf30cc48e7403980722dca2f9c039162117ae01c8b248b5b00e42d641d1807207420a1c0390285177e01c89d08bb700e44b643d58072180217fc03907a90bf617f83c105f914a61bb82fa8a331a5c162826984d2094a287c03904a60884112826906520f5226fc02707d9135e2ad84650879) (ReplayFast.packedGroup 6 0x460c1f649ab850a1a2222ac45507a9269e0e8843c93331ebc268450f8c72143a468c07511a1252600f8c44922b08c453f47a587260c4a299c0750a651e4e01487a48bd701ec2f543218f260c82466c07f18a923161188a868d0b185434248b7901e2b6244bc413112d21d643a88ea915b273421c489580ea2baa256c4b509592036227880c8f7301dc3dc4193801a064a070c08101c11a3e31d868e902f0a6c40b4249989a0922294c89511d505060a0852881631e4405848938c7231f2192c33706491c26018870890e318dc92b48638a120f7a403c63f17fd200e13788628f9302145f247b580fe26e23cbc89312a513562e284d48e9719043cb47498106201a39cc08310051cbe34f91b68deb18fc3da46f3853e22b2376c61716d914ee322853a83870e640e140b786f602da363c5510d8d1ab60428be68d5718744a44691874a2d3a02bc61d00ad19de2aa87048cdf131c3484341810e0d02316c3991415028e32280a28bc7156c28684e88b3f09bc104456184460894117822d145914f619a81848a77022c21d44ad896e0f72253c51b07dd110e3b085ef0e310e1e2cf8760864b154438c42bd8662052c17d42af9fa63fb42368fdc83cf180c22383dd096e10e20e1c7390b921e220dec1e718e217b40f681ef078a17d41de87370f0e1a6435086ed0dde1b843b08355010e06b408f86e903860abc2cc81bc855f17d42fd850b03da0abc57a85b315e50abe0f681f10d563a0c7318ddf0ac204a44ca41c383da07c44cc8afb02be2b8a0dec7930bda0ef463887370f0e0f141e5869903de07b41aa8087035a047c17d85f50d4217ec28586ef0dda1b4c3c481e703e6078c0f881c3095a110c48f8995094e15140de832483870dac3c981f303da078c0f8866f0cfa0abc0e188f3132626144c18987057a12cc29c831f070e212a256c1ed03e2263c56981270d5a377a0e1c36b0f2607cc0f681e30a8a0c9446288cd235222740e184b3024e2452221c5ed077a31c439b8787078a0f2c34c81ef03da0d5404381ad023e0bec2fa86a10bf6142c3b086ed0da61e24303860503ce119422189a70d05110e3c981f303da078c33882530ca2110c2a28325118a2334467889d0f92129c48a4325864a151429e86f515a9110e3c981f303da078c0f888f31326263429c842108850abe0f681f1132e2be40af8ae083cf31c40f681ef14d207b40f781f31212079c25984a714d6320c53241e783da07bc2f18a6f0b161e4429d81f3121217b40f183bd095a197c31982af0cde29ac0f385b314ce18b433b87870e6e1822316c6330c26315a157c4ad0cbe07b40f785e314de162c3c8853b03e624240f18a650b6a0abc0f38a6a8bc71cbc4d542af83de07b4532863303e2257c0f989090bda078c1de86710cda297407d82af019a34bc30487370f0e26ac4388dc10dde1b845378db70e961d245308a6d070e2c6a256c53b03da07bc2f681e3077a1e2438d872f14de1e442c586f314ca16d42f1889d135a23943a984ad06d20d943538a5b14be07b40f785ff079e1a5c3168a6a8de707b40f785ed077a1e243978a6f0b161e4439b86350a76078c4f288b7113a16cc3798a6693cb07b40f785ed077a1e243978a6f0b161e4439b871b0a76078c6428a670b6622744728753095a0da41b286a714b6297c3168c8314d518b60f781f303da24242fd83cb0e3229b431689e514b1321631a86f38c1217b41de86770de61e2a4d5c3c50bea21c43b0462d8c5a26aa641c5ff079e19bc34b4c818d3e47ca63fc5990ea921c62f683bd0f121e1c3a6c69918d512b62c5874c888712b404b879f10e2110a3fcc64f0ff208225b2cb6502a131f6137825098f701fc21d4c798a262b9a63bc61b0c1124463a187d90d3e2442638c1ed03de06ba637c025136931b6309884498d7184c2784c698d4214942744899891a2262632c3cf077a185c1554c638c8e18220f3c2bd0966079a58dc5451635317e3b286de98b718dc03f84570875204e409842898b311c414783008dd307b40f8899b15ca057c57e453b83de07b40f8895f0a76151453386e914d9315e37686088dd317ec1e586e90e2d31562288a7908762cac2ef83dc87d311b41ef83e1080e10fc8dc83e898a72d241ea4c4f8b8a14aa0c4c3310296154c0c44709853a0882334c28f0cd114f629e86ab0e11251e3228946816f02dc2d546c786661b1c38c4c4d85920472623c5010a0a0f52622c07508e210ac60b8865007a463c06b4c43880612dc2024183830615342a984e0987f0dd417b4c3d8c6a1d12614c43b096a10f2612c6350d361d5c3a14c2184fe03f423186590ff2196a354c4170d51305e00f847113690556416887f05ae134416d84eb02a9300e2ce83df097a275a150c60709d10a56150829505fd2cf630386cb06661b3a0c9c193017d26e6228843681c309cc332893108c60a2407080be90c718e44dc479b8726082443182068c5312d435186290d462cf43cd84e6913318f421e48738ac613448d18728901b1b642e3843a8cf31a6c32187570e861cfc8ff83a30cf20b921c1c03301ed0d161c18345101a07620ccc06b03da07cc0cc889910e6200c5e1487380d607bc0f98872913306645e985f50bda2264264806b0b060d041398bfb97f601b403a8d7a97f736940388d6497c746341f6419997c622642ad8bfb08ca)))) (q (q (ReplayFast.packedGroup 6 0x38d62cd85470b8a0f52716ce2d07bd38c626186548e4b158c39243398ab20ce438b41d183a211340a1843c9c5b0f840e884e69c5307240a84859a37a2162713c2f5040d2abe0e28aae8c53215c4428628852b020414a4a878c362a1a59dc0331675245601689149bbb00b46ee46798c8619e26c5c0891b15207603a881c9943185465041eb805a07aa471c01311c515ee320857a918b0f244624c0398060f8264dc083193537a630d8de8892300cc2484c558c2e3152140c63f0501203631b880c9a1b02246864ca78112329a138c08704e11e5e3cb874980621d22711c1031275387e0e281aa9c370cc417c4e178ab606d2709c1d30369380e0b68e0305a921be018886e822300b40884e0f853e185c1104ab994ea1c240a28c9b07262ae250cc68914321a02705c69b0c6a47ea699c0350e92020c6994e099b46448a6fec7570e79326e30d8031053a1d2464d8dfc9c0f121438a4e0385b605c40a9462f80fa18ba6ffc639028937f6384829d1bd221824d3c085090e00cc4d34881890e2202675c03319d5334e0428cd29bf31d5c90c42eb8eae195a11cc2eb047136be34d8dae9bbb2554407823101ba09946ee4d0d8c823432653c641194d135e3d888b3110a135a6fbd04f03d63b7a6f9c61b077d24f649e817c9bd7081c104822f04e937a618882a5044937960388f589bc3158c2368b1a9bbb205c17f4dd9823e40926ebc11f205534a634c86d7a2ae1b5c16b8d290e5131de34c8c76926b0c2c49a4dd38eae1952138c63904e20d1c12a4dcf859a046a6c5c6371b150b963028757184a1cfc3eb83bb05c9322e645872a9b9736fc83e43a5874a1e2a33cc00d0cf2095a6e3c69b23fd370e1858517142d36fe31a83069b7710fc6d9c2590cb135063ab8d41184936be3ab86ce99df158c62f8cef09a536ae010817302d9369e2ad8c249b4718e44224d9f84de08126cdc63304de22ba6a6c3431a99365e0378f28837726cc13783c5079606ea6c9c06f1ee926ce31c89b29a1f18646874d8f851e09126c5c47909060f54229856f0875361e080867a99bb186466e4b7980ee0d0c5bc46678cce1caa6c1c56306861a1a335c303101219aa6bfc077085526ce006826f136535e62b18c1780ea305a3f7c7ef041135d631d89a29ae32b8417b4d6d823e40f2693c1231a4d269e20089a7080935ae08f904899bf337c37b4d67823e410a6b1c74f18bd357e2d3860095f3145c57c8b7a83d7203c0f54d5b853e18fc43a4b2b8c8248024d3c6ad090e269c5954d39839a1802317cd390c5d355e08f90109aab047c8054d51823e37526a6caa3103620c44bf429585fe0a541a6824e9a9315bc21b41eb92aa07ac11880dd0446081c15f839b16e60bfa6a2cb730071337637e86f719ba1012317c63f0c5d350639e8d3d87321e2a471c02111c534e61368bca9a6b0bc41044d33853a21d2383c6cf0d960ccc3834d298e8e0b6c3674d27823e4102692c619077d348e170906692430e8c33e89209a3f0cec16c4d1d86da0bea68dc2e105a934661428d17860623aa248c52709221012689c47121a1343e293848f080934362c0843a950f0a4c14d8a869a1700847524d07822602ea681c0251a030a3c5b54ca189260aa45408d0119422dd2680c49305522a045ba805f080133de0b282d899e7047c8014cf18a2e0c2c40084cf19df220c4604ced80423aba669c6ad19a533ae24386ad138533a609c815f099d0c8e005832299cf10f466d843899cb047c8024ce3804a1ffa66fc6fd19bb0e7c4904cdb885a1f6c0e886aa99af0c2c62f4cd58a3e100a669cb2b090e1f6c4d386aa865b0cb438c481d88de2072668d1371909333608f90189997047c8184cc9824643aa663c12320d933161a182449987048c08f903a9983048c08f9006997f047c8044cbd911213ca65dd13f084d228645084a6996f1dc43a2466b8cd61c0265ac8bd23062c42414c7e3105132c603181b900d11ef63de88e6995f13b45884067880e019a656d18f01a932ae381851b061622fa654c51b06161e4a653c5810879019e0808066994b206c1214ca3844a0ca41104ca1859a3252335c7630cd5327e2ad9172993b08c4540432384460884181832299370c3c1124c998a2a471c45e4c978a260fba64ac221044a0ca411d4a29861628a2646c2e10271322e41988d8990700a4641453d8a7a019a644c5e50be21252643cc2900c5321628a802907e1320e28a8c7da30e2c4262bc0290f5e2c4245ec5151179315614f8224988b144c1f84c29a3ea06142ab806697ff0bfc8e985fb0a552f9e28686aa97cb101c23287da955f02e455780be96db0ccc38c454d866215348e74b4f8532087a570c37706ea2b841e1837706ea046c05c4b1b8a2a00a48c44afb80521eb257cd167099d2bae172873e95c70e8c37c4ae1817e130405c445587260bfa225c44b08a92b661128ab904412b561c9839511d51e6621e8c290f312a1e17f830f150d2b4e0168a87846a088a53fc4a30b71279e6078ad102b6279a4c2c98515ae05644f6498582ca057c4c24a6f843e29b61d081e094d707c40f7814e86df0e8c3c44281853e0dba13cc28104f20bfa52fd18102d929762cd85a3087529662a88710945b0b7c18582d49417139c2e285308c530fc426bc4d709a515ee2bd874b0c5210f24f2c86d085127363b1872a9373) (q (ReplayFast.packedGroup 6 0x242c06889088c9707b40f780990196025c52d43018506025c8ca428383e607bc492809d1219010e2ff83010086186c141880f0bf610741e9864a8603010c53585250d560f4c1804a6b8086186c1e991f322e10f4e350869f22e10c0601a80430c3617b42ff858509e2126a021c043006216140218031050609641e581f303da0ef48b8808122ea03d407b861d050a11941898a090446080c6df85ed0bf614b41de83cb062607b42fa81f10a160f8421f898507a60c044d1cdd105c2394a42ec081035920f66d28d4b082235ea3fec5150a36399a26ecd4b02e63742233c61709e10dce69d8adf1b29010e021919704b217ec2f683cb0bea0f3c1de831306e600d430e88eb050a0aac31d8a55134614b450486ab0a1611941f0843f07a60c0472b8e471ca62b2c6e843d39c4a38547108acb1b910dce1de83cb0626010c8cb82590bf617b42ff83cf092e14c41b982850556319431d89a309ba2f4c141880f04b20f4c6ae8e251b7a399c12085150ffa206c01e8afa87a700a440781f303da07c4185851b10ba119c4ff893b07a61e8c01d8d3a89bb17ec2f68531077a0f2c1898bd303e607b46d08e3f1c1a38ac717830b0a2e0f4c41e437380860a0c4078b3300160dcc535861709ba2fd21b9c5fb0bfe10742f68531077a0f2c18983731a7636f46d6830b0a36102c6244373972a11bc6a583731c952e562f685ff092e17ec2988b95077a0f2c189837310ba39d2599c5fb0bda14c42ff8497077a0f2c1898283101e0964112841d0c2e29ac599919b07ba2e5421f83731cde386462c8e4a972b0ef41e5831310ba3572599c5fb0bda14c42ff8497077a0f2c1898da51b7a36c45e8885c94d717b42ff8497077a0f2c1898da11c7e383471b919b06160a3c5e3464b87ba192c30444dd8bf617fc20e8e3307be13f43058e3a88cf203c89b84671a76008c1f7840b1b59119e40780270d1a0fbc6a5840b1c950dce2fd85ed0bfe0f8c2058497083a0dca021c3cb077a0c4c006800917a60a0c40782590bf617b41e783bd008629ac18584dd1b4a368430e88eb22f6088c14282ab0a5a080c2334a6b801a0024141880f04b2357471f8e250c3a23ac11182850482080c40d8a6b1546378a26ec00d00122f4c141880f04b217ec2f683cf077a0c2c5998b950a5a2e941128203050a0aac233ca6b0a1a119c6e48adf1a85119e46e824106760d0c40d8c7108ce13748d94b3386160094141880f17a6010c12c81f3166645ec7068d4711ba0cec1a18c711c8615fc03d8e2f1aee145c711517b86160034004880f04b217ec1e583cf077a07c430e88eb0d56088c14282ab0cfa11941018a6b0e2e1b5441e8dc902e6350a41ec8dd04820cec40d8c71228e20f236aca0313fe1b545034b33801a00244078e2b1a96187402b8223080e089c1018a6b1ba245ec56dc01312731f0c3d140438bf617b40f981ed0bfe0f8c24b8531008624e42378e570616146c1e949398bf617b41f1853103e607c456d885d1aba01ec6c6810311fe056449c40438bf617b41f18531001a07cc0f88d3b1b7a0c2c28d89ff12762b7c0218d951666080c53551a38d1e45c48cfc6a118d5466e8cd8e2b17a238da8cdc46f08ea393a8ccc15b1165465e4e991709307057c0b289829b6f2cfc3058db6a32b07b40f78a8501922992452c8a509bd464619d87b8a3170c2c5ef51718bda0f142fa83bd06aa160c638438383e607b4249838297eb17b40f681ef0bea06b42c1917123e5274e0f681ef078a0ef44e94adb83da2fd456d518783e607bc00680ba97a311b42388da08507461c1e783c5050601ec5e85187879e0f142318282a30317b40f681ef0bea06b40d583530b0545ee4718dd0a2f314543e051779ade18346c0437383e607b41b9492d979a31c2233cde7154635821b9c37308ce24b4068891688cf07cc0f68466a2eb17b40f981ed0bfe00c407a80f7055212528b8c5ed03da07bc2fa85830e7606aa8b6c5030a0e0f525e4c9f10cee2db4103402b80562f228b5c5a30a15459e2f8841ca2cb27c438b516396a208941d082fea2c3081c41b8208a2a7021407f514f844a00b411d4b5184460b0411245538c6a2d420a5c55302951dae166811c8ea316f438f876b14421d428a5c07f001d0c363ab830ca293039403151438c0619528a0c1870b56169c1f042c985920a0a734c39b072639a272ec3130c360882263c4c71cb944fe11b8204a27b169c285513388b20f72897c517099d434630e81eaa07b2c4458588bca03f0ddc0c34f85871a0762744c06f002e1e8a22ac32708a933de67b87c095530a5c55449e783f60b5a4c2c98513cd052e0a581849d0b190c3a248b18c7e185c45886809d07145c28a906898a7314c24e4e818c3618742974a71811619145384e7f859e081271cca5d1c7126c631c89b09cfb022c32282529cf71f5c3044e7990ca39de404885a9ce747740b74e7188ca1b62736c52f0a5a15242004265845a0992734c63904ad3996018821c9cc3131c34b4e5d85a20462132c2650409396e34e800b1c5a139272cc69d09cd395616a882b226e129a728c5550e212ab634d86cf0d9615541998716897718542478aac81c702ec25d80e30c0139360b980130271392632c86551c8b0df42d287609c831a7427e84e49c7b1814301843b09ce13a42d18e398a8e1e625edc40b17b5) (ReplayFast.packedGroup 6 0x18ae0f981ef03e225d448089c50ff602546b241d790ba1aac26a83e083ab00ec8f584aa837f02048ba8627021b17ec2f683cb03e607b40f783c50bea0f3c1de81f10b0631c419d899d0a5627044ca8977120606fc0618033010245c407b80f507060fcc1238789143e46c44e38a5109620f7c04a83910b8604342758d7b1b222dbc2cc8872837f27040f881f30bda17ec4ce852b114617d42c18983079607bc8e681bf14c601ac5e98bfb012646845e58c3f174a27ba0dfc1f303e2240c0f689950da617b42ff81d703aa032c0648a3313be0fcc24d8a1f0cbe19cc33e8a4b14a246b447689ad037e18ac52686e3007d133601d87af0999298e01d87c11b5127060f881f30bda17ec4ce852b114617d42c18c71067607b40f783c5077a0d54043809323d613744e081731316353c534815922d1270601d81f303da37543e080750e7236524c5c173024e04a44c5499d8bda17d42c18c7106760f2c0f681ef078a0ef40f88a4315ee2a7c0ac8355010e024c4ce8173024e04a4619898b101e0bda4ced1691ba9260e2fd85ed079607b41de81f10a5a290c57b81590626318249dce1903852496237880480f301e43a491de923307b40f889191591248e0f681f115fe05940af899c923307b40f88982826b00ec09a490b889e18dc32a48f99c1a4534715485d8a4a1aaa0e1c0290042351a01dc03b03de07cc1fb84631381024e5fa811f230102466e884711bb500ee47c885d002e0244049803a8123217447c80910385217647c8d810c163624485880f10b9242e0f781f1235123e68bb81ef03e2005c00c8dc51bf6182c7008509075921764858bc6878f17ec2fa86a10d32142a0e1c0170022203c69f40918bf617b41e581f303da07bc1de81f117ea070c189852d0121070e5fa80110bf617b40f981ed03de07c442e81c30c3214ac048c9191276056c1e3809111f121760f881ef023e05442758c4b05b62fd42f685ff0606203c6a782d51062220c58884cf09a2351c286855b006a1aac64f885d04c6468c24d41c383e207bc625811f02a21b1c27582db17ea00440f681c30d1e248c4928c9f0356156c19d880f131524ee0f981ef1516024449d491983e607b40f781f102ca0f340488b58838707c40f7811f02a213ac62582db17ea0f2c0f981ed078a0f3c1de8919001206b40d5855b0676070c37d8bff1146262e8b98d4e9233047c5fa8a091902249248bc4eb196900fe30991bf0c1218f48d1403b80760f7c27581ed03de07c401f880f1aa634fc5fa85091a9e35646788d5d122e351c30c8c81023e312c49282db1595245e2fd85ed07c6145429591f0807f07cc0f88d691a6e2fd44518918807707b40f88917007600fc4c54919877a0f2c1e283cf16de17ec2f6852b1aee14548fb409b85c22612049c5fb0bfe005c008809307ae47e40f981ef03e2228c1d68d3e812707cc0f681ef013624240498a62813707cc0f6809b012224628fcc80f083947de0f981ed03e224744c9803b101e34da222c11f088947c60f981ed03de24740488a669bbf378c63b8ddea3df143440551eb83e607b439c91cca3d3097420851e3a2aa10928efc043179547760f981ef034e46c4498804295932b240ac89dca3b723f48e9809723ab027447a51d383e607bc0f888fd12c6026447849c183e607bc06080bb00fa010a4b7c2db157d244e8e9891291fb07bc0f8896f03e607c44e0809511f9474e0f981ed03de474c53180951231474e0f981ed03de027404c8908a39b00840128d3a95832634479809712bd296e28b87c0922707cc0f681ef1582296c04b8912974700940378a9581a244e24a1c1f303de250c5d180951529472e012806f227147260f781f112c6025c4e051bb8c7a46ea8e3c55b163547167298e2ea38300940378938a2731eb489c51bb811210e28dcc1f303da07c406880cd11e546de31991c4994b0b844228e6293ab17b40f681ef0bea31c44ea81aa862b021c18a485990b212aa546ca8d194946d631b865a966313441f684eb1661394e0918e52936f0a7c4db4b0d961a325a8d9c0270f5946a617a850902ad469e0f981ef236146561028d9f00852fd60908bf49c4307b40f780891c4206b2542c0951509394e0f681ef1ca539be0f681ef1cdd45ee091857d10b939d602191b09cdf02040d54e538afa02240d64e378d3e1bf23a0c0570c3a1d0248bc1f303da07c448b804111e51d062fd85ed077e1d023a5c44f0e9538ce1a9858118e11d063a0852c854717b40f981ed0bfe03dc15180f4970f35a40818d94950724e402749ab8ee2184c4d542a38546125242ec1ed03de21724a2cd910ac635f2493c55b0f81243e4878927013a2512385c1f303da07bc180870b1c662e1c04a8a829c6703240668aec9c4706642ad914d085611941804e218afa16044914e19901e37bc3068e329b6302044e94d1f8c7a18fc8cb4c9f83da07bc04381ac972b09341258b94978f2f1c69f4c49878a0ef463884e70d460d525fac1ef03e213fc0a84bd1889e0f725e3c0111ad12e966ca82dd1b312e5631c825296af1f043d6855b1062347c6384b3388da32ea594d13716512b2e0d581ad0676327a535cb5705ad2496043892383da07bc1e283bd22e20d5404481aa9217004c00b8d368c97005c3d8430183e607b4180864b1216027448980d11245242e0f981ed03de))) (q (ReplayFast.packedGroup 6 0x10c03d800903e207cc45185fb03c607bc11081b1040a1f8433e8675024e04a40b3897712fa258c4bc81a9072212cc4b5889b06b60c844bd41678076025c04a91e3107904a669b8d81045235ba093c043007607bc0f88961037e267a054c50d0152056c0af81f103e6228c01a861d00ae1aac0b386ad1c0e070c0f781f307ee07b4115811f024e10b41eb8a69123e2bd40948b871a7d049e08f8e53079607b40f785f5077a470c1f08c75078e1a9c35f86c106262b4453086e9024e02c20e1c6ad1ca6187401a83cb078a17d41e783bd055623ac504831316560d54638842d08660f844228c7482cf1aac232803503e207cc451803b0bda07b42ff816709361ce402180790f6221b40b18913087e109422284dc82cf1aac30e803503e207cc45183cf02ce32546cd847282cf119414f84cc815314342f685ff02ce070c0548be708ca126c30a803508e6133633a800f00760f2c0f683c5077a07c408f9197060e1ec417d868f10da0c4c4c2842b134511ce1e583bd070723ac8d18312815317b40f681ef077a11cc1c188710356160408f87890db2394c219842d01510fd61fa83dc88e7121436c4383838621c40d38e208387059c28685ed077a00fc71980351c0e1e240e1873310e1070e28686ab0c8a394c0f681ef18e206ac216811f0153143402b83cb03da07bc2fa83bd03e247ec1f08c75078e1a9c35f86c10d760c4c4c280a912d227d450186d5140e281429c831f0e3e11ca054c50d03da07bc0f881651246257c4c680a90dd21b6c1c583630b2e1d4201fc0350a1a17b42ff803f0c3a0adc202829f093500fe28681f103e6228c2f683cb0bfe0f3c1de861d0d56126c68f829f18aa32541898a190dde00fa0b3c1f303da1ce40f981ed006603dc232850d0bfe0f3c1c186970d5a07c4451803b03de010c02b840702ce01e44bc8905139206fe3d8809510da058a0b3c03b0f621e8c43687c3007610ac6a58e4b0c4601420b1c42b1af503c60f681f1132e07cc0f681f111e607bc4af80431302015c04a836701e2164c2cb899107ae26320aec0c103e607b40f781f1003a00840b1816702ba257c4ca88f3130e06fc45191eb239a350c356808101ee03d46a5804308ca0a1434389810676025473791dd1a6d06fe012801d03e607b40e18da117d2020410580f4818306fc49d80c10ce606fe26680c103de07cc1fb86ad17ae07c445191cd1ca600ec3e08e21037e38546d48d7d1aa2040c0b989030b02069c735834311f513360608e5303de07cc01d81f106e61b8c45187af037e1fec42e8173099a25bc625485d80762b3a3fdc3030182394c37186ad06e61ebc53181f103e6228c0df81ef07ee00ec3e0830b1afa399c0818619006a06c411387fb02e624e402547fb81821b8c3d780891ca607bc0f884cd1aa2312c3d081508f5f1ab40f781f307ee06646388c9f0676047c602874122d2134c181888511d620cc12382d705b60b741048c088e83394c0f781f307ee36a40368d7c8dc703041b986739ca607bc0f983f70dc630045dc437383e607c48f588a3127503060f981f106e61d2406081d7804a47344518da081830dcc043809303da03040f783b306a631c40cc84cd007607cc0f887a30dc61f0c451861d0e8206fc2038adf11c60c0c0eb4373818200ec0f981ed03de0dcc03c808117860ecc33987b110da1b8c01980f708ca1f042158e468dc700ec3e08e2e8ce702040f981ed03e2007401080f708ca19cc45191748ce7353c4128d4a899b07cc0f88dcd0f5e228c0108d3e86e703040f781f117a60dcc33986e31b4237347178025023e054427584cc8dc72f4c01d81f303e2228c8e686e3239a2f4c0f781f1023e054427584cd1b52353c72381f103de312c16d803b182e2afc72f830b2346399a3d7c03b0dc71f046ea467380762fd45be857f1b9a36542928c71004a378c19d85eb8f5a13564188b7a86e72f4c060803b0bf617b41b98e2b1b42383401287ff0f8221b4717842b16fa466c347853086e704945e9803b03e607c445191cd09aa0dcc3e0830b1b5236f42928b7c89ab07c40f988a317a600ec26a8e111a862b7c60b830b1c3a1a3c71244d583e207cc45191cd17a6010c2f5833b234e13522f5c03b0f6221b409281f303da1b8c091857f0bd619cc2159139019a247a2f5c4dd0bd51b8e01d87a3246a06fc0b9816b0ce61f0472346738f6221b454a842a89ab00ec5e981f103e6228c8e687a30f861ec4436804318e215fc0df817315be0c0c0ea8e471afa388c0818c650603012c0ebc2270361075601d87c0837f00ec3e08d4e818300ec2f681f303de17fc0df81d51c56390c24b8da1004a01d43d8886d11b210ac214919b087e075c0218e0d018235dc339830083af390c04389d506761cac3b186f283ab04345fa84d50246327c0cc808713aa0cec0f881f31146473401d87ad106207545bd82d71cae268c2928e4083ab048c64f819903e207cc45181d522fe06640eb4673850a00ec1a1913889ab2f4c02181f103e6228c8e6810d02462fd43398da509ba17ac26a91a71af513560f881f31146352c5fa84dd0076040c48087a30a4a13543e18823009917ae2fd85ed03e607b40f785ff03e217ac4bb8903138e02546bd4673878a0ef4339835518e119ce01d81f103e6228c8e68bd30f6221b408681d7885610a421f846503ad) (q (ReplayFast.packedGroup 6 0x244c054803b1a86040c0cc41c387c600fc2ad81670086244c01d80f1015203240ccc1bf02b605645ab4169815200ec0f681ef07c600fc2ad81af06760f2c1de8d7b1ae6158c6c89139050a0a3c6c288eb0d1e0c4a083c15d07c600fc2ad81ed03de06bc19d81f103e6228c05c80f1015200ec0838d7d1ae634dc5fa81231ad206b40b98b3900121e8c89c87f10f860a141478d850c2a23ac1108303044e241c0b4410782ba0f8c01f855b02ce010c0f681ef035e0cec0f881f3114602e407880a9007617b41e585ff077a244c0cc81071a862e8c89c80c1050a0e0c24d410797ea0f8c01f855b02ce010c0ae81ed03de06bc19d80b901e202a401d8103037e05cc6e48107227106fe0f981f111fa47548e9410782ba0f8c01f855b02ce010c142870b03da07bc0d783c5077a0d540838b7c83330f8c01f855b02ce010c48981ed03de06bc19d81f103e6228c078803b0bda17fc70a8d4f02062e8c8e080c12396126c1428615006a0884113918d009d05761f1803f0ab6059c0f881f3114602e46b28d3b02c205746d441679a1a24b20b0c0f1015200ec3d68831103634bc6ce81ed03de156c0d7833b03c63694021855f122644e412182ad071a3e1412f818f10820b5c18b82d882bb07cc0f88e5317ea010c6ca817323b503c60f981f10052075a05cc0a9007607cc0f681ef03e202040ae81af035a0cec005812301ea0a1405c8e15227200a40108e2f1146353a05cc08103e607b40f7815d035a002c07a80b9035e0cec06180a9007617fc1e781610f5a059c418850d05b245d4154816502be1a5c0784161804202040f981ed03de05740d6800b01ea0a140d7833b0172010c05481f122ea228c69b8d431226058446a4167815200ec3d8888513d1058e04081f303da002c07b8465015200ec4ad415d8172156c01f808107c645d2063c8fd01324722060c1ef12860a0c04c809714f502e604080a9007617ec0f681ef0bea45ec6868bf908ca24b42ad8433007e00a405c81ab023e1ec41f083dd10ae142c2038c770ffa0faa05ccd0d179902a60f681ef078a0ef40358199035e06b4054918701722f5c5e1878d06a902e60f681ef00d606640d680a9230e0304005853b05462fea054c06b033202e443880a8817302e45e9845117ad02e606081ef00d606642f681f30bfe031c05c8bfb0ede1914457849c818f17b40f681ef00d606640d681230bf6030429581af067607cc0f8824b048e05742288741177214540b182d9174e2d6448c80c71ac9058e28a800500d620cc314415d88c62fea054c0c103da07bc0358199035a002c15180a8818307b40f7806b033206b400581f3018203dc07a8487053a02a2083c3f307b9030606081f103e6228c0f681ef00d606640d6800b035e0f2c1e783bd020e010c5fd826d048e08ec72e88ea820f06640358870818306640f7806b03e602e44388bfa815307cc0f78e751785026e09180a91aa100fe060809b033231c419d8107007e0b62054c1731a9d00fe060809b033207b40f7806b035a048c08f8c71067614340f981f1106220cc8a380a9114600fc0ad8a69123e023c4c58d690d560fdc05d846509ba01e621f8422807f06640f681ef03e607c4481899512ee03140478129007e1ce403c8bc2807f07cc0f88199120607b44ca80c503de25dc047812900d600fc5e9412983e607bc1fb86ad1ac9041e0f681f102ca057c4ca40a9813601ac0cc8871013607b40f7806b033206b444281231c5e047c6e684d109da38ec0b1843f10da002c71588f900ea0a8c6d0409d889e0f8204dc15d00761ec4060815d013a22140948dcd020e38ac436850d037e02a404d8e2f09da059a04dcdcd079607b41e283bd03e2048c2728e410d4238ec17d8313013502a6060815d013a04a46e6803b0f561f9c054850d191a134471d8e2f024639020dfc0c102ba02740948dcd00761eac3f380a909d632342688e3b09fa38ba094c1ef03e22fd408f8b651c5d041e060815d013a07bc0f891c509a213ac1d684eb0182057404e91c50a2e38fc054803b03da07c46e684ed1c76041c55f8165132a31dc21783e0820f03040ae809d238a145c71f84ed1c761a6427582db05ba1b3c6f78107041102a6060815d013a00ec0f781f102be02a48e287b1157e221416d84d109d604bc0ab8dcc815303040ae809d025202a40af803b1c56024c3d887ad1b9a221443688311a36059e71d91d902c70f8459f84eb09a238ba054c1f303de02a41fb8e74815303040ae809d007635dc05491c50f62221422783b0815303040ad815d013a00ec05441298182056c0ae809d007601ec04380891aee02a60218e2b12261ec421f89e4813b143401d81f303de07c445180a9001a01ec04380890086015c3558465013a056c0938913087e0f5c0a891e309b9049e01d915502c5027628686ab08ca02a404480870086020403d81f303da07bc0f8809d12be26544798981035202544c48d651ae6058c11f87ce813b1434355846500ae101c0548089010e010c03d81f103e6228c01d81ef02ca049c47888f50f621e8c43687c302c6013404e84251a95049e2f685ff01020224355849b08ca015c203808700f607c40f988a30076049c11391a3025234dc0b180510f8e21b2094c1f103e6228c1e581ef077a059c1898968824f17b42ff80810112126c232861d010e) (ReplayFast.packedGroup 6 0x304093803b005202a43d8886d0f5a20c40f681ef02520ecc31a8e471c2a2e645bd86632272397c7338465135504a60609196824f00ec01480a90f6221b43d68831012618e4093833b025205745bd82d71cae31dc4d1415d8246327c2ad80a9085104a601d802901521ec443687ad1062391c6ea8b9916f6397c73382d70c263292093c0a903da07bc63881ab0ab6048c3a48e471b5211bc21240f988ca3212063c097087e07cc0f681ef007e156c0d781ad0676002c063802101e203dc07a8465050a113c0f981ed0e7202a40f891751146352c07c8d42818f07b40f7803f0ab606b409181af067602a401d80c10f5a20c40638e2b1c5e158c5bd8e431c7e041e31a8b1e818f00ec05481ed03de156c0d687ad1062047c0d7833b018e041c1a9863500862dec16b82db0412049c16e915d1bbd049e58f8e04820f07b40f7855b035a07b40f7855b035e0cec5bd82d90606041c72b85631d0d041e091917103e207cc451811f00160f2c1e786191b4606ec11d8222818f07b40f781ad024606bc19d8d5116f6399c30c8c8122e22e5465282d68183113c04b409b815200ec0f981ed03de026c6b980c71af6030401f8d770ab61f2409481af125a03c419d8ca7227212141478d848183031c6bd8089018235f4054803b0bf617b40f681ef03e20f8c01485150a561eb441881070b0206bc0d6833b023e315c5ab82d71ad204c41e64107818235f428a8029013602a401d89271259031e0608d7d0136025c21f80a90076107c063808101e235943d8816910da24946bb40c7813635cc20f80c11afa02a401d81f303da07bc0f880c7007e35dc2ad88a3035e06b469b833b0016008489c8169050a2dda063c0c11afa026c6b98097087e02a401d81ed03de00a428a87b10a6621b46b2914d0ab6058c0d640c1813635cc7298d7b0246025c21f80a90076274c6d8800901e235943d8886d229a20142ad846508de11c46248d771b0a0f5c5b8409b83e607b404d8e53018235ea04dc0a9007635f404d803f017300a48bc409b813635ec6be81ed03de156c2b181af06a6364204dc087015200ec0f681ef0c8a026c01f8d7706e6156c3d681af035a20c419d811f16f60b5c6b48d8d05c218644228d88813719146be8087015200ec014851509ad025e04d80c7007e00a4083809701722f8204bc0970136021c0f981ed1af6049c8c080c181821ce46b24127813635ec063803f00520f8c04b808700160a8c0938d64820f031c01f80290136025c04381ed03de06b409180b91af9031e04d8097010e07b40f7855b035e06b429d8353024625146bd409b812e07cc0f68739013502e628a80a903a9026e05c80a9007603c404d8da9020e07b40f7855b035e14ec1a98da50ac6370204dc0f10172021c054803b03e607b40f781f1018e107c04987ad0f4620c43e18127007e156c0d7833b06a6026c2b18de71c862dec4518e8705b2358430c8303020605cc180409b83da07bc01f855b035e0cec04380b9083e46040f981f11c5e35444518b7b1a9e026c16b8e6702060b840df8e63049631da093c03b01521ec442b846f17c5031e07880a90076031c1a98d0d18e2391c2ad8107a2f200fa063c0f1010e02a401d81ed03de031c01f855b035e06b429d833b023e38ac3d6883105ae0b645bd89a30606395c63b824d11d5031e07880a9007646cc3d88831110a031c2ad853b1c8e032e1f085151579031e1f180f10bda17fc06389470c8a119424e803b015222cc0f781f10ffa145430980cb05b632946258dd4819702a401d82d7157e0cec18186f4818f391c28a810c8173021c054803b03da07bc7298bf50246327c0d5855b067600fc01487ad0e9220c405c80c105ae2cfc4d140c18246327c2ad803f005202a401d87b110da11bc21540b98246327c2ad803f03da07bc04381ab06760ecc5fa80a90076370457d883111ae0b5c3948ba50e8e26c204bc0b9020e03046b280971b6e36b204bcda101e202a401d85fb0bda36a429585150f6221b404b81670ab6298a04bcd9d03de010c6d2816102ba453404c809714f9030608380b9007603046bb8199019635f428a80c70a6635ea065cd771ae634b407880a9007617b40f981ed03de17fc0f88e5317ea125c6bd8d6908de049c3d687b10ab6206c43681af0cc60cec89c8243019223fc48680cb02ee0d9c25485b88333041c0608d771ae634b405c80f1015200ec2f681f303da078c0f785ff03e206647298bf50086125c6bd8d6908de2bb456181271236299425582b506ce16248de81c101b2263c474828b02ea0ed20ccc107018235dc05c85fb0bda07b42ff8d7d0a56145406384971af611bc57840c7820e35dc28a80b901e202a401d892702cd030608380b901e217ec2f681f303da07bc06080891ca634340b3852b0ab600fc06382590db211940cc81d703862bbc53380971239070e28a815f0385075e0f981ed03de07c4560419987ba101c0f981f10196075c0cc890083af14540b281c39c2a2f7c735419983de07c44ba80971455032e054803b02b61ec442b83ea818f00fc054803b122605740659199018d03062fd85ed0bfe010c24b89130182466c065815d234614c20aec913037e056c0f981ef121d041e05c80f1015200ec0f981ed03de07c41f188a3007e156c0d7833b02ce05740838169038644e42ad81670086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18aa3cac163079a38a23c6c3dd07be12d41e6427b811609ea3a8c1ad108e06ca3a4c259067626ea3a3cb7f20ed1cce043825504a60d341a387328e830f0c1e482f88e670a4c0b0472989fe2d1a386c1a10a36214c3a78cd68e170b0c54c46e9898a015408d4283805a0a0a371c78f06b21c8c44746d5876e0f0c15546bf88e201d463741d587260752331c66300ee45521b5c36b18fd1ab62df84a3113919f61678958863f0c7c386458b835606bc044858280b301648e8409b8982026a2a0c7910b1616dc38e854082fb0c740be46759076222c27a46738cee1c5c34c86ce8a471a8429184e88ccf162c3aa462b86da0e540b0418d853e18fc12b861718aa0e4c0c6462389262dd21e7c0350c3a08840d88207040a0e6e1cd83ce8bff021c1b345fb8db221c40b48bd08beb191465382b70b020d4c48843b384ca05841a683b28be745f41d887b48bdb18f422881988acf13dc2b343c589fa0f122efc513125d16e65148b7a8b5b1cac1228763050a04fa2cbc563068626f4268887f226a234c33382448b1b182c76c45898a4e10122bdc4c507b9158626083dc8a7315e43a145318c1a3bba15dc7950576210223fc47f02c514b623183e08a5314840b1450f84ba00648c98bf2899b141426644dd8b4a0f8226bc2dd206905f6097817c899b117c1f044b38b66132c29b8cbd109112a61e183c905f5126e19891f488e7048427f803a88d318743558c430b8e058a22ac6430c7e1e22225ce3712421bea21ec2670526093a217c82b10fa2ac2216c4711cf210aa213c513105620c489b8883161908ce119823502c110962128ed905c23ae2212c2df05ba3b1a211c69f0c7632da1ffc5cd07ba12d40bb43eb860628421edc69d09fa00ea1eac641134d0f4e03a846f117100ee01d84e480b70f841ef843f00b500ee01d8e2c879f00ec6a243cd807645b21e5c03b1c710f1e01d8798878b00ec72d43bd807638f21d9c03b14e10ec601d8e34875b00ec22a4391807645820e8c03b03a10e3601d8c52870700ec8b14373807637aa1b3c03b1ab50c8601d8d8a860300ec4d9429580760a5217fc03b19b50a8e01d8ce6850700ec543427b807615ea13cc03b089509d601d827884bf00ec623425b80761582126c03b1199092e01d8b3a848f00ec13a422b807609ea0f9c03b100507c601d8c0283df00ec3cd41ed807627420f1c03b1659075e01d886083ab00ec41b41c38076275a052c03b0149070601d8896837f00ec4e141bd807614a20ddc03b10e9066601d88ac831b00ec2874039807600e20bbc03b0be505d601d85ac828700ec0a141698076177a0b3c03b0319058e01d83d482c300ec17f415d8826111c1ee4135807600cc04283ff1c6a10f2093c03b090612141ea85a5024d04a6227800900161b648d583dc824f1954086c65b01e30b2c4ac40c7890e1b62060c563102502a60428898813702d4626409799fa33fc38f8c90812b229c89a8475051e19a4120868b1b65024e042880c812302040ee8b9c8087009c452403f8a26225201dc1ef03e62594054803b03de07c4049800d010203c4021815109d61ec4442803f162200fc048803b0126020407880a900862fd43d8886d010e025c21f8da91c2a11bc331403f8126020407880a90076010c3d6883103e207bc62582db03da00fc2ad81af06760b5a048c03b0126020407880a90112010c5fa87b1110a00340f881ef02a2025c1eb84eb001217b42ff8e471622133c715850d07b60ffa021c093010203c404380890086026c054803b03e607c404880951c2236940608e2b1146352c26e810311ea1e8c12e87c31bea012c11391948183024c0448081012202546d280871c2217fc078809b015200ec2f681ef079e0ef41f184ab092e46f406083d318d60aac727919b051e340c5428196818300ec049808101e202a43d88857011217b42ff83e3092e024404a8087008600242fd81f303e2395c298851b094e18ac203806509b9025604a8093010e02046ce803b01e202a43d8886d012e02240068009087e17ec2f68429084e156c232847108de3874706863316e2185438a83d70c120f4c624852c812b00ec049808101e202a43d8886d0f5a206c04b8089010e010c04d843f03da07bc8a686630ab606bc19d8243048a097c12e825b01823664104919505b6089c04a880f1a750256049808101e202a401d87a30f861eac3f3809b02e604d404a804a818316d40f981ed03c607bc0f8846908de0a2c06880cd237224240ba817302ee16344258d31114634aa048c0970126022404080f1010e10fc054803b03da07bc6e48dd11b2a1ffc3d6886d10364534331855b08ca11bc04881af1b9a18cc19d8615048a182414280d1037a1a22049c0a90076031c01480c1024e1454094809306760572049c3e30bda132404985fb0a56145401d802901521eb441881ed03de07c40b08353021a315c5ab82d7079a04c46e885631bcd0586054803b03da31c4574855b19ed04a60638127007600a405487ad1062026c0b0833b025218d40b185ed07c617ec264852b0a2a00a4054803b0f5a206c0f981ed03de07c45ab83cd16b20254121416396f62c7c7124161818e049c28a803b005202a40aec92718e1049e04b80c10076031c01480a90f6221b421f812702ba0cec63889d50ab615fc723914d1c29057604b843f018e) (q (ReplayFast.packedGroup 6 0x1f842528bf71a120e3c1568587109a223427a436583d21e3c29a82cf0b2204c45c68c1906d20dac46d88e5246e1ab461187e1094a2efc619835b871e16dc38e876c82af345461b8131149102c62218337064a0b3c34b86770a9615442ac85550e1e025c2f38daf0d9e181438280570d3a1a9c29a85ef0cbe02c43f0820b054e0aa40b0835702ae0a441ad815f182204c4639435b82c20d5c0af835b02b61e3c0f4859106d604c447286ad18190d6e628813118150a46148836513ee28941ad8a2106d50d962de836511b60dac5028a4f06b6160c476841f10f2241451b436b8b221d521b2c5bd246e21dc1ad89fb14020f942518583083e11da148ca5114ae0a4451c85830b221d542dd83e50946107c46d887708ed0d6e36d851082af05841ab84cb0232055c0ad8a25140a28dc36d83e521a9056e0ad815f03c22b920abc5e118e50466265858706b502c6319865b0a6a179c32f813f0d7612940588587099604640ab835b8cce238444484ee8523307c0988a2682af132c2c38291183a31044f9878f03d20d942ed815708d60d6a1b2cbc5172209441b28c1485230464265858705220c4c1c9839d04a20dac0f4812f063a13cc0ad8889160a2b3415686c286d7295c4f18a1306cb08fc39190b286b712cc81d840920450a462c389cb17762e7c0f4812f0f1e12cc258892902b62b141ce80e703c104661ab816107260464148836106b22e5a148c11917220d6c60a411986d20d941af8b88816302c408c836906ca2e3a08ccbb506c230e2058c0b108822ff45278d21176a30e41c782ad03d20c743c78a8f240607ec17340b18a6a1e442c8875511b6233c91b87a70162306c4f78bc118762e3c0f4838f055a16f43cf82910962030c49b883708ae0462058c13113be29441c785bd0eda1c7c50785db016225da04bc2cf0d2e179c6d786cf0c0a1c1434e86330cb61a9c29a85ef0cbe1504105813f094a241c2d98381175628f467e8c2d19fe2fb40f48791063a16f41c782ad109a191c473809706d6176c54e45b38b662eb41b08c2e8b670da41b28b8a870316cc0f483808b6729044848a3e87031a9c2d98baf1a0a30c45f887910cce0c7415688e7070221322d9c5b3059e1a5c32f8909175a30bc5f7831d071e0ab437187a5192524262d982cf0d4e1a5c32f871d0cce236c91b876d07030e04189490799f22ea46158cfb14762fac67a836903d20c741c782ad0b6e1c7432344a58bce17bc2524541859e1a5c38286330cb6254c35d87e1054e08340b08357041208ec2a081e100ca046404680b308ae160c4818a41143628bc4c88973147a1e3c53f490587ca128c23b454199f233ec51d8cb319b207a4251854119ea160c22b84c700c9240e0ad815f15b91c16167867113b21aee104914e8cef0cdc35d4325859e1a5c33b83248d771c143a687168cef0cdc50a874d0ced0c961678697064a1aec32883d88d770cdc35d855118d61c5a098c12f063a03ac1b2813111c200dc901823b03ea0b9a480c1b7035d0c96328832507b1223e3c7888f12e216dc61947bd8b6e16f4684413182fa1ef407540b18d6a04c4058488f8b7a13763c789708887110c26e417d8a7e05f2361c78f071e2a3a323c78f111d110e22186470c9a0f82323c6c314b1110e30986970c9a191c22186c307c1191e309864d0d2e0f243ab890089bb191c26e869f18c513763238c630d32193426e83c112031c642a8855507b123f680486b98c164032288c38b0a21137632684dd0ec1110e1e183c90885191e323864d0c121ae472887110aa20f6247dc5e90bee14aa47cc43f17c523d600b8e9091e3111c0b147998c8229e45a5917d096e1e62474c69b0c6a37f2466c4751905074609181d104c522be27e8e588127024c042825f08fa1b62456c029094d18ae5a8822516e618aa453c4e909ce229629084f902c5113622684470906070430c8cd502c5117613f845d1bf1162630c85889147104c0b148a1896e131407b489f88fa10e2079c5d501e629b244dc4ff07bd22662be8870912f01343f2c7c30fc911fe247847e8cdf015c33787da87ff015c1ff87da90eb144c26747eb8b621faa358c513117e0fc463e86b1172521ce3058e9890c3181442ec223040e088410b8204903b156c40e42f995c20be2425c0311bd121260e2814e908f000c41ec343105d1c0e30d822f061e087a158c7030a360c2c450411b8562046c260865890770c4c1db82fa906f17dc921482990aa451c46845f3880a2c642f9481380ea227a407c06d003e040c65687a290070c0c55f47fd8c32149427484e50ff7101462185c70b362d240b147cf82c208ac4ab820884d318e413443ad86da0eb23e4c5c7096a058a3e3c5cd02ed1ebe3f891571c051e6e20588e28f33190412f83d70aea10ea3c6c2d50f1a20ac27587c307be101c471478d85aa20a4726468580e6363a26acaa309a919be2e6878c8b5706843ea8b7a83a3002c00484ff234a181c21d81d107bd0fee0da81ad06e216aa0e8c3d709ce138c30381d0877b02242be83bd04c619bc1eb83fb09c519be223844d07be13dc0b1852109060ff226fcb1508ea291426f462398b62f742e3845717a212b41f0854f1512058a1cdc615090a06fa10cc4930c4619bc3424217842e08641cd41b18c3a06c2160c08704a718e41378d9f04aa094c10489a50582) (ReplayFast.packedGroup 6 0x3dc2608b9a811f0f7c27584a3096207547d3806d119a3cfa023c023110a0fbc3d8887d226e1454584887b0fc648d43e184c9001600340b9816d02d60c0c1c48b29080e0f7c1ee863109d604dc726831706c6011c111822700960404062808e808f079489b802316121f0c005800d0c2e3a041f880cf0b8207640c7804700960404047c08f01ee3cb2023c037044e011c15d821d096a2e6c3ee894e896b12fc260894e81f321f489b80f88967406c03b9032894701cc03b806f09463e8a258cf9f00ea01b480a8b4b1e690756005800d18aa0a7c4db863f0442328c0ea8256894f002c00682a901fd129607f80f71696111c5cd4479801600341ee84a501fe03dc14b84c1023a2d2c81843ef90fa145491a8023226e0fbc23c88bd008205ac0e9840707e244c40088b09006e11d4232800b001a0f7425280ff01ee0b0c2608631023912967ee8b4b1e59128e5a58f2087df0054009887d226e008c28a8b09197e047c43e913700461454584801300222214419800d1e7a18bc2f683ef199a40c4823868f209228441e9830312a63e9a23cc01310fa44dc01185151612359a1f7d235226e008c1f7830b008205b223bc17300161f0c91a88e3160e05b2235c23b065223aa22bc5cd0b9e1a221fec2e107f9110e307909c8883147c0b142d185a23982204c60f22410ff616e90888703097c36542df87020b7416f90288703348c8014375883244ca19cc55b228905466d7815107021a6c3ab86cb06660dd419c43e587460e5439f43d18b9e34f20b3c4b50f92059c47443ab872a00e21c0c75707022ab41ef43818d361d5c365870f0c6a195422f84590702058a1cdc60d1e590e3e1658696867318d43ab869b059605d40b0873f0ef21dd434b85f70e2d09862ce85c502c5034613088ff11e6034447b41518c6a1a6c0a8860885cb183486741518c6a1d5c34d86cb02a21d0c39f86e705c9054634d87570d9618d432b8df9097e05442ac83390dce0e3c474415187560d446d7836d0d361d5c36586350cae0ccc0b0869502a20e6c47443ab9bf236bc34d87570d9618d432b836d06660bdc1d5869502e90eae25f8e7f0d2d0e6e37387170bce35021c7c59d071715e40b143818ee615e44744151834e066c0a842e58c6a1d5c32b862d0cda0b921b5c5c70ada11e40b143698c3214941fe4365914e0d6e2b98162861f0c44187816086af322c5bd434f889e259c5e84325889e1b6440682908633002c3e38402856b1a141478e7710290ab635084e885230f841ee84b7079904a6675808b02520574438880d0db202741cd859b0719052e198814a83d30d3c0b041918c72367c33e89a082fb026c2bd876a82cb0cd48fa415b8a3600840b9840b0f3a129a0abc0350c3a0882098c02300221eb2097c57d011202bc21b8607090611e427384e90ea2151c2d38162823707041f0409588ea009c035863717a2113c2038095152103c63ab83dd1bf203c432a41198a264622075c00d07b5039e00a8ac68167021c1a982b7001e06d407780b18742210a04bc2e120f901162218337059e1a5c32f83250cee17bc2f385350a9615442ac8555012e1c4c30980b1008a02cc07387e104160a9c154892b0e5e1a840f080eb120627f40b2899081d705841ab811b01d61ad408c8290823707844c240b38cee0cdc38980450c2615642f382cf0166082c15382a90236057c0b281e11335046e0ad8a0481cf0cdc38982cf0c2602ce0ab83370d75011605886770ab215442a582cf066e011467d8d15186e03ac52440b18c2618cc3708608808b184c36986770aaa15642a8854b0a6a197c05880b319f230d465c804507160e3c08d4045976207a43c787630cbe0b3c0978afd008a039c5fb8d090f7a1f842c3813119c104be18e836103d21e3c2e191ad11de2134156815902372fdc1058c6681cf07a43c787630cbe0b3c0228bf70fc233842df84a309ba164c0c88aa0808b0c745d8836103d218cc14282ad027e0ed44fc817d006e01144a880e7023502ce32f86770a6a152c2a885590aaa02c40f4878f0ec61b4c167812f01660a1415a85b3175230ac48382ad063a210491b91ad0ed2170c38f8af3034a323a15ac2cf0cee152c2a8812f03d21b4c29a865f066e16440758b8d06d20ab415a85dd0b86223c56b83190ea628843b443198e3e069460942b58cee152c0f4878f0da6197c8d688ef109a0c6460781578dca31aa059c1e90f1e197c1678337016616440758c19177e1f8461185bf0263128c4b840b383d21e3c32f85b3175230ac6598beb063a1f8466c85bf094646bc26e88ef0b2a16644268ccf15360ad44a680b30552131a097c33707160e3c09780eb18ba082c5f5412f981e082c5df40eb8d6a04c2058c78f147627b450e8a4701d6164446d88e5246e02c41d5838f0d5a27743f08a3081631b4c8d687690b8616dc38f8993148606945064097859e1a5c33b85550ab215442a585350bce0c94319865f066e110c353870f0d9e36bc32d86050d3a1c1404b80b102ae04bc4f68a1d148e03ac2c888db11ca48dc1b287e1094a27741ad8a4286cb1e3c3448a31054e0aa435681e503c2264a097c2cf0d4e055c319865b0a6a197c1b28bb1186a32e4097868919c2082c633836b0b0e164c6848aa103220f421b5c38b094616fc0f4878f061625c2097c31d025e0d840f4878f0a6a))) (q (ReplayFast.packedGroup 6 0x20fe17a886323a20d7241dc2f5233a1424591481d89d61eba295c515101d05de30d86fd062e23ec2958176901f118c57347fb9ac6214a220c44118bd1fce30d830f02c22b8c47547eb88ca2f9a030c2f510c601841ae452780221ec2201c6190016100c2a0852702ed1f865908b0b10151f761e091e08243146c185812109fe226c3d7840710a622b228fc83114591386185851e875708c401680dd075608721f8c3c509c22cfc2df83f108091c1629285210a3a13f42d4843902c5106e3508704878f106c1e347c988ca471a29ec3df087e101c59943b195261f02032c53d00c90abe15783b121ea11bc86c43b188ea11c486240ff83b603fa0f8c3b103e11f1e3068eae8f7b0d0c33347a79ed6146c7c9479f80de097400c8b808ddf09745ef44e783fa07fc42343cb8d42139c1e582ac8ba7174c377471d8c2e1c723cec28f22710d8e47485d306c51c560138c448def01dc122448f8206027a244c26f01f10cb637b832d0e0111ee24787148543484c07c410d821a450a057c123054202ba21ac63d086a11ec244479989862f421bec637121621c41be86588f2318dc724478f87ba0f840f5854f08390df61be8386825f02242be812f086d1e1e03f85fa8ee717942f3850a8b3b10541ec435b87be048c2ce84bd07ae10541ad84e28edb3bec0b990308ed343d430590fc8b3b16742d184e289c313f434e84e08ea708244d28d1c8287050c5a5472f80ba452a097c487025d1c1e27f8b1c8b531a7438385a9167d1c8e77f81732069114e27c8aa6889336ac3f588e2888323043f98daa8873104c1ef44198a4e11021e3c41902c50dae77190171f8a05cc0684321928e0dac29d42618112098431b8089064210e2130c63708a6112413083c6856b0d0c15a43f38c6e0274227815d076210d41f98bd08e3f021444f471d8d3a13c238bc4fd02a11c4e35084728e0b186c634852505861392378c0170032004475c46ef8dde27622b8cf530c163d3a2a8c5710aa1121622784848dcf114c4784485890a46ea1b9c00d02c22b841b946e5845a08bc0b046e3845a08bc1b982f102c11b8631c8d328db70214227834f10e20f8454480930a151b0e1ef916b07b91aee428887f20791ad6102820704b20b6c423468d8a261a32356ca5d0a9e058a343c5d30f0d19de03991b2858700d43fd41b9829a26a206dc0750f5901a6004806900c6036c16181b88cdb1bc44ed84048ccf009c23a8a530d09191e28984ed164118be237849e8c5b02243a546298a2618a22f9c4ff00b517b672088af0a1a20720b7c51502dd1786113828502ad02d605a8b6080730cc401c45dd810203fa08bc4c1022d14ae2a4852a89b7119426d45db84662f622ebc07b1c3d10ce238828f0d0d0fd63ad865680bb002c006845122fa2d2c219805d05720fd45a48413090e120c6af81628867002c1268603086617ca2e7c00d22fa2d2c53c848b94ba153c24581628ab315640a28465067616aa2e6c00b0b7600342008589038235240b145c399ae230445d87f3085f10bc0b645c18c820c1a2dfc4150a3a100a2dec0131dad122624481628347068c0cb45bb882a3352195c335065516de1128ca3192a0eec18945b3824635b211dc3b9047516662288d0c8b2f01b400b87aa8b2713b48b944a788ca129a2c8cd17142115b614d81608ad3009403987ff0f562afc44287e719d1158659c87e71c99126e187825a85d301dc66241898312126c17491d107bd1566322876f070a06940a245518ad2058a2a5c0350c3a151e35484170a821f1c2004541895a2c62158c029056114d603b85968a1f01bc287451f80523952288c0731a0502ce2bf80b289e701fc3cc412f824604ba277c029118d137e193883a843300cc10c44dd8022203a216c075085904d62438134812317a404840e38012038a263c08315710d8e31a8362898b00a465540f981f208221dec123077912ee03984de831b0a040c64469806a11a225ac03119410cbe64e88b683030cbc0c044b3823e21220e8c57d03a112c60398b14894b008c584443d80fa10f2063c085018d128e30a8b54892318ec25d447980622aa2149c2931161075630b81d487e316743e443a58bae0e921f7c61909210e263cb883e86c71a6c6a043178dfa173c37c42bb80ee26d20f2c63108c609fc35e80fd0cfa484c07c41d9852609a20c8c4c500be373a0c7c2c502ad03e610283e107ba062c32e865b0c6619f2062c19107b9011e08f8046811f002c00680ff01ee03142b08b9a808f03e443e92350046145402381d302d605cc0b78303110a0fbc3d891371612023c0c78a751e7a01bc80c418f8c360c2c823408f831e21f491a80230a2a011c0e9816b02e644dc584808f0c2e410c23a8fa6811f21f489b80230a2a2c2444283ef0f62011c91a81d302d605cc07c88bd080e023a0c7ccd110f903e643e9137117a101c31840cf8c8a29e2023c0230a2a21f489b8b53008d0316005800d11422e72023c0f9008e21f489b80230a2a2c2401b800b001a0f74062861707e2410c8988475206212947d340c587be13ac07c8047004622141f787b110fa44dc28a8b09018a2d2c06784a3096207540c78075119a40ca0c7cfa922623e8a067cb4b011a03e40238023110a0fbc3d8887d226e1454584803701860e1425384b3226211e2062c3dd006e002c006808f01fe) (q (ReplayFast.packedGroup 6 0x10e630a854708723a32062c63904de03146cf8657059e1eea204ca070c1a10222dfc69d0c2a0f142df89f4941b01c47914a07a11e182c8424a0380e201d403b8f249403058414c85da93eb128c1b245b188b20f62294c0350c3a16fc2a3866f09fe0b8c20984fb0a5110e62a384ff05c613ec5d984390a5314a41ad404f809e0c5630e86a3006a16fc1ff841306c9013e4fa804f0b620c524b6c4650b5916c630e85b10e0a25b430e89fb1402182c0f58eb2940300d430e860b1f9225be01088b692db182c7fe45b18c3a1c1420dc60b0c1a3eea18ac04f08360c548688eae862b00dc7f980350c3a33b445b8fc70e0a27ea027c0250c3a25bc3828a0100ea001c2d8861d062a013c0f5860b1e3e0f3c1ff8841044e101c4b68f98809f187401a88b7140201d400385b103d6182c77383cf07fe089c203804f020621047b04315806a0c52500c61d0e0a00d430e8a01140622dc502c60b0c1a4162500c6391402280e306860b2121280606d88ab0bfe27e4238860d0c16423c4fec08710b60a140dd49f98c161834844496f8c3a106c3828075000e16c401a861d03d627ec4b78f15079e0ffc1138407009e20d40818f8e92df01d400385b1006a187445b803513f23b941e783ff0206089c4b749fb806a1874132826f0c7217fc59387ee93f320d47af497f9062206c4bf49f785ba223a4f9c343086525fe1a1897e826f06dc09b44fb8bde13ea4e8c02113a1175e08f85d693c7113c3c845a989fa16a21bec44f06f9256603d8aae8b9b18642e6493d8c72131a410c11f14e5111e22383e08ffb25645e846738d421ff2030c0611c4d02be2be80ae8b77113c8da42c38c3a0b0a1dec6190b750bae31a82ea825f0ef409741b986ee06e2093c4b7024d0cde19b867288ef008423b40f18c6a03c228fc31d12790d9609183648837278c30e8705006a048c20d882113e6147a4fac123083527ce0128fc68a3f3f1c82a90b9216e036c28f492f925e4152453c67d031d0d961b2856b114d27b614291570b21278e4f1861d006a421c7db89e98686009445849e5804a342a4f1c123083600d430e89af0e0a278c0128ff11fe63cb418586ee93c701dc3d688b7106244945169122914b217c7cc44fb8246072427d488782c6048c2b584e30b4e1d42354c6a90b7e2c7425188a48ee300cc31d8615110e1a2422b87711cd9277e04089c093bb3b4c0088f4c93b7145c09649d98a2a241a096c001025a285c267812b14bd12062408b1893af0fa44eac4eb1905274e3059072885f214c89b87f1085d0bb617680588167048c05949d182e6012a4e6c43f232102f623180bc9397220c81e490d84e624324e4c85f2061243e31a890e938f3c4c3478f0e90ab21548a388f988da23e45cc488d911a20c24e2c01b002a3afa4e1c5150fc12706019800e937702042bc81dd035926ce3078ec687a31cf41e88742821f043c45e49ad80da260a4d5c06d1ec9269e75a868f1d610e6e00c839a93473f8c3948fa693430cec29c499f8c1a42d2345c1d31c2d02ce0598b7c8b4316840da45d786a60adc45a85d70af229b218dc6351bf20bac21f868b06351cfe3ab869b0c6a0d4c15b85390e7e0f943c5499d8d1619a21f2c6350d361d5c1f2499ba04a3b0c82186150a8d265e2388804932b182c75748a188da22824c9c60b1fa9264630790f680ab09cc231863100aa0a224c7c60b21dd2636867860b21a5262e30690a493131834818498790a244d425849858c1a3bea4c1c60d1ee926063068f1292fb182c84e497b8c1a43e24bcc60f21dd25a6307896892ef3db43058f6892eb18347d3471f8c1e1c7a4b9c60d1fb91a7e34f861923e525c630690f492df101c027496b8c1a43124b4c60d2215259e30690ea8e9700343a5496580222f6a2fac08510e105a60b48b4a868316046868353056e0d0432985f507461f624b1c60d213125862278d0c8f3b01cc3ce495f9f76182c7db45758dce418a190c5750641255e7a88017201525463788e8f00263cca4a7c0111ea925362c68ed4928b3d1c00b90008dcf182c83343218dce0c824a1cf49002e400a13ac4650ab6046205ec275017924ee00d8f429273113c43886d90ab6119459849378c1a3dfa497c60f216d24b63068f0492531834855471f8c1a3fba2e7c4510e3e173a493c60f0c1a436a492c3c707b9248e04283250db524863068f6883cf079c245cb4b08a229e40b48c7a83cf01fc5a5917d14f2079c245491f8c1a44222bac4830aea1dba48ec60d1fa5246e3068fe2923313e421a4913a28e35fa488c50902a1243e23180f0867313f458e43299c820ce445740838e1229d404183291cd20c4a336c0350cda3152486c46310cd2426284886307c2101c21f8cba8673143419c490788da31f427583e8918f0d0c00a88c6920b00c489d49038182232464c48f78a2e2502479c563136923c600f807511db26d43f587c091cf1fac4a048e18ac61afa46dc02514b5233e20c8cdc918f008445848b7868622c603b8b79152e44e2450c8b3168626d244fc4eb0ac1226e1858abe911f0c2c0128abe90d721ac6bf488d80362bea444c33b139921ee2e4832c821f043c471487988da127a2a3c02f0a8d1c1638283f08cdb0a7c30b80350a9619b40ab829308d52126275884890ef13ac0a848498f5e214a421c22b0fdd21060f286331841) (ReplayFast.packedGroup 6 0x36c20f854b145628c430691251fe219cc29090b8946306ec7058408945700d430e8015144e158c30684091c1644924c0c1bb0a9626020ddc0350375221e12e882e8cdb181436b442da3b20f820ddc42d0376036c3078a2b0c1a221c51680db146619b4517c30b0a2e1102443c075110d28ae518842d01b618345158a2f20923e9c3f584b5208528be517844504ba3fcc7f78563068614245a687b8945718745158fa7127a4062515c3a9088a3f1a336ca2b0ce619b47f64a33a17619cc7f94a318c3a10b40dd8015003e28c445b860d2092448c284885f07c23e3c21f91e89463036c0dd842d002a1874513860d0ac6287c1d49048945f217c2228f2c945b01dc5ad442d885a18343078a2d00ea01dc30e871b143e19cc6e38fee945b06ec5ad80da8a1f143c68c8abe8bc301c403b8f34885b1c6c0dd860d0c1e10b41d48a1f00ee19bc203860f0c1a005442f84451c161c147f78103003e143c2f08a8294573f1c25a90b4885b382c82241bb8c1a28ac51680db0a963c54339866d0ac63abc7878639037610b2516c0db0a963c547728563068624d2515c54b0c1a183c30e8a299b7e3c42149c5090a59094614f8e0f192a0b1c149873704a1289e03a801f07630ec44da4a25910625023f5c3430fd521ae147801f0a1d1fae2b1876501da1fac4354a219f1636fc7c74a1fa16e382c85d49fd80e201dc74848ab916a3d3242dc347030e06b206dc99110b6187406d802f20f2182c50f40db805e216c83c861d0a963b4c4c8907f0ce63ed400f8a2101b622ac31c860b20fa371c840866d20f611c44fe41bb850a021c0dd4a2190b600bc2a58991006a3b4c00983a9200d287e6d1907c925b007c06d485b932224b442d4a198c8634ca496c619005e18343078da32215216e42d8075132200bc339891a90b726442ff89910ce624b4017860d0c1e442c8868fe3221218e47058471221e021c0dd828510b6039c4554991805e28642a58ed3004200bc50c9079006a18742a58ed3143e3d340089053116e42043058990943f00bc50c90530a963b4c30e803510be401c0099079004222dc840860b1b9528768f083c912b128664968a190c1a183c01a861d005e442c70588c7221d286e038801f09ba1a2c4da492d8a9600bc4964a19805e24a250bc347049d28561858517004a1eac40e8b2094270b746e14a059a5221a24fdc81b106216462c882e893ef158c476477188e23e42202c081005e101407b81dd1cd9124e24987709323382c83e49518c164162196c555062b0cb418a87188cbb30fc32e493f8c163b0a497c5b1109f42a403b80711ec51e2649f8adf14251c167c5860f1e9d19ce30e80828c4f422430590828c2b447430591268b7f004c5bc45b98d4647ca017c627005d16c603b806f1ef5148629090f8890300cc240456ba17a182c85c4529940a24ba290c8b700423c4a1fcd0931db625bc83a432b850a2d74475412f8eca16e2017c12f005d0c561dc8788809f0cac8e7402f805e013c7ee861d0e0a19ca027c3f90bfe00bc18a804f0a42213c1fc86150a8e3c0488390a900e625fc2948aa3206d14861fc85ff062a213c1fc85bf0c2a151c01785290a3a210429043f9862a013c01783f90b6215ac3e2d1030c1643e22d8c315009e00bc1fc910721fe009442790a900e60d6c4bf86b50c3a14a41ff81eb0f8a089c81b840711c63c021fcc31507f215ac4fd884e8ad7213c075825287f30c541fc802f109e187429481eb0a3a0794290c4fb0a420fc42b543f9809e048c1fc45a9a27220c42c8c2850b21148687d83f121491476853860b21490fe638284fd1c8216a428e852107f216c40b1484f825e213c017906f0c3a1c144e9484f825e213a443c01b13ed213e017861d0e0a1e7630689908e0f183487d46f193a641ba339c60b1fbd17ae87d856b8c164412292d05120ea0fc61a1807307e1139601a826287e300942f54369804a0d6e1a1879c84772d440d8823b176d0ce619c8013002e3a6a017c315005d0ce679f80111d890ae64a886f1002a006c74642b58c163d82032c1e1109e0edc1c1402f805e013e30c852507e21a84091867318d21394004856b0ae613dc443832d08260da423f878919be0ee438c402f86b6013c0178339082e1c1c2a38b1d0572180c30a84f700ca0b4405a87ee809f0d6c15a804f108214a450a8e8b00263c8250ac01700223a8a1adc54b056a013c260835b141f283c752801b1d45283e00a80131f391306260801500323a2a260cea500223c8a1b2c69d09fa00ee091803a856b0ad401784170a8e2c7415c860509fe13dc03284c106c927d63058f1e856b0ad4420804f0c3a1c1429484fa928b251474f80171d91251600880131e8513ee27d854d002e24fe74c860b1d391536761860b1d8d13ee0088013142510e676d8013201d0d6e27f82e3020a20842a6835a856b10e450782b50c3a1c1450342b593ea013c15a8f55002e004480787071db50ad6027812309f600bc383800f12ae021c23882b5128913ee027841f12a213ec27f82e306b614742908163127e104c3ed4a0f809e006c00c801513ea283c19c870714273d043058f3c941f14a474646a9a0b2182c82a443988721aa2503d0910c16421a354c04f0d5227d601a88348d5318544fa802f0d5127d629489508873013c00d8019002a048c21c8035135d)))) (q (q (ReplayFast.packedGroup 6 0x1aa482883c5065226bc26240eb81d60bcc04282ad00ee048c0148329005a048c3a342ad80ee00a429e812307c60ab424c82bb1d723e74147894910ee156c00488d506760d0c0da90110d221a8c61e42bb80ee14f4091846d0bda0bf443b8859141e004c1478425177a235410d83430b723b72156c077005214f4018913b057201dc23682bb116622842ad850d055a13a430288b709de424a46ac46d1462275c50745ed8bda1a744578ea5141e156c01182ba8e8f01dc29e88fd135e1d1c42c487790ee22ae01380231d4921de4d780770a7a0ae442cc46d14611d1e00b85708a7b13fc29e83e081d70bcc04288590e8e41bc09180eb14691d1e01484c91da216147d98073051e19ec6638f4b00f626bc1e287470026401427f810505f3208419882f88e8f01cc1ad87471165216623a8fb30b0b00c42c243eb87d60892075c0eb13a519ee0088858898b01c47a342f3810a0bcc828905308da131482e8c8310ee14a2262c0851bc24142179c2f3010a41b403b88ab20f219ec083907f08da00a426285ab0a3641f419d8da7228919ee46a907f0c3642041a19079005a41b403b846d0c1641f401488b11212401c00b8f4d08c618c44d788550646206c02f867b048522ae04282f31da622ac4cd4a37851e040c06b8865a37a463c428886511a122ae083907f004641b403b846d061616ac28d833b228a22cc56f855b002222ac8034a3180ee198c4648ba094572f6c83c499b85e63b4c04288d520fe186c840834320da266c7da89d79052206c342499ba102008c8368031116e004c222900691ab4204435d06d0cd711b438642f390d60bca323cbdb210d0bce04282f30de1176e0378f4a85e702141798107122241d4802890f1e9600a432342f3810a41dc1a1899b146241d430d86990bb63ecc01482f28bb711d4039828f0d0a199c46a88150a1a19aa179c69918ee186c83b83431096145435d880f15ce44d47a5864900de1e541229005050a14242ed82f30d9d266e0428ed1004614544078f4b00de28cc837486b80ee11b41c3c51513ad03b60099010810b021407684610c4d03b6042802b8c6e41ec0fc802b012a422c63b86268057009c011802a810b19bc04280ed10d64002076c0850c6e414c0fc80ed012a416c63b905909da022436c8465190503b6013899a812b144c2278ae6810b113c68682cb089e18dc0428dd31bf21e641c740858c4618dc63b81f9010a0e1c840907f1e9a21c451a83430eca01bc2ad8ed30e5604c446b40858c4618dc63b80ed1eae3d541a180950a26021479140ed83f228ac31b8c77089e273c3118a371dba3b6c1a1851301121c54076408581da021438a4a37857201bc01187ab0f6245bc42b8939811224e2519c01101c928c61a18513025d28ae0168262945301bc510c0230022287e28987e0941311d4036895a93df142404e42cb81120b2a34ec69d08e51f2636c87c910e11c562ad88708c0311d438a43f7811211440e283f70af61802334c4750cd107e600681f8812b009c04a827480573b5c0158fb893373ebc011899a870f021483d9053012a3ed21bed1350d750dbe38c892b0bce0dba165c87106fa1ff416583c3070e16ea4cdc02b1d99191e289806f0c8e005c8398877164122668c188748c8f005c3234897889e2cfc045837d0f321462435c089064909d643882750db11e5600b87e08cdf022444c450f811217ea230c44f167d0efe00486d9069e49145e841f9924617ea072c0230816202a002c0e500ee01c403a800500d6000c0dd854b0c3200d41de81f90c1a0efc1f7848102c6143c16e86e11ebe26bc23081cd02e6100c1f080bb080e13ac08088971c99143e50490191e7a0a743848461039a325416380be877f00d450481bb0a9618641de804f01b63f1c7d38f2d05ba05cc2a08d2513d23fcc0b185630b12171c4f78b731ae10ec6203840283f301dc03a854b0c1a3abc3708ee481cb06ec2a58035077a036c3ca81f901ca12d468784a302c617fc4f4866f006a128c68780150c320ec42b1860d0c1e28844cd8a1f05ba143a072c1f90f2a06ec06d886b004218642408035077a0fbc0b18081002a0ec43d6855b0ac620c4306860f077e287c4cd82dd157e0b5c2878303067628841128461039a02ec07281ae9337411412f8a2a90d7152c3378015006a18641d887ad0f6212ac2b1881b10da46f4306860f077e287c4cd886b0d3e447a4cdc69f1fe521ae238899710d612c4147843f144209640cb88a782021baa1dfc3bf1c1107e601a84450f2a06ec2a58619006a0ef402780db0752217c08f81f90cdf007c45341f9802a00d430c83b10ac61834307866f1442287c203850f05b607e40a98a830a12040c7f748a78c1a33b23cac1bb0f2a229c25a85ff133527a603d84611a71266e32f80350c32152c1f1860d0d1e266c7578ee51e2a006c4f448a78f2a06ec01a83bd0c32152c51483ef0902058c307860d1e221a6463b825f0cbb1d7422f83d9167a1b3c453865c9453152c514860d146528a63ca80350376186406d854b0c1a183c7618a2900363c542b183b08f2b152c0dd8619006a0ef4027811f088a28c468784a30f2928ce0128eae946300d40dd861901b6152c1d4860f0c1a3abc7878ee508e20a3c5148d831e2928ae82281512091260616985630a4313ac21641bb806a18744c080150376) (q (ReplayFast.packedGroup 6 0x1dc17b834311620d1430582f8868b008476a42f981b614d427580350c3a0d0c45887eb0902107c01083f91db20fbc1de8c770d3219740b142f781b61874240803520223b740108b5b11da424c843855b07de0ef430581632122117c3ae825f108a1a642d78b3d0d9e073c17b42c381260154801904f00aa4184835853509da419c1a1856308663ec427580771d9e00c40108b390cda22da049c05501260acc36d850e81db105c2a38b1d02ba03b2159d05f200a152c0098ed0826b400c0098ece81270154049813504f7417c8288fb320ee152c1ad801f1da104d60448055026a060e1f988710586027209ad06b209e0da47d840ed8c0604d2049c0550126417c828906d20ee152c30e848106863b4430f906f01da3d2c296834309d62be483a83ef04be274a076d00502e6008430e806f1d120c8c26a87c3044e41d41d88050818f27b43d5409380aa024c3038cd320d607e43038cd3209e418480180810f6e24147678f4900de031c34c80b396b641a2049c1f900aa024c05940c7a0064184827906705be0d0c276871522e502ce05985f50ab615bc2bb80ed20064184827906705be0d0c2c9409380aa024c02a87b7018e15bc2bb80ed0305031e3db80310102031c0c1c0211d9d024e48280b30bea156c2b7857701da413c7a4834301261b5c03787aa81db00c4243815d0c3a100420a8162818f121c30e84010bda070421b40b3818e41aa042c0ed1db9015601581230166060c0428087001e09ec80589570026015476b427b816609ec838818305663ee42f9802a856700ac04282b31dae00440098f512016071427f91590ace20820d0c4ff05f245620c1c02b0246021404380b304f641c41a28fb908de01d401383e3093200ac51a8ed70f4626d489b855b034222bc84587130d42402c17e818302e60ff44f5427b8056021413d842e81bf146c66b40b3805602140598561005602141c381230002000c06f853d010e28d42e1c2890571037e00080030a7a037c07082b88ac3021401580b30ac109ee3a5827a8ac30e1c2e1802b010a178c09186a1005215844d780550511178e45f80848b870e1c0158085068a170c23680751141170e0918087146a22ac15d4561879611b420f89030bc626d21e5c07514190e1e0158387024641bc1ed89d2870f0e1c04286450056022c091857d07950e1e217907720ea0e1c83a80850c72235419d8144885f02140158639112d0e1e504870c868b161401540978ff644c2015c345012e41ec042802b20e214541c38fb908de01d41e9895b211a10bc6f9908a885f1454185812d1aa90e1e04b907b010a22fc042802921160c2c21382d9067605143018082868b025c83d8085005641c428a86df1f720f4c8468643068a2c7c845434588de1454014830b0d1a320c429842f09d61ebc805402b812e00aa138c02713ad03be1f083dd09d6101c4dc82d2812f03bc0428793012e190c1388b1f068909c6042809700521454407827108da0e1c001890305070d4c6ff42718c862c7c01490750616109c16a82d9067619e483982e119c9025e04285c310d641b431c800b001a330413888bf1f6a01d402d84eb0c3631dc0ec8097061e158411282831da522fe31c8c9a8b8700a404285150c72203c45f811f0b8522fe0148de113b201c47ab45c38a2a00a483b90051e96005c48185c3193627e22e1c30b0b851e4e0fc80ee8ecf01b450f40ef81de1e4c3b380848f271b7c07780850f2637cc0428a39010e14540148a35117d28e60148de113b201d47df48bf9da20a24481886f80223d2a3c9c0850d17022c345808b1ce11d9e83c860b20fa1c2e31c8c768dbf21bc042468b8e2a2c6a144c4630c6209cc332870b051115660388011136913be036867a87031a64387838081df02142ac84ef01de0d1638d8029047a41fc836830b0a3611b459788bf0f2616ac4288853067645fc8ab874f05aa1b7c35783590ec61d9c83e869b1d0a156c409834481df00a4345907508da276458d806b00e201d42ad8f551f7a0d4c15b81b501de26ba345c68b10de2822345c5ab0676021c3454a0988da11d47d9468b96361a2c65444ef89de21ae840886b20fd13be27789f9a126378483a44ef93f213bc0418603028a0cec46a85ab08da41da4fcc02908ea1c3483b89d780ea27622acc0850682021432289d7210241fc386855908ea3ed24ebc085011628d43df89d71f7a2334275917d1eaa0ca450449d780520252481c9d7120628347d949d790b222cc2368fb293370a1412c8e7c929f26f44a4c4eb00b513be2778fb2920714cc0368f4a91fb01dc4ad48d58a3604ba450cfbf0e1a3ef243bce1301b1216601384751165212631b88448bf316ac83f40eb868604ba042c0850246021407583db0c4d159e2b385f88d5311bc518408581d60214838905700ee41ec354811f0a2a00a44e1880f12ad1d1e28a856312051aa60759057010a41c435487b71f721d1c01689ae8e8f009c2378077210628c44ab890913f11aa60759057010a41c483d85151dae01dc35488b9211a1d1c083908a8e8f14540118b5b06160684641884920151aa6237861f1f7117b601889af012116e642b886d11a113be43c8fbe898b41f43059078884b01dc4ec4329929e3b6a179c03108890ab6289890681d7021417980eb024600a415642bb8f62215c43688f8855b) (ReplayFast.packedGroup 6 0x15da096c0291efa10947ca40cb9246187c2db861712a60c0c2e180cb209e417c2b1842e8197187c49185b712a60c0c2e189530606032c82880d98ac60b0c0e984a71635032e50888311106036423180ca81b32844418811f01b2145457d87ed025a40122e7c0770e8d170e83b905d20d601dc6ab8515005204b44e145b789de187a2d7c01900363cfa2d5c01900363d122cec01900363cd2263c343098d1236014889a815300c415480a9091a067c8a944ef823e13ba2c9c43f139d163684e860b213115de01489c28adf00ac83042ff99120bfa2b3c35506da1f722b0c51701d5135630690eb219e135488644ef8056013226ac46d0b5510c601081730861131e16e847d80de221a23bd0391d7e3ce41a1806f04ba2a3221ec005131510e616e834305ae455c4c2860d1b262ce221bc60d21bd10be03b8343142220c44169147226a234c4b6842a881b183485d4403a0720fee44682f887e7183489243e78ac6284445b87ed10620f9c48943d78c2e0aa401885b6871b01bc206404d809a419217ec03117050be616e82d4859f17c42fb850a858b00c455d85dc858700a428a8e7281db197c02640d980ee176a047c48701da1cbc04740b3826a250c016914a809b0154059802f009a418c01787170dcd02ce059854b00aa02cc8309063009a18d41ba810720d2182c833869b02a21d5c275825f13422be2059c0b3058a036c02682cf0c860b0c30e830712be25342e1801f08e201d4321861d060e23c43d887a30ab621b48c78353056e265c142843f01b2074c0d783dd07c2105489e405780ae1bc2167c0b3009a09a402680b305860b1413380350c3a0b3c15c854113d2382c231863105ef31d41f042cf831e382c31a895f08e224b400f881b0cc636ec258418f806a18740c782cf164d0b16059804d01e6049e3208057806a18741f9844f013a1aac02b8b49024d0b0e02680b314320922134ce0b0a5109260598249009a099e76a8e0b0b190926059804d04924154705895084930134059824904ce32fc70586b884cf277c0594249809a02cc30e81930066004c34f85b7058a0084142869f00ee120401987ad1036090412c9213087e118c3318b9b08ca10120c9c61d07aa03ce70586f08167013402a906101e601547678b371f6204d480181930492417c03a8df3016509262c082c28327413c03987ff0f5a1e8c436881b231e12c412c904f051e258482f8471132e13bc0cb843f114e3d22079c04d05060154827804d00aa418476790030326092482f807701e509362768c8c8493190458f85cf20d23d240378b5a832701548308ecf200624147a4806f01e72d6c083906881c30f6c373404d81c20154026812301e6064c0e5c087024628d20c9c02f1f6241ac82783430d0a20648ab82d707b60b7a070c04d005e015476780f3166e3ec4070813520d6048c043819320be126460b8471125a156c41888af05fa0b7c16b833b0e42286c0d98c271e9207340e58760832700bc2be82c281e7161402640e180aa0134017906b1d9e04d482780e11f622cdc1ad40e1824600bc82781351d9e400c835803122763d2403780e120be03cc834861b12dd03ce1a184d481c315f42fa409381b641b2026c04d0a9601340498055200641ac83080e10006250c079905f0ac624347d88471102626f4434813322ae0b5c19d893081e7114429d856f0aee2492070c05501c2417c02a90610ac61afc7d886391bfe326c19d8c0720d1038604381f914690136079804d0572024c0c985c2809b01340798093049203841444193806a26bc30e829d0ce632541fc8403087a099c1eb81928493092406d85630dc20f2c4f288ec849300d430e80871dba3d5c1248fbf003e11c4277828504d23252124cf5700e20bda079c04d012601548019061026a01548358ecf0ac6305c7d88a2f117e41a2026c09300aa013415982b901e604d20c1c01f09dd01361248093009a41b40438182809b0be4124804d012503ce322824c809b10bc07990051da205cc517907505123ecc00f8f4b00da040c3d187c3009a101c3ed840308ca2d1426e81d303820bfe2e385828383021c42d81b481e700d430e815d0e5e06f40df848301e607042b782ff02c60e342ce41c189060574043853b07f6070418c442f806a18747df90771dba007c39781bd037e3d5c20bc28508ca13ba17cc2490dc2024a124c05520be024c02a8ecf20c2400c04382491f622cdc161857708020be47a44401819e12b424e42f980aa3ec459b82c30ab6165c8b784d109d6111c24e86d8858714ec3b7843f08a211947a4806d0822266c33d42498c8a021c14e8031098e05140f387df08fa092439c81a510e1024e02a809305f20b0c04282b9026a036c2b18345068614d449a84eb08720fe42198a0e87f30f7c5d98aa707de228a1a2d00100263b3217cc54b200641ac830904f0ac60d0c29a84eb09da419c1f0843f126a4534502906885870b0c04982f906890ec67668a271f5d0d1601a861d01b60d1482e8ecd1f5e0e1e2b18a26868b00d430e834513ca22da1a2c0771f7e3b7400f8471051e24b43d1867b0cc6206c8c78f57087e12c46c380d685f30b0c04980db05f2400482e8ecd0ac6008447680711e8e41543059059006a44ec30e848108c618c41f0840709d6097c16983ef10fa416c28b847685f3024c161861d006a))) (q (ReplayFast.packedGroup 6 0xd4c14283d687f312bc02643d7803e01d425591bd182e11c42ad8876871b0c1c2a5838c87ab00442b8438f90de3b421c6c03504a30ea401a861d0c8603b4805825112b90e16076900a860f0494076854b0c3a190c183803523fe0944313412982520d2e1348962864701b47ae41298646187409483230c3a190c18382ea8647249c17cc643060e185c63b873e85e7344c7e842eb800a1e72172c02d07510b4601280211d510b36779860b1ddd0b263068f8e858f18cc27886810ba61a0a162c60f0c1a448a141c05520c909262c2802a8403006400d8f3883271c74378413b80aa02a630b8d7480f302a43df402b80f200ac30e83d50276024c70580db12f104ee03c802b0c3a32040c9802b037604ea0c9c0790056187409d8e0b07aa1e7209dc079020e00ac03c81930a96286425a8081027627020c9c079032600aa0eec019002a3a52015c079050600aa0b3c9270ae9044e00c80151d2503de855860b215d02f65518eec811f006c00a8ec080bf006449d402b8056017c04780790c2e2ad44b4408f80f2185c55a84c480bf00ac30f856f12d201e40188151001a243c07885010a0a11640b18167046607741a580f705920b44175402b8c3e01e40158617156a023c02f8443209d017e30b8ab50d1e254c181805f20ce33cc7418a76811f01e430b8ab50a5201e405e805f9502254c181868f0c2e2ad405482a9001a00c408f808f15b20b1407a83b706a211941eb811300be0f7c27589a9035e156c268887f110a45fc4198d7f05aa2c3c26b40bd80f21a3c30b8ab507ae185c4a9830300620aa465180a91502003408f808f0f4a2b6416280f5076e1194089805f07be13ac4d481af0ab6134443e887f117645fc6bf80bc8057187c124802b1246258c03c8107023e1454014880f0b3a1f8442782010bc24052100c029040100ae015904e8493187c03c84ef0492183430790db020e047c0a890dd09d6284c81242499246187c27780790c1e047c28a8029101e2b9c22c824900ee241c2d78576849300a4083838d067608cc88184d7046b0c2c21382d4846718d434d81510eae14e412f42018616109c17c419da0ca03b40928cf282df154c10e414585ba2c0c17c412d80520ab205ed07520de41cc2898800811f185c15480311575020e2dd838f121501e603c86e1011d01e604788bf011e248c03c87970ade020c301814506761e5c26a891e8107020c047c079017a187c047809301b6259a05ec0bd12a60c0c30b861f00f2047c096892302de00c449483430dde08040ce8f6700ee2374463846304b2219c776419d8c2e0674100c60d199102f630f8079023e04b4491816f001a00c4100884b0c3608cc84b90c320460d0c463807705ba11f477683231ece044c11a80bc84670804494861b033a259a100c2e5040242b4851866b216108061a1860d22122354886419d868600a427388b082df435c859904121e6006c16e8077005212ac3d1917f226e23e4889880312a504b630f811f00f200c48309007210215bc82982a90c2e254c054834300520c0c66382d9116e01dc4188013002e23748a38ed31e9a09648a884db10cd01e603c861d0c3e0034018854b025a0a743848c95059a0b1c39c819d049d04b603c816f000a05bc096861f00f2023c25a8201023e023c4c58031077a187424083ef02c6023c2a58233206211dc30583f90a0a40d2119c343138a00c41de861d09020fbc0b182dd08720b5c1fc883109d614143f4860f0e4604e2100c54b023e25c41009015215228bc77042018ac225ea0b7c12d0c3e01e404784b50a960bcc124907120ae402c76b856300ee008400988ec8277047c12490572116402c5168ed6825b187c03c808f096a04b4097c0050e0d04b608f80d981da4232065d05d21263b7403b8b5b1aad023e30e84810062121c440808f0fb617342a48b6680f304b406c80cb0c3e10dc09d85630f2e047c03c9027127a180c30d814520560cec28b812e82770364096892312d504b606c80cb1246187c0b7813b0ac61e5c08f80791bc218348214079801a0b74096833b033a0b5c8b98385106213ac232914700f20f82096c2dd00360a74096413b8f2e047c28a80290276412c4ec8ae700e2118c7a2416f8f2e047c383813b206618e46ff8c9b0676235481b413b853a003400d82dd0bba0cec096c257049e180c12c8a750e120c0c11382f922be080206cc0cb0f2e16da065c0cb01b2258c49180d9025a032c30f811f027601dc4a98303086e0d0c2b188dd03f610b209dc13b2199036609680cb124605bc30f840d12a60c0c06c898a82df04b406589230c3e047c4a983030466254c1818a11105648d489b802902de32140e984a6846708cc03b83fb0c1a35aa119c4030a2a00a4037880f1ef904b606585e312c6178c09689230196187c08f8031068604ec03b8563126a10b416d82dd05be375c81386991096186c29a88c7064613ac75e82330ebe1b3a216c2d722e620c42759147085904ee1a1800d2042006c16e847d05ae3d9441884630fd20f842758e4d02763bac0db8d068bc7178c09689230196262c6f0899e8bc704b4065861f1246047c1a185cf071b00a428a85dd0d762b9c89a8463071a3ce22eec2dd05ae176e4158831226e272a096c0cb086e032c20689230196187c08f812d0b871454014880e825b16ac09682c380de) (q (ReplayFast.packedGroup 6 0x41dc4d784a3019627a468783bd02c5036e0028057013a01f41b3814501b102762a5802f000a055c04e8485012617fc134826701b6000c1c7801104ba27ec7a340db803e00d430e83871e960944828409d82ae0274017800500ae00d430e80db04c2024c134826704f63d448388011070d099e7d782671f650a3612e82e484f709ec1c780110ac627cc7a3427b9af209ea134ced11d9a099e1e5825d13f5098608f84e484a301b4063c343018e44e206dc0db0139055e04e802f000a015c01a861d1f7e42047ab8edd00da004400f87ad04a24234242815720ed094606d905d051e060c23284710fb61aac83b854904c1036e01a83a8813b152c00280ed00ae00d430e82b9013a036c1e580e704a2158c2ff825d103620c42c883b084bb158c8a3888311ce10aa128c057000a187401a80ed0572027406d80e707963efc7ab8edd125a055e2ff905d05ca289c19d80d3050a055c47582c70d2a11aa069c55b003e001c8ad87a3231e040c0c180d30842074c48080a081cf42347dc83871dad027615c800500ae027424290771f663d2c768806d003e1eb441885ff20a20d0c5088d1922710276076908d20e23ee41c28ed71ea2007c04e859720ae455c0738a10847706b41cb856683f706dc0d641059042386c08241f78c7a122a0ecc8d708ca18fc14f86f31112095a067c50910c604141768820800b0014067891c837f13fc5a640cf819e0014307860d06ca436a0d0c81b10620b5c0fd82428227217c03d80e3838a0f140d040cf819e001408980e30c1e183486d9099219e43141a18563086643643a6893521b906f60c886ea80b3158c03a9147110610a4169843f09d6041441083d9066201620cdc7ad170220c44f341438a420b4a089c0050286044c016860d07524092089c143019e001402b84370c1e18340cd828900ea044c0de8eef003e24b446b90cf0f6221b4442856312820b4c4da84290a6e11942c786f309ea1d8c44587250e5623941af8754837b01d40de801f0f6221b40df82f32046434c2c98804837f01d400f87b110da158c6bc8429204e164c87041bd80ea3bb475e8ef10ac611c44da801d0751066e3078eeb20424324144801510c6273c7b28407087e06ec0fb8410828b01f40ec827312b1050e06780050036038c0a282890036033c00280e30286051630690c5028a158c8674145805a021c0c6860d0d7e43620a1c0e3019e001430690cf05ba006c777814310622f3c16a833b06061bd48628d7921b1050e00f87ad125a26aa071c00500ae10da067c623028902be228857d015e114c0a187b481470f243a091e080ff191403f8451019e05a451a914b18f6038c2e3819b08020a7c051419d80e60a320a2c145000a015c30690df1ed20d0c23e82dd124e27bc8124145800a03cc4b1408b889e022c4a3853b101a156c24e84d109d6111a079c08b0bf5027600f80350c3a03ca002c057013a0012097c0771b2d039e181819c813b027402b8129025e0d0c0398145002a007c07385a8828b04a42a58250813b015c0a28005813a00144b9409d890a187404e41bb803e01b40dd4145825210f42a5803504a2005430680050c720a247ba806d01ce20444188145075240c20a2c0350c3a2f3c3a48144826f0a247bb4129890a187402b809d831e0272079c1bd082e06fa04ec637089e0274485840f0f21015e0948057026e03cc11d8ab720be3ec4832863508e20a3c039831b04b212c462c8815087e20244ce8dd2847703cc02b857481e7015c48e805701e608ec55b89268477243c49340f3826e015c09480f30c1a3da455b825d0c1a431486c80f1087e316209bc057026e24747d8413780ae04dc2ba85c10c2e244402641378252015c07981370b82185c1ba8757010506ee0818a82826f01cc2e084f30c2e248412e853101ce206c30684b121b103ce4938057825208f402b811b0a9603cc0dd81371f663a9403b811f01da3e747dc8b5b0d1e3ef209bce0b026d06ee0178268826f046c0dd40f38252015c08d802f0476024c039854b006a187411e82a314aa099c0ce801f060603cc08f82b7070a1eb40038a2702e62b7c21882e50fc6156c26581d3067604dc0d742a3805e024c039854b023e0bac347894d060e182c804801305c20a8a183d08f16b64032175c0ed1aaa0adc84483fd054713b42b4423b9c16046c175405780ae258411d426993223f6a11dc23b1c16257a11dce0b0377183c7ef869f0375015e094802f00ae2584049823d132200bc4b340578252152c01a8961047609a41518057135e187455a83d5125a23c42ad82e50676108c30e8ab506321024039860b060e2854804431980e6423c1838a1520190c1e0398b5a85cb20c440d832b0ded015e30e8ab504d218ec02b42a38c3a2ad44a64269800a187455a879c8477382c11d8267006a189c4d7828f0de211c40c1857084a300144c2423b9c160baa0cec0350c3a08ec475412982520a8c128904f03aa0672128c25104d10ade07685bd070909462a5800b060e0942151c2b7069505a60068a7908a205a421d411b8c3a0034320815d0546120c18c86ad02350ade09482b71be6075439f8926856f37cc0dd861d1b8e1e74005815d037e0c8420a8318825304a415b8269209d0ade1c6834107f20b9415b84af20c90ade7d8905f1d9e0ea400482b70022175c7a442b7856e) (ReplayFast.packedGroup 6 0x18347f7863905f231dc0708ff0818f0014045804d809a143c4b9409d80fa023a026c005009a170c3c38966811f09cc31c85190cb101360028015005a143c026865f011e259c01680c9004e1ec4050860f013a0394306879d06862adc87d409da1521d34853404d8a1e259c28789ad0a1e009c026860d21ea0274852404d8f620132057c0730645023e035807300da031a026c60d0c7203cc875879d014231dc87c4015809a005426080a3141d00560478123009a005400d800507b602bc07181131365038e2f982b8815f038c05781131389038e15c81d103b9023e026801500320014071846f0c1e016c27581050c62028c2038cb5011d041600180010572242474e40cf838a01ec0ea818d07120a0406781ad020a166c2c185c90b8e1bca051c4630c6201ec08f8293038a217c05186e90175038e02680150002001428781dd0a563be2064c0870319028642b8885014101fe04389b7053e194412b8681100e0d34343404d81c60d9430680c900fe038c00287c7004601340948077033604ce1a18ff282531f1c011860d02521d347f881331f8a3f3428985630f82203c501413385123f8c7968071143d04a63e3860d1f8e008c31c828918ee03847f48fff1fee3cc42b1846d0ab103867f98fe310f23fb2026c00501c601fc06487c70046183455b82f91f8e01dc083804d1fe20ab47f640c980fe038c064860d08c23f72064c07f01c60014070860d1fba183406481291fd63ab41a180230f0e1e7c7954129811204a4011863704ea31dc7f84129811203243c383251d6e3a2c2638ea281c301fc071860d1f8e18347ee860d000a3abc0118fe30c8a31dc043860d04ea3fc206fc12308c2390427e850d168e01cc013819b10b20d0c38e910080ff038c1b2807e818f3d6c0c68f7680ff001403f80c7004e1aa2064c69b0b02329c064810706c5031e002807f00e6009c07180c70c1a066c19d8343221e30942c090ea818f009c3ff888510ae01cc04e860d03360d0c063893921f5031e4428ab702a2041c275890f10ea3e4c78c80c7223901fe002808b00fe183428790a480ff001401380e100fe021c30685fb21d501fe002807f0117009c070407f800a038c17c80870c1a009c03f863f18da17ec33090f90ece3dd203fc07f0e16022c036813708ea3214429874f05123dec06f8f7c8117183401387a3226e43e430090f480ff1834013808b00da191463b83e300fe02547c6408b804e0f8c3d5916f011504060368f5a81db183430780ed0be64112076c46f00ea009c09182dd0f5626d42998abf0fce156c28684e309d6057c09c40e7868616b2072c07323660682071c71f000a009c287879d01c301d406cc7a3095644dc8bf88d0819b009c23a828f034612c2065c7910f321072063c40b018d032630b863d0c11031e11481ba8167145407240a1992e2c2c43a409d80e611d44ad40938c06079a02cc60708e5015e01380231d6d0136307860d1fde1c5c7f1400788ea060a002c057000a024c8358fb1000e0274827804d023e016483180a10c2e047c016826320be0d0c2b1842f060608945698285054e0ba45009135038e055202cc11f005a098c82f906b209e0d0c141828f086611c42b18149037e4182026c00500ae024c835809d209e0d0c7d88073000e00b4801804d0c2e02cc4a18059106a417c8308563085e10b41818133044a0b4c14286c4816741ac827802d004a032a050c0e120c10276003802d000a024c04e405992860134059863d02d1012e03e818c800f00140498fb100ae41ac76780c7209e01cc1a180d90012002c0038011026a3d240e280e307ee033c830905f014601644ac881b1185001e002809301b2002c02b906b018e413c1a18fb100e63b3c59b836907e244e43d58b81050641a4142915704b2185c50882d706060b6c10f8227000e012c0e28a1c809701cc3d187c30f561fc480182df02e6274434c8101019a0324375816b087e143433187010dfa417c3be870f04f1001e827834300e644e41458df10f56455c50883051bda0a1c5c082d706c2213444888ef05b612ac89a800722b61e8c3e183f120d2338c46c888506d23d240818633108a012c16f817102be05640a9814f09ba13ac0db8465235e133c05085ad0e4e165421085b50ac9036604980051d9e036400880131e9233cc4d740d980ae0014049906b1f623b3c59b80c7209e032e1a1807306b644e43d58283050a455c30b83ea818f00140498ecf010e027406390610196004409a80e31e91032e0028093018e41847d88ecf166e03cc82f809d0016021c03a892d000e20c48ad80cb01b20a0c30b863f053e26dc12b825906760d3416c82d706060b6c10f81d7066a12cc0a78f49036e123a06cc00501263b3c0438fb1166e03cc82f809d018e4184496883100ea032c255917f037e265a065c04d0c7e0a7c12b833b05ae0f1416f40c7800a024c02b8fb11d9e2cdc079905f010e41ac0638011026a05147a440c78ac601d46bc89b5125a0764141409d810e06341d4804c8127152c04e802f000a015c01a861d019604a4049885f00f603640c680c71f5e3ecc06dc34300ee0a32063c02f012600d430e80c700ea158c12e881b106216447668345144d031e76882b320a2007c03980c681b303b415b80e720e1032e04e803501b61cbc02b8005006a00bc840885f01b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b603e8463126209cc1f080bf0cb6169c1b8876080ab438430590d8809b229482640018002226464b404b889e0f841ee834f103e278a00dcff319da27dc7ee40198b96078200ac90b0f32020a002c019002a006c00280551f6e1c7420d401b802a00647da801b000600042878fb3000a015430b8fb700963efc20d8633108a3ef42898c79087e0302025c015003200140368fb68037006400a850f1f660014025802d1d4a01ec1e28fbb00fe3ebc03b8afb009a20c47df834300360b5c02c82e11f3901fe00c8015009600240168ea500f6143c7d9800500aa0a7c31f82570676006c33283ca8037015457d883116f6006a03dc0150032143c7d980051f6a01ec7d780770aed01ee00a850f00323ecc002851500aa12bc7df894110fa44dc2528fb68097006400a807f1f7e005400c850f1f66012c7da807b1f5e001402a8617005222da03fc0150032012c0268fb480f7001400a80191f6e01540ea83db0835012e00a80190a1e3ecc00280550c2e3edc0258faf00ee01ec7df834307ce106c18182250c6621141428fbd048a144c512881a80f7005400c800500db015455b841a803712847de4019802a01fc287801b0032001402a861700f600b438e8a0700da16e429487b310660ba414283ea80db064c02a401b8032072c03d40198a1e01fc00280150032015404a80730116182c04f8343003641f4836874d08de17e200dc02700360154839874d00da41d204fc055210241dc848846f00be1d340704095a0a241740479052811741bc83c9087003711bc0654019802a0064016801a80ff001400a80550c2e2adc3478d7512c201fc41484091182017c185851b20f2200483e407fa0da41cc837907519e22c2c158407b800a005402a83e3003201ec03f84630c621c7431983e109ee3924042c6930839006e00d800480ff021403d8019000a005402a807f012a01548cf808b0a4a41da03fd19f0c66119c0918617071201fc17183e109f213640e04095857217cc1c740858032001400a8055089e119c1a783e109f2136421a407b8032013600280150275006600c809f009a005476980130146401a026c015018e013400c809f0192001404a8013019e11bc04a8013000614541e988251aae02142ad807b038a08ec45a405f88de009c02f40cf802a028c80240c9800a005404a8013019211bc02a80030a2a22e4067808481c3424c065c5151171032602a80cf200901360268018818f001400a8055156e131400280270032166400a805508c61a3c1f08c7909d641d42378c82813f006404f804d000a0054045906c813f00640028015009a0a240459051013b01cc2bb40959dba023c768406d884e2dea026c005002a07dc02a4019800a005400c89dd009a01b41c780950022023c7ab40959dba023e28a83d280db0ae400283e3089e2f441a789cf01960f82026c019000a009c0268005002a0e3c237802700aa1a3c194805f8a26252463e404d800a005402a80950d1e0ca200cc0150032013402f8ed3000a11bc03a80151455017e002846f00ea009c00a88f30c8e3b72026c005003211bc03a8015009a28ac769404d800a009c00c80750f4644dc00a8055156e1a3402a868f081100660028027002a015430b80190a1e41dc8368f4b1da201b40988103106201348288343142244e41818285043e315c11384eb104606ea026c005004e01b425587cb002a01540ea8389009600244db82590172027c2ad81fa8097001400a801b8192015200cc005004e005402a896120da3d2c0368a1f0d1e41d200ac0150032013400d804b005a217c4ba404b80320e6c0264019800a012c00c804d0036016c27e80e280970064287804d0036262434e879c8033017c00a808f009a0064016809d126e012c063409d811e0134002809d01c211bc001894f003618341628293209103862378003129e0064164409d802a143c026801b0032260c306802d1391017e047850f009a0054002801901ce000c02f80e108de0dd4231863107c2027420384eb137a18340fe90bb0976447a070c05f06ea118c04e860d03fe07f487d88472149017e02f801901ca186c6d180e080bf006402f80e7926e0dd4231809d018f18340ff81fd2156211c887405f818e11bc000805f08c603bc63c83f280bf031c23780190006000402f890901c1017e2d5862f00bd031e00c89830036000423183e101ce14243ce408f809a0014063808f156e118c0838409000231e44b440e7a06e31e4817408f818e023c02680050c62243c203860f0c1a07f429484bb2235031e026801b0032183407089111e79023e00a80e700fa031c1ba8463011d039e287804d003600640018001002a00b4002810701920ea479f82011e760ab402f40df86ea037a072c60d03fe07f47af88471f1d0386306870481bf037c07040c783aa0442026c0c7009a048c1ed871e818f0014063804d02460f6c07640e38be6183c3069044818f013400a80c706ea1c743ce80df869e113c1f085511231031e002804d002a0dd406380e10c1a1e7406f90a481c318b4230844f01060f842d2876113c60f0c3fe40c7809a072c00a404d818e246c063804d002a00b400280e10c2e183c3068fef156e1d347f98ff10ac6127c2898465128221fc89a88d301923f1c03b80e681c3031c026841f000a0f8c30682af01c223f47e340e18c1e) (q (ReplayFast.packedGroup 6 0x3cc70584850d3e01441ff81bd060e0f3c2038227045e07a406481090c163cb47e38fa719da3a22084c7c302123ad44718fac8213182c7578b5b1f4d03ce0af80c5000a041c55b81bd01e6185c0f5865f02120ee48f2822f134a0c140ee84df1b3e087c12c80c701920a1408580a1143e1ecc12081ca82171c6c1518f3102223f2a084cab700a2001408381e9050600140de860b1d5e3cb45148fc681e703147e980b3956e02ca062c635163e031400280f305b6081c1179165061a04c2079c0c51fa2001407982d5106204c444182c902a2209c11c40f386163f5a062c107018903c6002869b0eae08dc100802d0462288c05183bb07ca0b440b740c5821204ec002863505921a6c3ab83bb0472005406280f30ab603c41198fdb02163f12084c635000a0424141805105921a6c3ab83bb0472005406280f30ab603c41198fe11f96042e12c89cc8213042c0028179021201420bcc60b000a144c0bc84eb037a3cb4192840717a20f747ee843f00e22c4c5cc4325800a144c48b8179837a0f84227860b1e5a3f7403883e882173fb4059800502130b241a882328167182c028407b86ca0142036c30b02b501467f7841b037a01b47f3807b1e5e01c4028841b21a207ac1978fd50c363fd40968ffa80a3106c7978eb3002201ec038806d1fce36e46da80210f4602cc3e18fd5079e0ffc01a88ed044e101c2ae855f11c601445418fab02f605e40858109075222747e481c1067e0cf41da406d805e3f54014807b02be0ca47fe832500da3f241958f2f1082106a195c011000a3acc11886b480db01b47978011000a3acc13780dc865301dc0388fc900da3cba192c15f1ffa106c16081c51f9101ee7ef807b0cde3f9a191c18501b90c6e18588a880f701ec4b08ffc80f70c6c7e4871b0d1601ec7ea431b800a0c6c797806f06423acc11890d10d6a15dc7ea432180de004401081c486371324228809303d60fdc0738274821f102c087415f800a057c00e831b04620374511832116be052c5a34321863608c435e431b82be00bc06343199f82008c753415f82be00bc38b813082bf02a418c815f0e2e3fd20afc0a902be0c660028319099206f4190860b13463cb40dd831a8643001439481bd0e2e0c647d58f2f00e20c6e00b82ba863318b47ee860b0e2e3f7a0f4c26503d20bf2183c3ff082a104c017802b079e08bc30e807d05b2058c3bd82a708fe04fa182c207041209f437242fd84ca0bf444987d10ad90bf614f889285f31e3c002423381e2116411942f78046007c7e742f586620cd410342f39ec603b47e5410195661b8c08042ef845e2acc38191e5043e137c10342ed8462377410380a3064e0a7473242eb84de1f344d842e59e0a128478940df81be248a0f4c34903d10b7e713818485bb1b2415e4185990e2d7c0c283ae85b31b9411582ee85a707ac01542d1875a0eaa071c2a901c50b26559822b040a082417886e485332acc14c82c88597133455986330c2e0ffc01a84a3082a2aac0b1847b08ae0b26153822b1a6a058209cc07702710b1607085768587009c3ff42b980e6340215bc1f5013d094603b80731fb503fe03b8250806700cc07f423991d20e64612420184720802159d0f10e9a43b211bc6350eae1af413f845d0cae08dc34b42b180ee20f2100c22b1a6a08020dec6bd04fe118c0de86308547269c75b428d8026005c74941cb83960a3475d4293847615340088f38851b004c47a41db83ee076c76041858bee0612145c4ad09290a26242804a850f113c00a83e11c8a03e2141c60b1fe10a0631b860884f73af413cc0111e6d09d617b83dc84e727c45b6426980de3dfa0edc1f7002e3a5a07ac1db01e9099e22f80f884c33bfc3058efa817b02f4811423b802e08ea12ec5cf1f31095e544858284a301bc7b24249845603e2123c01700223b1a0dfc1bf0a4509160098e988477004c74a422984b203e2100c161045644fa0ffd013002e3d620fec089038d07ee88f919f224907de00980111e75079e00980111e890776227834f17a20f848b3850a83b311c40c141d78e8a0e940d741cb8026004479a41c78c6e113c0cc41c58686070653588df170106fe2f385c510f5011611586330d32184c3bf813f0d0212e432780450d9906ee03a80711e59040612382048193032408041b78c761de4396822b0cad06b62818bb28347207489741a19e12182c782419b80ee01bc7b94193a22a182c886416b9f26004478c41698c163b9a0afc60b1fd9056630984570df5055e3408689097e125a0aac3bd1a1e128c0b141539eea182c7bc414f87de00cc30c83bd0902058a0a4d1090c1644420a2c9d91ff1050e4c790ea82773f9c3058fe28273158c4bf91471106050a09bd0c90c16431209ac60b1fa504c64c98fd2825f158c89640838a1246744318e27139e0bd441d8653010504a679680111d5d01fe008807e8203280c0808fc2824342ec30590be82271454573411180220b0a082c9f10e3103ce2338e7a81df00cc20240ed802206ea073c5f113d103962f3838081c700bc24940e18616276a067c15d0b99032e48a8004819301cc09740c780520b42060c08105f902fe17a835c81472314002409f84920012015c02b0009025607d836a811700a409040838aaa0cda03fc7b110da22144c0407d88be141c1f0406d8c7201b203dc4850595) (ReplayFast.packedGroup 6 0x4ec19d81510b1a03dc16b87d51179054603b8130827704dc28e84e10b622e1208ac7590ca609d2086c63523e6045408683dc822b022c0f291f30c6a0b2418284a90f9e0f048a0833123f6041c22c81150e7a1e2c2f389bb0d86032c20e411588b210fc08382c9011647cc31a830509521f3c4d281e50782450409a833b04b20cc48fd82c112c2156c0d485790f52069451a84950062086c08a80c50192034409d81458e46182c3b6413b8f72163407b81cb0aed04d631a813303ae194c575413384ea0f842cd8b4082630cec3a98259105d04be011807708da28da05dc45b0af602ea085ca89071501ee14781d8803306cc00c81aa80a31a440da401b80a2006c02b8045018a3f6403d823d021501ee097801b803601ea097c051000a015c1608fc080a3006c0288129800a00d430e83ff037a020c16484cd0a8210541db8ad502c64504087812783e211a2085c71b00ae049c0028fd11f8204a413f810a82531c6c09c80f9089e3f3a036c01b00a2011470580c480af0f8c093801b00a20114002806d0c3621246d180c500ae3f947f58fc51d5a3f8c7ed82510046102c2368b3307da10fc4289135068608a4121405780da006c028800505920c4430d88490166020c0de804507c6368c34c81270252002c11283a30e02143402b87e10672241c11d8fa28253049c00d8051000a01b4022861b109202cc0de81291b46003c00e81350e8e051202bc02300ae0c6409c8eaa825300140de806d0036014400283e30c36002434c8ab301060b2426683b70622061c112838302ee0e8c1ca89f10e02313c0d7406d800a0b0400281bd07c6049c0638005008a006c028812707c6031403681290c6e04bc0988083089e31e44a241318f6204c40e28fff011218a2098ca1f1f9504be02283e3018a3f947f58fc51fd20d0c46a412987c6020c09881290046015c18c81391d5904a60948feb1f8a076c0e24129825212ac50f917f1fee3ffc0978fca82532514156833880db00140de806b00d9049e00d8051000a00b411880dd16c61af416f401b800a1a9c00d83e30252049c016823103d6288c06e89550d7a218430d8b5f01460af417d813d0fee05fc50541278252057c3538045000a04cc132863905d61fe40934133932a04a4002815f037a182c7f98f2d06423f1a094c01b07c6011406281290266001209acf291d563f6c0888fc282671a9c0de83e3050e182c7f98eaf1fc63f7479682af0ac6008c2ac40b3837a01ac05941319e523aac7ed8a211fc104a6002801b07c61a9c02282311b3e0314143860b1fe63f8c7ee81391f8d049e13786390fdd006e00d8134821f077c0d7407d800a0f3c116822f07fe19f45e48413006a1874421822b0c0e18e415082ab08be233c56c401b821e01ac002807d008a1a9c14381bd0c160014868801a821f01f402280050d4e0a1c0de90d104a60324305801b8252006a03ec00500fa01ac09381bd0167094c064407d800a02cc03e90d10c1633b2059c00521a2182c75781bd02a101fe11786350dca08ac1fa407d805e182c31a8b1f1fe23f8c3d5916f225e0c2c35b8abe808b01fc0228131008a0014028861703d62654087804500a2182c011800501fa0114059807d0c2e07ac7f98fa700260a242cf80c9038a3f1a087c0450166001409d8051045e01f430b81eb05b606043058eaf1f4e004c3a981bd05120bf4064813280db17ec0644045800a04ec113807d00fe185c0f586330e3a011416d80c718ee05e40368eaf1f4e3fc40b78fe280db01b47f48eb5021e3eb2036c2351d5a01b47d24179818e3f447548fa11fae05be0b985170635011638e816f000a04ec113807d00fe02cc30b81eb01fa0114104859f04b205e40e181dd0376042a0eecfeb1e560c847e241c39d6e3ad4753918b1d1506ee0878f2102223e7a0bccfd31d5e3cb47f181111f8d01161178045041105be002813b045e0a9c1158209000a04ec15386e5053e01fc059861703d60b6c1788051037a0a24064816f0c163f4c0998eae82df182c094415180223cb2099c02314d6182c0998fc6816309cc22f80b10df6070c0d7413b82de001430b815102761af403e80b3040a09bc13b822b061e1c0c11183550012002c10383330b4202c634880b10df505be4a5800482a304ec00286bd00fa02cc30b8467040a0b246cf894b10c208ac8a0800900160bbc1aa86a50b4206cc2b98a6c8277001435e807d0c2e0edc153821f04420e741c9800900161682085cea91fb23c9c1908fc080fb00148f2807f016618cc30b84670106042404582a7021601f410883dd07be116427f83cd0a06115c3c187190df61a92045d1e504560b64102407d800a01fc30b81eb0166020c025807d08ce18cc1db876101161164718410b854e020c2338617040a087c18882c70d4a1944171408b854e014430b841d106e1a243bf86a50c163f4c0458ff08213001430b81eb0106012c23391e510c20b641538225058e0c441cf86930d4a04fc27f8837230901fe00282cb00a218cc8fd802f01661a94084860b00fd006e017801b1fc5042601780b31fd6001430b81eb1d5a00d40de81551e56117c19084891f8901fe2428fdd000a185c0f58eaf01663fcc0de8f2d037633b403f40f38d4a055422f80f904fa08ac187838315aa1dfc15383a68167057c07980b31fc503ce002861703d6))) (q (ReplayFast.packedGroup 6 0x6f424b91ed060a0b6c00c80910606014414280b901af0a3413d40b98582223c86a909f1ede432c77a8131003e034c4cc4091859a007c55f828d04f100660838001007e2adc16780d5037a18d44b08773092e47b418281b901660114275861708ce02e4181805105b607ac536801910c218ac11381af0ab602440ed8dc31289024601387b11332215c43688d10132024420590ea8033002400587510e760062028c63523da185c10f8689044a1b9439b805116d1035630b81eb006211e4154878f15b2118c4df80c481732adc3b982cf0c2e07ac0838635008a02cc0de849723da0c1416d802701320b5455f883303ee01b60508944807f0f8422f845907be000430b81eb00da08bc1168175007e1074085816309221ddc32687d8807f0004036822d045e05d430b81eb07c21164296876b044e119c08382c112c218d42f38bb300a201fc01f82a9018a2b6201fcbb307be101c1f0843f0a5a185c0f58107156e18d402280c9106e19fc09f864d054e1f64045855b012210a4436803f00b60b3201fc01f01da1ec400981f7128a00fc79b409181a202e203fc617036e1de43388ad880a3185c004800b006208340ab873500a101b61f084590a5a0f7c30b81eb08ce25845408861079e252c10286510012002c20e86ed0bce20dc04581e117aa1cdc2d0400180da03ec02b8961020e024434d860503d6035c1f181e500fe03541f083dd0002101c2a780d1083a089c2f48aa514dd03564b0810703ca024434d807f02a601b407d80570c0a07ac06b843f01aa03d4113820504b2104206ac1e5012218140f580fb022e01b402b8961020e1a6c06b807f02a6040c1f18499021a010c3b4814508ea23fa021c08b06a2010a03fc06d020e258407d82c103ca032402b80910d3618140f580d70b7201fc06a410d85ea475a06ac06d01f6015c04881070b7211bc432805b058207944b080c90d3618140f580d7004600040e980d5007a1ec203fc023087e149c03f40018002002c004806d07c6024430281eb0d3618d41ee854f083a0b3c261808b0caa0d4439881b480ff11bc01183e3197622542058515021a1e9a000c06d020e0b040f2896101f6032402b80910d3618140f580d700462184117822d02ea000421f87bb00fe0edc065811522820bec0d782090ab60964208815308de22544da851503ed04560488861045a00043dd807f045e05d4113806d020e03ec02b89610d3618140f580d703ca010c07ac3df00b6101c068404388b20f342bc810f0ef605343ec8653041100060488861044e01b408382c103ca258407d80c900ae1a6c30281eb01ae0f8c1f083dd0f1e13ac20382cf023e034408c886508de010c07680f500023e0a07dc06d07c6024430281eb0d3607940188479088a218407d83e1059e1e3a07dc0310f7626fc062807e81af07941608099003600c422280b913fa035c78581151e39035e0d080fb025a3c5a05cceff022a3be204cc09904c2017c0d0409981723c72036c06d012218140f5869b020e258406b81e50582026400d8031088a04540d040998342026408ac0b901f7182c28b830b14ee3b0a04cc11f013202e63058f128133009406180c90c1602e47878efb1dca3a643e9886910320a3c238809881af01b4048860503d61a6c0f281070582258478b8ef31e123a7478e8ee71dfe00d41ff83cf031e01bc20a8413045e08b403f810b023a05d41db80c501963acc0d7828f08e2450408f802501721f4c43488190133035c4cb8099096102e6185851701f501b6048860503d61a6c0f281070582258405c803507fe0f3c2038415082619f4113822f045a042c08e807f02ea0edc062806d0192007c06581af2282047c068811901da3e5c7c18f91022a3d8208cc0ed003e182c7af8f7f1f123e3408aca150a2e0c2c1478471007a035c3e980fba2de068a07ac01f05e63e4c1478471162d0346076815281970edc1ce8382818b020415280f48173024434d8961026e024434d81e5020e0b0404a80550172006c0188445131a031430590e516b640a2062d0dd16b6409205cc58d00f625da04ac0771bc9024604883b707720eec1a880950c3e032c05c82c103ca2584064863523f60314083823301a201540a480270b72017c0b587b081a302441db83b907760d4404a861f019602e416081e50c6a47ec062823301f6182c068909912ee01ec77740d180b6045406881a0822b016c068810da15604bc7bf40fb81220edc1dc83bb06a2025430f80cb017218d48fd80c504660794160810d01f63e0c0d0812f215d04364bb858d00f63bca065c635046607940838a2301960dd417d814702fe042c0eb40fb8c6a47ec04a861f018a09c405c40d188e2275205cc2c103ca258404a861f019218d48fd80c5020e02441a88233026e009c3b4847501723de487790f7220604644b28c790ab63bfc3a1865301b902e630590f921d60c2c3584095820e18d4048835104660eec1dc83b723e647ec0f282c112c2047c17d91410266288c104820703ae10fc22c89bf23ea0964107855b0af2067c24a80fb018a03440a280fb019210a4436809518b2015419c82c2812b03ec06481cb012a02e42c64091a3e618d48fd81e5020e0b044b082c901160c1416d84a90f9e0f041178327066226948a0813506760454086800b034e087439e82ab13c21e2c0488049080e) (q (ReplayFast.packedGroup 6 0xf7c25e841d021601442648047022200a428a8ae7162213ac1ef84bd0c3607e4407810701ca039c305825d1ef1042e25e841d00a213240fc8051099200ac048861b020e039409085630a390396422864901c9015e0288515099200ac048861b0016042c305810d1dce013c16481f9008621040e5884b1dc214cc02b410d80a213240fc80510216182c083810d021e173c78d874d1e3d043e77e874d1dfd043608380510216182c30d84c9005614541f1800b0cbe043477f8f031082013c16483430176199c02b410d80521094028410b80a2132401580910da600a4772810b1df6173c03b8f1513b2271a085c051099207e2073c0511f16047c6578f3c809301241ef403f87fe104c1e7822d045e014426480c1007e0144264868f01cd03d630580f481f708c45c240f586ca3c72079c00b10b902fe305836521c902f644f8ede80a3048c015800d04a602fc01580bd219e014466140bd817e00ac0799097017a4794030898c817b02fc01581f9008621040cd90d7068625fc5c28231017903ce01580f301ea04948f280610c1616ca030c061107d03d607a802b01f607ac511861b05b60144270903e81f700a401580fb02063cec0ed806f038a010c693410380560406021884081f7014401540f58056101c20583df0092014407a8ec08093288c0a5804881eb0f7c015800b001a218c3d08a23034103ce0158051202e182c04190ae8123186c005800d031a09946f98091040a08244d280f3076e0bc41b6824f04aa082c303892b06de0c5c22a40f384ca186c24d407f890a2cac03f40e7814a00aa05fc0bf018300ac005861d009e0ffc2098415019e133416582c902c607941db8ad52282043a032c3cf045e028c03240bf8056003405f80c104a642aa060c0bf0c3a151c0d0802b079e089c1ff840703f243ac03b8021198502fe30e854700560f3c11381a107fe101c30580bf215e07e48778077004216ca05fc3010055014600580bf03f2010c028861b03d6039c1048207045a02440608285044a0c4418240918c360242073c61b03d6010c00583e316e603bc0798225050a0304399825b0c0e0bc41398176818303d400980c12146039c420819a818303ec06088411eb903ee0148077038a0aec88940f580523c1c7868ef91dc60ba403b8855103503ce005861b01de0814116822705b607ac181830f05e21e340d040ef8406088c10b822080a307e4021802900a2288c06e805305b60964079851b09c20c6c04bc40702e20122028c3e30a5e02fc0fc804300160034077830300a20814103825905b60c9c0c48313102e0e7c04b80f3a23243c415890b0812f00a404b405186060f8c2978029024a08bc0b28313073e014404bc51b012e146c0b9815b149244243b2910e81df0f8c2978043024a03cc0b280ef00a30b0402840f387c614bc102820704b20b6c0c480ef223243c41588301216103be014830b0a3627fc0b980979e0e3c3404b8ef880a342c488690f100ee0142060c029214642b403882ba817f02fc06083030c2e002c14c822481cf3be46a690f2818302fc30b865f03d603040fc8cc91df2056c15940c1817e030430b81eb00162adc014812500ee039c420874d09e2076c43081c500a2056c78640e7a21e16fc78240c18c2e07ac0ea90ab1dc6056c3a690b0817f010c05f861703aa07ac4208029024a03040ed82e10c162afc13490aa817f02fc02183030c2e00a4092800b155607540f589530446089411782a706e6076c06082e114d602bc02b40c1a22e42bc78483211f0502fe1808043017e182c88b8343215d02fe88783432155014e006805305d9013e0f580bf10c6155c0274065879e019456a83470dc901962a583cf0182033c117861d03aa002c07785e501ce2d143558065035e073c8a040ef819e0f3c11783ff082610540b180e3035e03bc135826d228103be0068209049e050480f829b0201038e2ea85d10d55033e1ff8413082a2a2409340c1845e0994005800d053a03043728295018a09b40be40c184d6285a00cc3cf045e002c00c861b00160f3c2a0822f045a00fc266814f025100fe00583bd031e0ffc0838bc90182117c0a78163007e1e0403e40c187fe2f2408383e101f2392413e86070fe500fe0a7841900fa0c4437d40198c3a00fc00c80c508be092205dc3bb07720edc0059141018a0304256828b05fe047408782d1144502e6052800b08ce21841178617076e0a9c17d8225058e082434986510f1d0296005846710c208bc5558617005e0b2c07940938552254c30b81eb01c6210410c40858056024c04240a3814a09ac1d9409184d6126a042c00d08a22d2c3c780bb096e06543da407f801600340ae83ff019e11340f6848307c2066412f8607065a3372029c23100a500860108adb11c50146015822704623c2c00980210f461f0c471840708160ffc86a40458186031a021c09f007f00045a384f716fa15fc09187290d460d9401782c10c6a02a4083858503ca0f443ad837f03ae1d4c1a882770ca60c140b086e505560f7419380a3043a107400485e90ea1006612580ee8003041c0008ab708ce00fc00c803507fe0c1c1e7841509462aac63a822f021605d42d2807f0fb1006601f80010c2e07ac00c808b0a06010c376808507b9006601f84eb0002185c0f58107156e119c4b08635059e1dcc06a80450166) (ReplayFast.packedGroup 6 0x10c0234069846200b402b8a230952137c0a58cb100d23992023c08d056e021c0178047209e19bc84a80950b0a3f041b2909d017e404c0ff82e1111e427c350861b007607ac05e40bf856e00bc0438047209e19bc2c28fc1011a425404a84730e26479427f8605213e0f7c0f591d11dbe0c2400882db111d0156350861b0501011e02a8047013e0d9401781eb06420b3202ac02f00a9011e017804700ab437c017860b0189011e30d86170c0a00bc05f804706ca0152023c343008d02fe01790dd005e02fa023c0eb0eca14340238356818b0d9487340c18052146c18d40bb805e0d940b340b9875a07ba05ac411119203b2058c1db055a2512052c6cb0da2181407740a38672035c2ef8944810f021c0f9809e810f021c00740a18816008204dc46d136a22cc28680478ab6011a005c00b0231024e005861e8123002c4d74085801606fa03fc00b0bf901e60058a1a80cb002c482406380161eba030c00b23cd0176005858a80af002c51a405380164782028c00b04c5012600587be808f002c274400f8016003a01fcab7046500f63be815880730ee406540338022034a00cc3150e2100363db800b823e0144264802b001600e430e805700322b641db88eb07260e7406781af228206f400580390c3a015c00c8ad9076e23ac1c9839d019e06bc8a081cd001a092c0194019807a00e41ff841300a21324015861d01e6434404981e50ed6006201ec051099200ac1808039007a1b5400080a4807b0144264802b007200f430e80f3045e04a408f82fa807b0144264802b00721874079820b050a434401f800b04120964023825b0dca0a94153818f01fa006c01283ff0252078c05984070092090440a881b231e1eb401e860b1d3a047c123403d8092009402884c9005600e430e80f3044e00fc06880ed007a065c305877080930144264802b007218740798227007e012407682b480930144264802b007243440b4803e808f0144264802b04fa082201fc039008e014c868803f00923bec0318f128093012401f8053008e00e403090f90236017489283211f19018601f805300721874079822700a213241ff80c1080e018c87b80611995018e01c861d00fd0126024803f0072187402390b900fe429201fc053008e003401f805704a642e2030c051002605cc47187e5049900fe029803921a2011c030803f1e25018603b803900a618740798227008e015c1ff811f080e0084823405780a600fc01c40498602014a023c051099200ac01c90d1008e01240218f148093011c02480431ad5012601c861d01e6089c18580510a2e112420383fe808f0144264802b00a20c2c28b803921a201243f680eb142220ac91a8047090a3bec08f8dab2061012601c90d100a20c2c28b804900ae12141808ccd1dca110485a40578072429408f806480930144185851711ee33bc43e9235008e07546668dab1dc9011e18580510a2e359c6d58f0e807300e402884c900160034023802b0086437c02b90dd0a2e0c2c02490db1566018484c818d0146436467790c480c3011c01c8051099200ac02b90dd0086437c28b811f204a038409c80eb07e2431486c80791fa5015e01c80470086437c02884c90056186c04881eb21323bbc09c8321218a02147b440498072011c0288517061629dc6ec4047808600e40248051099200ac02b860b21ce2acc030902d008e002c0fc830103ca0b2485080ff01762d6c77b82310645015e024804700720144264804321c643a4015861b012207ac8508ef703f207948668f7100f63f64305884b0592439a024c051099200ac023803903f20c040f28049212a3d941a180ff06422e141188eea80930144264802b0092079418081f90e3600e409c858d0592020c05d81ff11c2006a024c30100a213240fc8039218e04e484d40478c1a014c02b83030092011a02bc05300a2132430b80f30016089415386e5045e254c31984f1060a08ac5b482f10c560de41bb80430d4a195c34986710161014e02884c90055012602884c90c2e002c079822f00922adc0fc884100c20a641648225076e032c1cf8393228204fc0d785c704ad012602884c90c2e13c402480430d49012602884c90c2e03cc11381eb00721a3c08f81f9009202e418282db0f1a3bdc09c8eea80931a3c01c80510992002c0fc8049205a04e4810404783aa185c01c800b209e18cc6fb804712f90126084884b0115011e01c80f3045e014426481f9212a018402188452026210484f809516b500e6028851500521324005802b008e07ac511823101ba014c30186050c2e186c74082db15ce015c16b833b0092101c64c855b05aa0c0c10e80390136018c17a813d1851026e05a80e9054a194c22f8743078e1e142ec4039857e002c1d082ab00724522024c0510992012401540578bb60142023c051099200ac0fa851500520f8c02b852f15ce039418580a1084e2dec3fa82d502da0b6c1ac831d0412081c329822f22ca039c04d80c50a3e0b9c02386111071031635986af1a21026e01480510a2a2b9c264802b01ca0c2c21382d505b6082404d830503f2002c16280c50165039e028853f0a8632d2023c60b063a0c2c0288515008e056c0bd8b1109a60b9c2c3867481cb00a40288515101e1324015830103f2015c49789c3023e251202bc0510a2a00a41f18ae700ae011c58884d309d6)))) (q (q (ReplayFast.packedGroup 6 0xb3c17c40418032000401591e500820b6c1038a230422003c0258019001a000402082db0056082412c8303040e0844007806b11ba0d0c040801b003200ac1048069040e08440078259044e288c0448043013217ac05a805f1f35020600c802b00d2081c108800f003200ac1048259040e089c51191e50096006c0448043013202d47c34069803200ac188808a8083003400c830300560b544158831226e220c00d80732366022c188903d010201a445680c100820682040c019032501fe00c807b810600aa03ccefb00423c52038cb6b0019018e006807323662c02027c95505f6288a023c047001900ce00689870c01008606d800d810e003200fc08d0439003600c800d00423b8c15b90530066007c0008035001e020c035807f202d007e00c800d056e414c080801f015e024c7e2401f8032003401982b720a6020c08080211dc607dc00f8085216100ce00c800d01ed007e00c800d056e414c30d80211dc61a6408082810592020c7ae90a30622212c0fb80711f8a007c03380d90001008600c800d056e414c0f5861b2162152c0348000801b003404980210002027c027803300f2143c7e190152152009c289806280f300cc04f80210002186c0328101039615dc03587c9019101d68b289f115661c42031c10101661e547ad4059804e006a027c04f0066027c01080010036009c03a80d9011e017c08081cb03d60cbc30d80f12181013e20f8033013e0084000860b0036407408080b3004e16e43258f608067008404f8083006600040808a0300861d1c09040338042000428e801b089e009c089402180320084015402587fe104c0f6861d089623aa010c021006a003c040801a804300d41ff90d1079e101c11380330202003c035802503961ec4442886d009e00840768f3480a70f3c117822d006a187456a80b90c560e42027c00f00d60144770898100863ba201cc0350c3a038c01c81e0806700d41e7822707fe101c868861d009e00cc0768168806718740298035009e0ad2006c2b720aa024c7e380330002187401a83ff079e00340078407044e01ac01080ed2032014c7af403381263f1c012851515ce10fc44a844f214900362a38ee4800300640158019020200047b381fd1eca02540218058800300340008032801b02540fe810101fe00cc0168231065e288c0f580dd01f6180c12c827706862c9402190e3001a006c62c843f07c2062c32a403380c6004404a81fd020203fc03c80330086024c86682f7038901e600c809503fa040407f80430126435c00d8343003e0702019c063002202540fe810101fe04e4019843f07c213ac02180f90126096400d80b500f6007c11390e303822664103861706761084077800900f100ce0318043012a00440fe810101fe024c00d80a9003e1ffc0e0886d067608fc019842880c7006404a81fd1dd63bb409c80628153025409c84111fb1029e64380a701b9025608080190152021c0fe9095212e025404181ff01263f0402190a10ac6238446d909b0e9a427a054c0870b19000600c808701524254015802d001e01ac07d83430002433200ac44f002a0b741f040a981be143a03fc01900fe00aa04bc22b0d3e099a03fc3cf07fe089c2038020800b0a9c00240678362089c475828503062f94076406580320b4a031c0190056000477b405982723dc202ac3ff082606b40b183cd039201fa029c065079e0ffc0c881ad00c200d48f281eb009603bc02986ff00fd014e0a680ad07c1012e10480ab00a500164a980050c2e1b945a78160808f033403384ba800f0a3c003403b85120a1a00cc09f02020062017c02f048a3cf2017c01700223b0a00cc09f003200bc30d81eb06ca00ec0238e9d0e26091a023c019013e00bc30d86a10c1207ac01d836510e6005c02c854c8077011c00c802f06ca01548cf800300520044009803b1f223d0429e8f788077011c0148019000600bc8cf80550022004c3058f891eea14f479e402f808e027c00c800300761c74197802f0a360c2c031809707be13fc3c4402f8032011c04f803b065e02a4319871d005e13244a2804b05c6116406a801b017a004407a82e4817b17cc7bd403b808e0064014803b0a3601a4031809700062f441ee83df087e13fc19c8b3504763ce204bc30b008e146c00c8029080e22b4270836510a60b6c3f8874f02da1b740b8812b0d5e3d0427f830880c7011c034830b0a360064014801700220d9404b8407115a214c2a684ff00c5025e0088017008e01a41b283df09fe24fc1234069813e288c16d80c1012e138201dc047013e0064014803b002201a400189451e3214f40e88f008077000c04f8f9300d2251429e81d11ef50066023809f03ea00a405e8365003202fc351862d0152021401d40bf817a0064023809f15f607d405f865f010a0d9404f80870ad625fc895860b03f502fe1b28019008e027c01481f5050e02143e280d90137024c00d408580521e8c89b8afb1182146c185848d115a1b7456786250a8a1abc18f8611119500ee3e2809b0c290066023809f06ca00a4350861b1902467c042803b09f213dc0b1845901f20f7413e8277080e0c3c8f780190df902f6043806b001e00c433780c881770dec4994047808e02ec05e406986ca08c401681eb10c2186c2398069007502f6017836512ed02ee08080ba811b0a5c1528160808f) (q (ReplayFast.packedGroup 5 0x2e30b861b1e31002600c90eb205e028477c4007803201ec002c00d003200ec0158093000a152c02b81eb005a08c406e800100d6185c00d821d04b20a14023824106fa0522002c019012600ac0028101003613ec0038001008600e402980bb2281001e0068073004e001c28780d90032050a003c09d0019001600c802b23ca04140058035000200240e3801d01160edc049801b020200ec02180070c2e119c00286330d4a1dfc01e813f02ae0a42003c00d0032001a005c00d003200ac049801b02020144021800b000201140848007804200943b48055000e14547b94025801a006403980d91052016c008897f09d63e544668f86804300640d0851500aa2b9c21f8894801700640068043005601448f2810501160edc049801b020200ec0d888eb07fe009411382a7080e0084026800b034204e418587c480170034043801907fe101c015808b007623ac15381b1044e024c00d80730202019c068813900163e0a02ac00d0ed21ef42f54025803200ac868803b004a162402a401f803200ac1188955003d00ee049803a807f44d42588338807700fc02c803f00360c0c02e83b7062200860218129001a00640158039079e089c1ff840721a200ec35291b700a64504026819d051e05240108768809b021c00c812500c201ac01a85eb00d203b4005804c80d300640d089f500f1017600c802b007e00d41e7822f06260b24083809702aa01f2029c019005601840298089035e095c2e285c70d55016601a80908083006401580dd046200b40208184807f00fc027c0190205010600c802b00ae00b411880a6807f0064020807f00560004181803f040e0b6c16a882b106244dc441903d003200ac1028ab30036013c0ed802d0309013e33b800c809700640068fe30572442201fc019009600ac11680b90462010403f8001009e00fc006801900560f742038211001e01ac118822700b2071402e8f871fd603b4786405d87c213ac62b404f80320f8427583dd080e32d40ed404b803200ac108800f00d608b405c8213041608c4020807f1566000421f804b0412096405b8653007e006c115844f0ca2009c1ce8311058e06bc03a855b014a13ac02780a303b5013e00c800d0f6201c44cc886d229a3f6c14790ec809700640158211001e01ac1168231008201fc000830305b60bc418780c705aa2afc419806d03b5010600c8001060600ac020805d05b60c9c17d804f1296084c108800f00960b54035801b106246cc4148101089e0a4a02ec019008200ac1038209144607bc109804b016e01a41ef84bd083a17bc2f3805c80d3006405b87730b460176552801900860172025c01907c2) (ReplayFast.packedGroup 4 0x30c020800d0032026c013801300de000c00b8617009e0964003801100163c1c19c8a1e80270064001804f00560014559803b002600540498e8a802b00b400f801a80270064027802b002e186c001861704b2001c06180111d363e047c9802d046225545118b5f00be00547bb401180320034013802b057212c425d8815101219a4310802f005a08c4023400381260064006801100de00ac0118003038a096400b8013143e006c006802300de1ec442b84ab22fe186c30b82b908222344894843f1a1a43fa009c00d0032000c12c8023002201bc3d88857095645fc01581c5002e185c025896508ca006c15c88d12226329c8764011801a006412c80230006005c30b804f00223e0415c8020802300340018023002e186c30b804f04b2024c00d80730572287c7c940038032008c01b80170c36185c0278259000e000c0ed801100260ce44a28033055a3c840248f38802f00ec00e895300360034002801d156a001c032804f04b201cc01286bb0aee44d4121834303ce3a8400b8eca804b00640068073000e00a4032804f04b200ec0ed80630ffe0a1442b886d044a087c4688227077e002200ec01d013500860498f2a803b003400c8007005201940278259018601cc287801d03b6144406c90ec803b0034039804f04b2001c35d803f0aed))) (q (ReplayFast.packedGroup 3 0x824178801301660072008c019001600ac01d800301ba0824002861b0d3200440bb80f913e21b1c22c91848013003400c819b001100762bb8017847600bc75f8a331e71005600c800b0056000c06e80c7000e000400a80b10671005600c800d001600ac00180dd018e001c0008205044e1e8c51887c308da0abc2378eb10f363ea2009c031011a0892008c019001600ac0018205000a082417886e5007603743ba87010df223ec4f886c72309002e00c80050056000c10482f1156600ec475808d0251000e00c8003000200ec475802b00160014559827d0119002e001800102520012001c019000e00ac0028ab30136) (q (ReplayFast.packedGroup 2 0x1c03b80090026006c00a805b0d82119a004c019001a001c03b80110056040430b80930029001e00c802b0202002c0008007000603740028205045a089c10480090052145400e86170fae0854364800f07be01ac20380171015007600c800b000200ec003802b000603741028227000a2acc08080090a2a) (ReplayFast.packedGroup 0 0x1fd001a0064015800500160004001820905e200ec55981010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41460 : (runProg 6 (evenMask 217) (s41460,get4 s41460 0) p41460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h25 h50 h66 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u25 (R u11 (R u1 Z420 1) 11) 25)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7203,(R u1 Z3 1)⟩,⟨(R Z904 u17 17),Z4997,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1814 u97 97),Z5581,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2487 112),Z6390,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z3703,Z7551,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u118 Z1141 118),Z5105,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2010,Z5716,Z2010,Z2010⟩,⟨Z2835,Z6704,Z2835,Z2835⟩⟩,⟨⟨Z353,Z4745,Z7814,Z353⟩,⟨Z1359,Z5309,Z1359,Z1359⟩,⟨(R u98 Z2176 98),Z5849,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3051,Z6861,Z3051,Z3051⟩⟩,⟨⟨(R Z612 u75 75),Z4922,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1572,Z5415,Z1572,Z1572⟩,⟨(R u77 Z2341 77),(R Z6078 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3256,Z7018,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3530,Z7257,(R u11 (R u1 Z90 1) 11)⟩,⟨(R u83 (R Z985 u81 81) 83),Z5017,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R u50 Z2640 50),Z6482,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z269,Z3764,Z7659,Z269⟩,⟨Z1188,Z5181,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z5747,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),Z6730,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4798,(R Z7840 u116 116),(R u65 Z441 65)⟩,⟨(R u32 Z1430 32),Z5342,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨Z3115,Z6884,Z3115,Z3115⟩⟩,⟨⟨(R u77 Z658 77),Z4938,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1606 96),Z5472,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z6134,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,Z7044,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z156,Z3614,Z7277,Z156⟩,⟨(R (R Z1065 u17 17) u53 53),Z5041,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1946 u34 34),Z5652,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2724 113),Z6596,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3856,Z7687,(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z5213,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z5781,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,Z6757,Z2982,Z2982⟩⟩,⟨⟨Z491,Z4867,Z491,Z491⟩,⟨Z1481,Z5366,Z1481,Z1481⟩,⟨(R u48 Z2259 48),Z5964,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,Z6914,Z3155,Z3155⟩⟩,⟨⟨(R Z695 u13 13),Z4957,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1648 96),Z5516,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6166,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,Z7109,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z187,Z3660,Z7532,Z187⟩,⟨Z1116,Z5061,Z1116,Z1116⟩,⟨(R u98 Z1968 98),Z5693,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2795,Z6640,Z2795,Z2795⟩⟩,⟨⟨Z332,Z3876,Z7791,Z332⟩,⟨(R u25 Z1317 25),Z5254,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R Z2130 u97 97),Z5826,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3026,Z6821,Z3026,Z3026⟩⟩,⟨⟨(R u11 Z529 11),Z4905,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u32 Z1530 32),Z5390,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2307,Z6026,Z2307,Z2307⟩,⟨Z3207,Z6979,Z3207,Z3207⟩⟩,⟨⟨(R Z775 u75 75),Z4976,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5561,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2465 48),Z6224,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3399,Z7150,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7209 u116 116),(R u65 Z24 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5002,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1824,Z5586,Z1824,Z1824⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6398,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3710,Z7561,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1152,Z5128,Z1152,Z1152⟩,⟨Z2017,Z5728,Z2017,Z2017⟩,⟨Z2839,Z6712,Z2839,Z2839⟩⟩,⟨⟨Z365,Z4751,(R Z7819 u116 116),Z365⟩,⟨(R u25 (R u11 Z1372 11) 25),Z5319,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨(R u98 Z2182 98),Z5855,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3075,Z6866,Z3075,Z3075⟩⟩,⟨⟨Z617,Z4926,Z617,Z617⟩,⟨(R u32 Z1578 32),Z5432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6090,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,(R Z7023 u116 116),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3553,Z7262,(R u11 (R u1 Z103 1) 11)⟩,⟨Z1005,Z5021,Z1005,Z1005⟩,⟨(R (R Z1896 u33 33) u53 53),Z5631,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 Z2644 50),Z6492,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z277,Z3823,Z7665,Z277⟩,⟨(R u83 Z1193 83),Z5192,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2041 48),Z5751,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u50 Z2957 50),Z6739,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z472,Z4811,Z7851,Z472⟩,⟨(R u96 Z1444 96),Z5347,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z5872,Z2236,Z2236⟩,⟨(R (R Z3130 u53 53) u57 57),Z6893,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z664 77),Z4942,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1627 32),Z5488,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),Z6142,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,Z7049,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3618,(R Z7282 u116 116),Z161⟩,⟨Z1071,Z5046,Z1071,Z1071⟩,⟨(R u118 Z1953 118),Z5666,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2768 118),Z6604,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z308,Z3861,Z7773,Z308⟩,⟨(R u96 Z1241 96),Z5229,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨Z2991,Z6762,Z2991,Z2991⟩⟩,⟨⟨Z498,Z4877,Z498,Z498⟩,⟨Z1501,Z5370,Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z5996,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3164,Z6950,Z3164,Z3164⟩⟩,⟨⟨(R u77 Z704 77),Z4962,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1652 96),Z5526,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6186,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,Z7115,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3666,Z7537,(R Z191 u66 66)⟩,⟨(R u118 Z1125 118),Z5068,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1981,Z5697,Z1981,Z1981⟩,⟨(R (R Z2810 u51 51) u53 53),Z6648,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z3880,Z7796,Z336⟩,⟨Z1347,Z5262,Z1347,Z1347⟩,⟨(R Z2135 u97 97),Z5831,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3031,Z6828,Z3031,Z3031⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z4909,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u32 Z1534 32),Z5396,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,Z6034,Z2326,Z2326⟩,⟨Z3233,(R Z7003 u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4981,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5565,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6232,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3418,Z7156,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3495,Z7214,(R u1 Z36 1)⟩,⟨(R u83 Z970 83),Z5009,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R Z1844 u34 34),Z5597,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u54 54),Z6462,(R (R u50 (R Z2548 u34 34) 50) u54 54),(R (R u50 (R Z2548 u34 34) 50) u54 54)⟩⟩,⟨⟨Z258,Z3741,Z7565,Z258⟩,⟨(R Z1173 u19 19),Z5154,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2021,Z5733,Z2021,Z2021⟩,⟨(R Z2866 u54 54),Z6719,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z379,Z4767,Z7827,Z379⟩,⟨(R u83 Z1404 83),Z5332,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u11 Z2202 11),Z5860,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R Z3099 u116 116),(R Z6871 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 Z648 77),Z4930,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1582 32),Z5441,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6098,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7031,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3560,(R Z7266 u116 116),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1018 83),Z5030,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1906,Z5637,Z1906,Z1906⟩,⟨Z2648,Z6576,Z2648,Z2648⟩⟩,⟨⟨Z287,Z3828,Z7671,Z287⟩,⟨(R u32 Z1210 32),Z5196,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5767,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,Z6744,Z2962,Z2962⟩⟩,⟨⟨Z478,Z4820,Z478,Z478⟩,⟨(R u96 Z1451 96),Z5356,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),Z5919,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3137,Z6899,Z3137,Z3137⟩⟩,⟨⟨(R u77 Z668 77),Z4946,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1634 32),Z5497,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2401,Z6154,Z2401,Z2401⟩,⟨Z3327,Z7086,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z165,Z3645,Z7504,Z165⟩,⟨(R Z1090 u81 81),Z5050,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1957 98),Z5670,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 Z2776 118),Z6616,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z320,Z3868,Z7778,Z320⟩,⟨(R u96 Z1247 96),Z5235,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5801,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z6798,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),Z4892,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u77 Z1508 77),Z5374,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2280 112),Z6004,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,Z6955,Z3181,Z3181⟩⟩,⟨⟨Z723,Z4967,Z723,Z723⟩,⟨(R u96 Z1656 96),Z5541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6202,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,Z7138,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3672,Z7542,(R u1 Z201 1)⟩,⟨(R u118 Z1130 118),Z5074,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1993,Z5706,Z1993,Z1993⟩,⟨Z2822,(R Z6660 u116 116),Z2822,Z2822⟩⟩,⟨⟨Z344,Z4733,Z7801,Z344⟩,⟨Z1351,Z5286,Z1351,Z1351⟩,⟨(R Z2158 u34 34),Z5836,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3041,Z6852,Z3041,Z3041⟩⟩,⟨⟨Z565,Z4913,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5404,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,Z6048,Z2332,Z2332⟩,⟨Z3248,Z7008,Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4988,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5571,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6367,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,(R Z7161 u116 116),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3522,(R Z7232 u116 116),(R u1 Z41 1)⟩,⟨(R u83 Z980 83),Z5013,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u98 Z1857 98),Z5611,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2615 113),(R Z6470 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,Z3760,(R Z7654 u116 116),Z263⟩,⟨(R u83 Z1181 83),Z5171,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2026,Z5741,Z2026,Z2026⟩,⟨(R u113 Z2921 113),(R Z6725 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,Z4775,Z7832,Z403⟩,⟨(R u32 Z1419 32),Z5337,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u11 Z2208 11),Z5864,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨(R Z3104 u116 116),Z6879,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 Z653 77),Z4934,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1602 96),Z5466,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6114,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7035,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z147,Z3568,Z7271,Z147⟩,⟨Z1029,Z5035,Z1029,Z1029⟩,⟨(R Z1920 u97 97),Z5645,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6588,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z294 u66 66),Z3832,(R Z7676 u116 116),(R Z294 u66 66)⟩,⟨(R u32 Z1218 32),Z5201,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z5777,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2973,Z6750,Z2973,Z2973⟩⟩,⟨⟨(R Z483 u9 9),Z4841,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1458 96),Z5360,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z5956,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z6909,Z3147,Z3147⟩⟩,⟨⟨Z690,Z4950,Z690,Z690⟩,⟨(R u96 Z1644 96),Z5507,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6159,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z176,Z3653,Z7509,Z176⟩,⟨Z1095,Z5057,Z1095,Z1095⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5684,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6624,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z326,Z3872,(R Z7783 u116 116),Z326⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5247,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2115,Z5817,Z2115,Z2115⟩,⟨Z3009,Z6803,Z3009,Z3009⟩⟩,⟨⟨(R u11 Z518 11),Z4900,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1520 32),Z5379,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6018,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3192 118),Z6973,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z748 u13 13),Z4971,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5547,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2453,(R Z6212 u116 116),Z2453,Z2453⟩,⟨Z3393,Z7144,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3684,(R Z7546 u116 116),(R u65 Z221 65)⟩,⟨(R u118 Z1137 118),Z5092,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2004,Z5712,Z2004,Z2004⟩,⟨Z2831,(R Z6672 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z349,Z4739,(R Z7806 u116 116),Z349⟩,⟨(R Z1355 u89 89),Z5299,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2167 98),Z5841,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3047,Z6856,Z3047,Z3047⟩⟩,⟨⟨(R u11 Z573 11),Z4917,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u96 Z1558 96),Z5410,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u77 Z2337 77),Z6068,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3252,Z7013,Z3252,Z3252⟩⟩,⟨⟨(R u50 Z898 50),Z4993,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z6376,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,Z7169,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z7206,(R u1 Z4 1)⟩,⟨Z920,Z4999,Z920,Z920⟩,⟨(R Z1815 u97 97),Z5583,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,(R Z7553 u116 116),(R u65 Z232 65)⟩,⟨Z1142,Z5106,Z1142,Z1142⟩,⟨Z2014,Z5724,Z2014,Z2014⟩,⟨Z2836,Z6706,Z2836,Z2836⟩⟩,⟨⟨Z354,Z4746,Z7815,Z354⟩,⟨Z1360,Z5311,Z1360,Z1360⟩,⟨(R u98 Z2177 98),Z5851,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3054,Z6862,Z3054,Z3054⟩⟩,⟨⟨(R Z613 u75 75),Z4923,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1575 32),Z5416,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,(R Z6080 u116 116),Z2342,Z2342⟩,⟨Z3257,Z7019,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,Z7258,(R u1 Z92 1)⟩,⟨(R u83 (R Z986 u81 81) 83),Z5018,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5626,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2641 50),Z6484,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z270,Z3780,Z7660,Z270⟩,⟨Z1190,Z5182,Z1190,Z1190⟩,⟨(R u48 Z2035 48),Z5748,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),Z6731,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4799,(R Z7841 u116 116),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1431 32),Z5344,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z5869,Z2227,Z2227⟩,⟨Z3121,Z6887,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z659 77),Z4939,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1607 96),Z5473,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6136,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z158,Z3615,(R Z7279 u116 116),Z158⟩,⟨(R (R Z1067 u17 17) u53 53),Z5042,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1948 u54 54),Z5657,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2725 113),Z6598,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3858,Z7769,Z300⟩,⟨(R u96 Z1235 96),Z5214,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z5782,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z6758 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z492,Z4868,Z492,Z492⟩,⟨(R u25 Z1484 25),Z5367,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u48 Z2260 48),Z5982,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,Z6915,Z3156,Z3156⟩⟩,⟨⟨Z697,Z4958,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5518,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6168,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,Z7110,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3661,(R Z7533 u116 116),(R Z188 u66 66)⟩,⟨(R Z1121 u54 54),Z5064,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5694,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2796,Z6642,Z2796,Z2796⟩⟩,⟨⟨Z333,Z3877,Z7793,Z333⟩,⟨Z1325,Z5255,Z1325,Z1325⟩,⟨(R Z2131 u97 97),Z5827,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3028,Z6822,Z3028,Z3028⟩⟩,⟨⟨(R u11 Z530 11),Z4906,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1531 32),Z5391,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z6028,Z2312,Z2312⟩,⟨Z3211,Z6980,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4977,Z777,Z777⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨(R u48 Z2471 48),Z6226,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3412,(R Z7152 u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7211,(R u65 Z25 65)⟩,⟨(R u83 Z967 83),Z5004,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1828,Z5588,Z1828,Z1828⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6400,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,Z7562,(R u65 Z239 65)⟩,⟨Z1162,Z5132,Z1162,Z1162⟩,⟨Z2018,Z5730,Z2018,Z2018⟩,⟨Z2840,Z6713,Z2840,Z2840⟩⟩,⟨⟨Z366,Z4754,(R Z7820 u116 116),Z366⟩,⟨(R u25 (R u11 Z1376 11) 25),Z5327,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨Z2185,Z5856,Z2185,Z2185⟩,⟨Z3077,Z6867,Z3077,Z3077⟩⟩,⟨⟨(R u77 Z645 77),Z4927,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1579 32),Z5436,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6092,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,(R Z7024 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,Z7263,(R u65 Z115 65)⟩,⟨(R Z1010 u19 19),Z5023,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5632,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2645,Z6570,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3824,(R Z7667 u116 116),Z281⟩,⟨Z1198,Z5193,Z1198,Z1198⟩,⟨(R u48 Z2044 48),Z5760,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z6740,Z2958,Z2958⟩⟩,⟨⟨Z473,Z4812,Z7852,Z473⟩,⟨(R u96 Z1445 96),Z5349,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),Z5875,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6894,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z665 77),Z4943,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1630 32),Z5489,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2389 112),Z6144,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3323,Z7050,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z162,Z3619,Z7289,Z162⟩,⟨Z1077,Z5047,Z1077,Z1077⟩,⟨Z1954,Z5667,Z1954,Z1954⟩,⟨(R u118 Z2770 118),(R Z6606 u116 116),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z309,Z3862,Z7774,Z309⟩,⟨(R u96 Z1242 96),Z5231,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z5787,Z2084,Z2084⟩,⟨(R Z2993 u114 114),Z6763,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z501,Z4882,Z501,Z501⟩,⟨(R u77 Z1502 77),Z5371,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2274 112),Z5998,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3165,Z6951,Z3165,Z3165⟩⟩,⟨⟨(R u77 Z705 77),Z4964,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1653 96),Z5529,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6188,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,Z7116,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3668,Z7538,Z194⟩,⟨Z1126,Z5069,Z1126,Z1126⟩,⟨Z1988,Z5700,Z1988,Z1988⟩,⟨(R (R Z2813 u51 51) u53 53),Z6650,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z341,Z3881,(R Z7797 u116 116),Z341⟩,⟨Z1348,Z5269,Z1348,Z1348⟩,⟨Z2136,Z5832,Z2136,Z2136⟩,⟨Z3032,Z6848,Z3032,Z3032⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z4910,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u32 Z1535 32),Z5397,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2328 77),Z6035,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3234,Z7005,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4983,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1787 u33 33),Z5566,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2475 112),Z6356,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3422,Z7157,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3512,Z7229,(R u1 Z37 1)⟩,⟨(R u83 Z971 83),Z5010,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u98 Z1845 98),Z5602,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2612 113),Z6464,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z260,Z3756,Z7566,Z260⟩,⟨(R u83 Z1175 83),Z5156,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z2022,Z5736,Z2022,Z2022⟩,⟨(R u118 Z2869 118),Z6722,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z380,Z4769,Z7829,Z380⟩,⟨(R (R Z1409 u75 75) u89 89),Z5334,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2203,Z5861,Z2203,Z2203⟩,⟨(R Z3100 u116 116),(R Z6872 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u77 Z650 77),Z4931,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1599 96),Z5453,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6100,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7032,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,Z7268,(R u65 Z127 65)⟩,⟨(R u83 Z1021 83),Z5031,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1911,Z5638,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6578 u116 116),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z288,Z3829,Z7672,Z288⟩,⟨(R u32 Z1212 32),Z5197,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z5768,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2964 50),Z6745,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z479,Z4822,Z479,Z479⟩,⟨(R u96 Z1452 96),Z5357,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),(R Z5930 u116 116),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3138,Z6903,Z3138,Z3138⟩⟩,⟨⟨(R u77 Z669 77),Z4947,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1636 32),Z5498,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6156,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z172,Z3647,Z7505,Z172⟩,⟨(R Z1091 u81 81),Z5053,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u118 Z1958 118),Z5671,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2780 118),Z6618,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z321,Z3869,Z7779,Z321⟩,⟨(R u25 Z1255 25),Z5239,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5813,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z6799,Z2999,Z2999⟩⟩,⟨⟨(R Z509 u66 66),Z4895,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u77 Z1512 77),Z5375,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2281 112),(R Z6006 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),Z6956,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z724,Z4968,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5543,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6204,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3386,(R Z7139 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3675,Z7543,(R u1 Z206 1)⟩,⟨(R u118 Z1131 118),Z5078,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1994,Z5707,Z1994,Z1994⟩,⟨Z2823,(R Z6664 u116 116),Z2823,Z2823⟩⟩,⟨⟨Z346,Z4734,Z7802,Z346⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2159,Z5837,Z2159,Z2159⟩,⟨Z3042,Z6853,Z3042,Z3042⟩⟩,⟨⟨(R u11 Z567 11),Z4914,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1549 96),Z5405,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2334 77),Z6054,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3249,Z7009,Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4989,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R u112 Z2479 112),Z6368,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,(R Z7162 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3524,Z7234,(R u1 Z43 1)⟩,⟨(R u83 Z981 83),Z5014,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R u98 Z1859 98),Z5612,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6472 u116 116),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z265,Z3761,Z7656,Z265⟩,⟨(R u83 Z1185 83),Z5172,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2027,Z5742,Z2027,Z2027⟩,⟨(R u113 Z2924 113),Z6727,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z404,Z4776,(R Z7837 u116 116),Z404⟩,⟨(R u32 Z1420 32),Z5338,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u11 Z2209 11),Z5865,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3105,Z6880,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z654 77),Z4935,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1603 96),Z5467,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6116,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7036,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3569,(R Z7272 u116 116),Z152⟩,⟨(R Z1041 u116 116),Z5036,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1922 u97 97),Z5646,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2718 113),Z6590,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3852,(R Z7677 u116 116),(R Z295 u66 66)⟩,⟨(R u32 Z1219 32),Z5202,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z5778,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2975,Z6752,Z2975,Z2975⟩⟩,⟨⟨(R Z484 u9 9),Z4843,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1466,Z5362,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z5958,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,Z6910,Z3150,Z3150⟩⟩,⟨⟨(R Z692 u13 13),Z4951,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1645 96),Z5508,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6160,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z177,Z3654,Z7510,Z177⟩,⟨Z1098,Z5058,Z1098,Z1098⟩,⟨(R u98 Z1963 98),Z5686,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6628,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z329,Z3873,(R Z7784 u116 116),Z329⟩,⟨Z1307,Z5250,Z1307,Z1307⟩,⟨Z2116,Z5823,Z2116,Z2116⟩,⟨Z3018,Z6804,Z3018,Z3018⟩⟩,⟨⟨(R u11 Z519 11),Z4902,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1521 32),Z5380,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z6020,Z2295,Z2295⟩,⟨(R u118 Z3193 118),Z6974,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u77 Z764 77),Z4972,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5548,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2457 48),Z6218,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,Z7145,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3697,Z7548,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1138,Z5094,Z1138,Z1138⟩,⟨Z2006,Z5713,Z2006,Z2006⟩,⟨Z2832,Z6692,Z2832,Z2832⟩⟩,⟨⟨Z350,Z4740,(R Z7807 u116 116),Z350⟩,⟨(R Z1356 u89 89),Z5300,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2169,Z5842,Z2169,Z2169⟩,⟨Z3048,(R Z6857 u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u11 Z574 11),Z4918,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u96 Z1559 96),Z5411,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z6070,Z2338,Z2338⟩,⟨Z3253,Z7014,Z3253,Z3253⟩⟩,⟨⟨(R u50 Z901 50),Z4994,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1800,Z5578,Z1800,Z1800⟩,⟨(R u112 Z2483 112),(R Z6378 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3436,Z7170,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7207,(R u1 Z8 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5000,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1817 u97 97),Z5584,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2512 113),Z6394,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,(R Z7555 u116 116),(R u65 Z233 65)⟩,⟨Z1148,Z5107,Z1148,Z1148⟩,⟨Z2015,Z5726,Z2015,Z2015⟩,⟨Z2837,Z6708,Z2837,Z2837⟩⟩,⟨⟨Z359,Z4747,Z7816,Z359⟩,⟨(R u25 (R u11 Z1363 11) 25),Z5312,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨(R u98 Z2179 98),Z5852,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3066,(R Z6863 u116 116),Z3066,Z3066⟩⟩,⟨⟨(R Z614 u75 75),Z4924,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1576 32),Z5417,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,⟨Z3259,Z7020,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3533,(R Z7259 u116 116),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u83 (R Z988 u81 81) 83),Z5019,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1893 u33 33),Z5628,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u50 Z2642 50),Z6486,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z272,Z3820,(R Z7661 u116 116),Z272⟩,⟨(R u83 Z1191 83),Z5189,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2038 48),Z5749,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2942 u89 89),Z6734,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z459,Z4805,(R Z7842 u116 116),Z459⟩,⟨(R u32 Z1432 32),Z5345,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z5870,Z2229,Z2229⟩,⟨(R (R Z3126 u53 53) u57 57),Z6889,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z660 77),Z4940,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1608 96),Z5484,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6138,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3320,Z7046,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3616,(R Z7280 u116 116),Z159⟩,⟨(R (R Z1068 u17 17) u53 53),Z5044,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5662,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2726 113),Z6600,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z302,Z3859,(R Z7770 u116 116),Z302⟩,⟨(R u96 Z1236 96),Z5220,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z5784,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z6760,Z2985,Z2985⟩⟩,⟨⟨Z495,Z4870,Z495,Z495⟩,⟨(R Z1490 u13 13),Z5368,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2261 48),Z5984,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3157,Z6916,Z3157,Z3157⟩⟩,⟨⟨(R u77 Z702 77),Z4960,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1650 96),Z5519,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6178,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,Z7111,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3663,Z7535,(R Z189 u66 66)⟩,⟨Z1122,Z5065,Z1122,Z1122⟩,⟨Z1977,Z5695,Z1977,Z1977⟩,⟨Z2797,Z6644,Z2797,Z2797⟩⟩,⟨⟨Z334,Z3878,Z7794,Z334⟩,⟨Z1327,Z5256,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z5828,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3029,(R Z6823 u116 116),Z3029,Z3029⟩⟩,⟨⟨(R u11 Z531 11),Z4907,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1532 32),Z5393,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2317 u13 13),Z6030,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3222,Z7001,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4978,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5563,Z1770,Z1770⟩,⟨(R u112 Z2472 112),Z6228,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3413,Z7154,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z7212,(R u65 Z28 65)⟩,⟨(R u83 Z968 83),Z5006,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R Z1839 u34 34),Z5590,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6458,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z247,Z3715,Z7563,Z247⟩,⟨Z1163,Z5137,Z1163,Z1163⟩,⟨Z2019,Z5731,Z2019,Z2019⟩,⟨(R Z2864 u54 54),Z6714,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z377,Z4760,(R Z7821 u116 116),Z377⟩,⟨(R u11 Z1379 11),Z5328,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨Z3078,Z6868,Z3078,Z3078⟩⟩,⟨⟨(R u77 Z646 77),Z4928,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1580 32),Z5437,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z6094,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z7025 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3557,Z7264,(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 Z1016 83),Z5028,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1899,Z5633,Z1899,Z1899⟩,⟨Z2646,Z6572,Z2646,Z2646⟩⟩,⟨⟨Z282,Z3826,Z7669,Z282⟩,⟨(R u32 Z1203 32),Z5194,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),Z5764,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z6741,Z2959,Z2959⟩⟩,⟨⟨Z474,Z4816,Z474,Z474⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),Z5879,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3132,(R Z6895 u116 116),Z3132,Z3132⟩⟩,⟨⟨(R u77 Z666 77),Z4944,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1632 32),Z5492,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R Z6146 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,Z7051,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z163,Z3620,Z7291,Z163⟩,⟨Z1083,Z5048,Z1083,Z1083⟩,⟨(R u98 Z1955 98),Z5668,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2774 118),(R Z6608 u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z310,Z3863,Z7775,Z310⟩,⟨(R u96 Z1244 96),Z5233,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5788,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2994 u114 114),Z6794,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z504,Z4883,Z504,Z504⟩,⟨(R u77 Z1506 77),Z5372,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2275 112),Z6000,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u54 54),Z6952,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u77 Z706 77),Z4965,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1654 96),Z5534,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6198,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,Z7117,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3670,Z7539,(R u1 Z195 1)⟩,⟨Z1127,Z5070,Z1127,Z1127⟩,⟨Z1989,Z5702,Z1989,Z1989⟩,⟨Z2818,Z6652,Z2818,Z2818⟩⟩,⟨⟨Z342,Z3884,Z7799,Z342⟩,⟨Z1349,Z5277,Z1349,Z1349⟩,⟨Z2146,Z5833,Z2146,Z2146⟩,⟨Z3037,Z6849,Z3037,Z3037⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z4911,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u96 Z1546 96),Z5402,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6036,Z2329,Z2329⟩,⟨Z3235,Z7006,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4985,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5567,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6365,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3424,(R Z7159 u116 116),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,Z7230,(R u1 Z38 1)⟩,⟨(R u83 Z972 83),Z5011,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R u98 Z1846 98),Z5606,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2613 113),Z6466,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z261,Z3758,Z7652,Z261⟩,⟨Z1177,Z5157,Z1177,Z1177⟩,⟨Z2024,Z5738,Z2024,Z2024⟩,⟨(R u118 Z2870 118),Z6723,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z400,Z4771,Z7830,Z400⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨(R u11 Z2204 11),Z5862,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨(R Z3102 u116 116),(R Z6873 u116 116),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u77 Z651 77),Z4932,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1600 96),Z5454,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6102,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7033,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3564,Z7269,(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1023 83),Z5033,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1918 u97 97),Z5641,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6580 u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z289,Z3830,(R Z7674 u116 116),Z289⟩,⟨(R u32 Z1215 32),Z5198,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z5774,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z6746,Z2965,Z2965⟩⟩,⟨⟨(R Z480 u9 9),Z4825,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1456 96),Z5358,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z5942,Z2242,Z2242⟩,⟨Z3143,Z6905,Z3143,Z3143⟩⟩,⟨⟨(R u77 Z670 77),Z4948,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1642 32),Z5501,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6157,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,Z7088,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z174,Z3649,(R Z7506 u116 116),Z174⟩,⟨(R Z1093 u81 81),Z5055,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6620,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z322,Z3870,Z7780,Z322⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5240,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2110,Z5815,Z2110,Z2110⟩,⟨Z3005,(R Z6800 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z510 u66 66),Z4896,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1514 u89 89),Z5376,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6008 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u54 54),Z6957,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u11 Z741 11),Z4969,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1658 96),Z5544,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6206,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,Z7142,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3677,Z7544,(R u1 Z207 1)⟩,⟨Z1133,Z5080,Z1133,Z1133⟩,⟨Z1996,Z5710,Z1996,Z1996⟩,⟨Z2829,(R Z6666 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z347,Z4736,(R Z7804 u116 116),Z347⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨(R Z2162 u34 34),Z5838,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3044,Z6854,Z3044,Z3044⟩⟩,⟨⟨(R u11 Z568 11),Z4915,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u96 Z1556 96),Z5407,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,Z6056,Z2335,Z2335⟩,⟨Z3250,(R Z7010 u116 116),Z3250,Z3250⟩⟩,⟨⟨Z883,Z4991,Z883,Z883⟩,⟨Z1797,Z5574,Z1797,Z1797⟩,⟨(R u112 Z2480 112),Z6370,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3430,Z7167,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3525,Z7235,Z88⟩,⟨(R u83 (R Z983 u81 81) 83),Z5015,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R Z1869 u116 116),Z5615,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6478,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z267,Z3762,Z7657,Z267⟩,⟨(R u83 Z1186 83),Z5173,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2028,Z5743,Z2028,Z2028⟩,⟨(R u113 Z2927 113),Z6728,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z405,Z4778,(R Z7838 u116 116),Z405⟩,⟨(R u32 Z1425 32),Z5339,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨Z3108,Z6881,Z3108,Z3108⟩⟩,⟨⟨(R u77 Z656 77),Z4936,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1604 96),Z5470,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6122,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7039,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z153,Z3595,Z7275,Z153⟩,⟨Z1042,Z5037,Z1042,Z1042⟩,⟨(R Z1923 u97 97),Z5647,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2719 113),Z6592,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3854,Z7685,(R Z296 u66 66)⟩,⟨(R u32 Z1221 32),Z5203,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z5779,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2976,Z6755,Z2976,Z2976⟩⟩,⟨⟨Z488,Z4848,Z488,Z488⟩,⟨(R u25 Z1471 25),Z5363,(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨(R u48 Z2254 48),Z5960,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3152,(R Z6911 u116 116),Z3152,Z3152⟩⟩,⟨⟨(R Z693 u13 13),Z4952,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1646 96),Z5513,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6162,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z185,Z3656,Z7511,Z185⟩,⟨Z1101,Z5059,Z1101,Z1101⟩,⟨(R u118 Z1966 118),Z5687,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6632 u116 116),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z330,Z3874,(R Z7785 u116 116),Z330⟩,⟨(R u25 Z1315 25),Z5251,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),Z6805,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z521 11),Z4903,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R u32 Z1522 32),Z5381,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,Z6022,Z2300,Z2300⟩,⟨(R u118 Z3201 118),Z6975,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u77 Z765 77),Z4973,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5550,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),Z6220,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,(R Z7146 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3699,Z7549,(R u65 Z226 65)⟩,⟨(R u118 Z1139 118),Z5096,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2007,Z5714,Z2007,Z2007⟩,⟨Z2833,Z6696,Z2833,Z2833⟩⟩,⟨⟨Z351,Z4742,Z7812,Z351⟩,⟨(R Z1357 u89 89),Z5301,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u98 Z2170 98),Z5845,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3049,Z6859,Z3049,Z3049⟩⟩,⟨⟨Z591,Z4920,Z591,Z591⟩,⟨(R u96 Z1560 96),Z5413,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2339 77),Z6074,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3254,Z7015,Z3254,Z3254⟩⟩,⟨⟨(R u50 Z902 50),Z4995,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R Z1812 u97 97),Z5579,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2484 112),(R Z6380 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,Z7171,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3455,Z7208,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5001,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1818,Z5585,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z3708,(R Z7556 u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1151,Z5125,Z1151,Z1151⟩,⟨Z2016,Z5727,Z2016,Z2016⟩,⟨Z2838,Z6710,Z2838,Z2838⟩⟩,⟨⟨Z360,Z4750,Z7817,Z360⟩,⟨(R u11 Z1370 11),Z5317,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u98 Z2180 98),Z5854,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3074,Z6865,Z3074,Z3074⟩⟩,⟨⟨(R Z616 u75 75),Z4925,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1577 32),Z5422,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z6088,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7021,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z7261,(R u1 Z101 1)⟩,⟨Z989,Z5020,Z989,Z989⟩,⟨(R (R Z1894 u33 33) u53 53),Z5630,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 Z2643 50),Z6488,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z276,Z3821,Z7664,Z276⟩,⟨(R u83 Z1192 83),Z5191,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2039 48),Z5750,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,Z6736,Z2946,Z2946⟩⟩,⟨⟨Z471,Z4807,Z7849,Z471⟩,⟨(R u96 Z1440 96),Z5346,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z5871,Z2232,Z2232⟩,⟨(R (R Z3127 u53 53) u57 57),Z6892,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z663 77),Z4941,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1624,Z5487,Z1624,Z1624⟩,⟨(R u112 Z2387 112),Z6140,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3321,(R Z7047 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z160,Z3617,(R Z7281 u116 116),Z160⟩,⟨Z1070,Z5045,Z1070,Z1070⟩,⟨(R u98 Z1951 98),Z5665,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 Z2762 118),Z6602,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z303,Z3860,Z7772,Z303⟩,⟨(R u96 Z1238 96),Z5225,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z5785,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z6761,Z2988,Z2988⟩⟩,⟨⟨Z497,Z4875,Z497,Z497⟩,⟨(R u77 Z1500 77),Z5369,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2269 112),Z5994,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z6947,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z703 77),Z4961,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1651 96),Z5524,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6180,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,(R Z7112 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3665,Z7536,(R Z190 u66 66)⟩,⟨Z1124,Z5067,Z1124,Z1124⟩,⟨Z1978,Z5696,Z1978,Z1978⟩,⟨Z2807,Z6646,Z2807,Z2807⟩⟩,⟨⟨Z335,Z3879,Z7795,Z335⟩,⟨Z1333,Z5257,Z1333,Z1333⟩,⟨(R Z2134 u97 97),Z5830,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3030,Z6826,Z3030,Z3030⟩⟩,⟨⟨(R u11 Z532 11),Z4908,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R u32 Z1533 32),Z5394,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2318 u13 13),Z6032,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3228,Z7002,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4979,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1783,Z5564,Z1783,Z1783⟩,⟨(R u112 Z2473 112),Z6230,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3417,Z7155,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3488,Z7213,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u83 Z969 83),Z5007,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1843,Z5592,Z1843,Z1843⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6460,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z249,Z3733,Z7564,Z249⟩,⟨Z1164,Z5138,Z1164,Z1164⟩,⟨Z2020,Z5732,Z2020,Z2020⟩,⟨Z2865,Z6717,Z2865,Z2865⟩⟩,⟨⟨Z378,Z4762,(R Z7822 u116 116),Z378⟩,⟨(R u83 Z1395 83),Z5330,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u11 Z2193 11),Z5859,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3081,(R Z6870 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z647 77),Z4929,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1581 32),Z5438,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6096,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7026 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,Z7265,(R u65 Z118 65)⟩,⟨(R u83 Z1017 83),Z5029,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1905,Z5636,Z1905,Z1905⟩,⟨Z2647,Z6574,Z2647,Z2647⟩⟩,⟨⟨Z283,Z3827,Z7670,Z283⟩,⟨(R u32 Z1209 32),Z5195,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5765,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2961 50),(R Z6742 u116 116),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z475,Z4817,Z475,Z475⟩,⟨(R u96 Z1450 96),Z5355,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),Z5883,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3135,Z6898,Z3135,Z3135⟩⟩,⟨⟨(R u77 Z667 77),Z4945,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1633 32),Z5493,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2399,(R Z6148 u116 116),Z2399,Z2399⟩,⟨Z3326,Z7083,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z164,Z3644,Z7503,Z164⟩,⟨(R Z1089 u81 81),Z5049,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5669,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 Z2775 118),Z6614,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z315,Z3866,(R Z7776 u116 116),Z315⟩,⟨(R u96 Z1245 96),Z5234,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5796,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z6797,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z506 u66 66),Z4890,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1507,Z5373,Z1507,Z1507⟩,⟨(R u112 Z2279 112),Z6002,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u54 54),(R Z6953 u116 116),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u77 Z707 77),Z4966,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1655 96),Z5538,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6200,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,Z7137,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3671,(R Z7540 u116 116),(R u1 Z200 1)⟩,⟨(R u118 Z1128 118),Z5071,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨Z2821,(R Z6658 u116 116),Z2821,Z2821⟩⟩,⟨⟨Z343,Z3886,Z7800,Z343⟩,⟨Z1350,Z5279,Z1350,Z1350⟩,⟨(R Z2157 u34 34),Z5834,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3038,(R Z6850 u116 116),Z3038,Z3038⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z4912,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u96 Z1547 96),Z5403,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2330 77),Z6046,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3236,Z7007,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4986,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5570,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6366,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3425,(R Z7160 u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3521,Z7231,(R u1 Z40 1)⟩,⟨(R u83 Z979 83),Z5012,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R u98 Z1848 98),Z5610,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6468,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z262,Z3759,Z7653,Z262⟩,⟨(R u83 Z1180 83),Z5164,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2025,Z5740,Z2025,Z2025⟩,⟨(R Z2891 u116 116),Z6724,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z401,Z4774,Z7831,Z401⟩,⟨(R u32 Z1414 32),Z5336,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u11 Z2205 11),Z5863,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨(R Z3103 u116 116),Z6878,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z652 77),Z4933,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1601 96),Z5462,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6104,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7034,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7270,Z141⟩,⟨Z1027,Z5034,Z1027,Z1027⟩,⟨(R Z1919 u97 97),Z5642,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6586,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z293,Z3831,(R Z7675 u116 116),Z293⟩,⟨(R u32 Z1216 32),Z5200,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z5775,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2966 50),Z6747,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R Z481 u9 9),Z4833,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1457 96),Z5359,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z5954,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3144,Z6908,Z3144,Z3144⟩⟩,⟨⟨Z671,Z4949,Z671,Z671⟩,⟨(R u96 Z1643 96),Z5505,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6158,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7089 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z175,Z3651,Z7508,Z175⟩,⟨(R Z1094 u81 81),Z5056,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 Z1960 118),Z5681,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6622,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z323,Z3871,Z7781,Z323⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5241,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2113,Z5816,Z2113,Z2113⟩,⟨Z3006,Z6802,Z3006,Z3006⟩⟩,⟨⟨(R Z511 u66 66),Z4897,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1519,Z5377,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6016,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3189 118),Z6958,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u11 Z742 11),Z4970,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u98 Z1749 98),Z5545,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2437 112),Z6208,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,Z7143,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3680,Z7545,(R u1 Z213 1)⟩,⟨(R u118 Z1134 118),Z5087,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1998,Z5711,Z1998,Z1998⟩,⟨Z2830,(R Z6668 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z348,Z4737,(R Z7805 u116 116),Z348⟩,⟨(R Z1354 u89 89),Z5298,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u98 Z2164 98),Z5840,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3046,Z6855,Z3046,Z3046⟩⟩,⟨⟨(R u11 Z569 11),Z4916,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1557 96),Z5409,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2336 77),Z6066,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3251,Z7012,Z3251,Z3251⟩⟩,⟨⟨(R u50 Z896 50),Z4992,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1798,Z5575,Z1798,Z1798⟩,⟨(R u112 Z2481 112),Z6372,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,Z7168,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3528,Z7236,(R u1 Z89 1)⟩,⟨(R u83 (R Z984 u81 81) 83),Z5016,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1871,Z5616,Z1871,Z1871⟩,⟨(R u50 Z2639 50),Z6480,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z268,Z3763,Z7658,Z268⟩,⟨(R u83 Z1187 83),Z5178,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2029,Z5744,Z2029,Z2029⟩,⟨(R u113 Z2930 113),Z6729,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4779,(R Z7839 u116 116),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u32 Z1426 32),Z5340,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z5867,Z2223,Z2223⟩,⟨Z3109,Z6882,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z657 77),Z4937,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1605 96),Z5471,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6124,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z154,Z3613,Z7276,Z154⟩,⟨Z1044,Z5040,Z1044,Z1044⟩,⟨Z1924,Z5649,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6594,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3855,Z7686,(R Z298 u66 66)⟩,⟨(R u96 Z1229 96),Z5205,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z5780,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,Z6756,Z2978,Z2978⟩⟩,⟨⟨Z489,Z4860,Z489,Z489⟩,⟨(R u25 Z1477 25),Z5365,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u48 Z2255 48),Z5962,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3153,Z6913,Z3153,Z3153⟩⟩,⟨⟨(R Z694 u13 13),Z4956,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1647 96),Z5515,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z6164,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7094,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z186,Z3658,Z7531,Z186⟩,⟨Z1103,Z5060,Z1103,Z1103⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5692,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2787,Z6638,Z2787,Z2787⟩⟩,⟨⟨Z331,Z3875,(R Z7786 u116 116),Z331⟩,⟨(R u25 Z1316 25),Z5252,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2122,Z5825,Z2122,Z2122⟩,⟨(R (R Z3025 u51 51) u57 57),Z6820,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z522 11),Z4904,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1523 32),Z5389,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2306,Z6024,Z2306,Z2306⟩,⟨(R u118 Z3202 118),(R Z6976 u116 116),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u77 Z766 77),Z4974,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5560,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),Z6222,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,Z7149,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3701,Z7550,(R u65 Z227 65)⟩,⟨(R u118 Z1140 118),Z5101,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2009,Z5715,Z2009,Z2009⟩,⟨Z2834,Z6700,Z2834,Z2834⟩⟩,⟨⟨Z352,Z4743,Z7813,Z352⟩,⟨(R Z1358 u89 89),Z5302,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2171 98),Z5846,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3050,Z6860,Z3050,Z3050⟩⟩,⟨⟨Z606,Z4921,Z606,Z606⟩,⟨(R u96 Z1561 96),Z5414,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2340 77),Z6076,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3255,(R Z7016 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u50 Z903 50),Z4996,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1813 u97 97),Z5580,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2485 112),Z6388,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3439,Z7172,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41460 ok41460)
