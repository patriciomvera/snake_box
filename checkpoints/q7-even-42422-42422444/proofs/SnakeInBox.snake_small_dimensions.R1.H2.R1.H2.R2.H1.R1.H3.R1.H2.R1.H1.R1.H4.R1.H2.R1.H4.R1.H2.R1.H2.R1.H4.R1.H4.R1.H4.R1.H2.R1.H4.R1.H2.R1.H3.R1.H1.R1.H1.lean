import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s40454 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3260747) (lf 945838390623027222) (lf 1106053)) (node (lf 96218610196615) (lf 7527055294175667142684) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453641) (lf 1135020364251758670) (lf 44535120453641) (lf 44535120453641)) (node (lf 892997) (lf 115459526328402) (lf 892997) (lf 892997))) (node (node (lf 42333143965709) (lf 3506559) (lf 891803990382395418) (lf 42333143965709)) (node (lf 103365704188044) (lf 7527109338470707314718) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197556239) (lf 1157536164304470028) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 7748272099076415275020) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 7526983229984559317008) (lf 7305793448880598712356) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 8855355984270085161004) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 141304022384660) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135045110511911098) (lf 9002686725987477143566) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 33537051025429) (lf 6198808653873847435288) (lf 9002956957358282653738) (lf 33537051025429)) (node (lf 8523341883) (lf 8043618184630142189620) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051466) (lf 1125990077601628196) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3522841) (lf 891802890870751252) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 747680008763654166) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 9150422815860589019164) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7969930299079227113608) (lf 10805583892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16711999689) (lf 1157560360539963508) (lf 16711999689) (lf 16711999689))) (node (node (lf 112710479126669) (lf 927848737299611694) (lf 891820483057057818) (lf 112710479126669)) (node (lf 131403384971407) (lf 7896134291938117009438) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491791) (lf 1157507577135939598) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104933028021) (lf 882782497342177292) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946361877) (lf 7895981161854204739600) (lf 9076707901557701165092) (lf 1946361877)) (node (lf 8120639541) (lf 1080958477025542188) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 141297311383574) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 7305658328797149446158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915351) (lf 7527046284777389129752) (lf 9076743947946906239044) (lf 52228882915351)) (node (lf 499761) (lf 9150548930943806783542) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 1157559255793827878) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 1125991174495322132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 9224254824853300346902) (lf 1188989886728896521)) (node (lf 1342104577880981547) (lf 981870489130188828) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058124478226456770) (lf 1157516372826439688) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 909801896485748744) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 131954482593904) (lf 1098989367538040858) (lf 43433863667727)) (node (lf 3288670225) (lf 7822203205952626606120) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 141296774512654) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537855774774) (lf 9224119711366920847372) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118209782210711) (lf 7379508356586416799760) (lf 8781532975879558823974) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 9297996778346138517550) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 108862456250394) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 8781596013080202592270) (lf 3219847) (lf 3219847))) (node (node (lf 999903581619609742) (lf 7896134288639582126104) (lf 945866979670638666) (lf 999903581619609742)) (node (lf 1728707) (lf 8855419042361449857082) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 1157560355573907498) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 1126007667169984532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 9224443976037650251798) (lf 110512261243017)) (node (lf 1053944578930204810) (lf 7379481342685233922078) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912724082829) (lf 141296639574028) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 7453223270889304653832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198828687) (lf 6420169578360718196752) (lf 7305658340891777351716) (lf 113811198828687)) (node (lf 16443220149) (lf 7822203208151649861676) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 141298653020180) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 675618010907705358) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972865490711134344) (lf 8043681215233716191248) (lf 9224317884044176670758) (lf 972865490711134344)) (node (lf 8389107741) (lf 954858786970566702) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 747687708901818404) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326221) (lf 1098960780235292692) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 8855148809891132719132) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 9298140910026889052236) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1157540566243360838) (lf 1826977) (lf 1826977)) (node (lf 3178821) (lf 1108000964973576212) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 6125057705276382412822) (lf 1597575)) (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 9150666042126304673878) (lf 114912455614661) (lf 114912455614661)) (node (lf 565285) (lf 1157560358258262098) (lf 565285) (lf 565285))) (node (node (lf 1207006483456327693) (lf 927848735823216664) (lf 1071947978161569818) (lf 1207006483456327693)) (node (lf 25841409253391) (lf 8043618172535514284062) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 141296640294924) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132188794928) (lf 765688905285664780) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697043081) (lf 8855148803294062952464) (lf 8781532974780047196196) (lf 114908697043081)) (node (lf 12282290327) (lf 7896134299634698403884) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 747686058896179222) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 891790796242763790) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237020685) (lf 8043483061248158040088) (lf 7748524331441874059332) (lf 51129237020685)) (node (lf 4228243487) (lf 1080962875072053300) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 882796797234806822) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 1071946878649925652) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 7305676347593705472022) (lf 13355835527)) (node (lf 101716168335525) (lf 7822320292945868685340) (lf 101716168335525) (lf 101716168335525)) (node (lf 181424653697099) (lf 141303216980001) (lf 181424653697099) (lf 181424653697099)) (node (lf 16712081577) (lf 630578715964833800) (lf 16712081577) (lf 16712081577))) (node (node (lf 112711552835717) (lf 107214598553654) (lf 1071964470836232218) (lf 112711552835717)) (node (lf 131404458745999) (lf 927828393113272350) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 1157515273717448718) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555110105268) (lf 1071933684510310412) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 46732801155093) (lf 6715398548333900709904) (lf 9224317882944665042980) (lf 46732801155093)) (node (lf 12416639157) (lf 9297969756748374245422) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1107974029086474262) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975227999) (lf 7231889366900686536718) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 34636696838159) (lf 7600842268271616311320) (lf 1107993268392394820) (lf 34636696838159)) (node (lf 1564833) (lf 1116992771602710582) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 882798996258062378) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 945849385739436052) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 9002902903167637831702) (lf 92919001325703)) (node (lf 163831125229611) (lf 6862945487022662680606) (lf 163831125229611) (lf 163831125229611)) (node (lf 8634058124478159274122) (lf 891801246032773128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194637) (lf 1098953083653881864) (lf 7584194637) (lf 7584194637))) (node (node (lf 96216999387275) (lf 6198790635077291409424) (lf 1108000964973576218) (lf 96216999387275)) (node (lf 12483739828) (lf 819747499614322728) (lf 12483739828) (lf 12483739828)) (node (lf 16174948557) (lf 1157560353694859278) (lf 16174948557) (lf 16174948557)) (node (lf 136356019617974) (lf 7748515293456293724172) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 963870386419859607) (lf 819734305474789392) (lf 7453376409769309945894) (lf 963870386419859607)) (node (lf 16845889723) (lf 900815591442022446) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 115459526115354) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 1098956382189486094) (lf 3416479) (lf 3416479))) (node (node (lf 270365) (lf 1134990677437808664) (lf 1071972167417954386) (lf 270365)) (node (lf 117111747322053) (lf 9298239979323086733370) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1157536168062566468) (lf 778329) (lf 778329)) (node (lf 3359035) (lf 1071965570347876372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793297612932) (lf 3342715) (lf 765702099425329178) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 8855220868584682405918) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 141296639623180) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648379043718479918) (lf 7748515291257270468616) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7600842271574581174410) (lf 7600761199080276983824) (lf 8781397866791225835556) (lf 7600842271574581174410)) (node (lf 1098981675520925860) (lf 9297942734051098345516) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327672045589) (lf 141300532297748) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727731871803) (lf 765690004797292558) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 2080612379) (lf 918813497277120528) (lf 9003083055948826001446) (lf 2080612379)) (node (lf 12685107357) (lf 963865986225324078) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 882795697723179044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375377) (lf 93461307146260) (lf 3375377) (lf 3375377))) (node (node (lf 98967590600869) (lf 6346436651858344083484) (lf 98967590600869) (lf 98967590600869)) (node (lf 118210990497927) (lf 8043744299713359953998) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 1157559257941311558) (lf 1810593) (lf 1810593)) (node (lf 3162439) (lf 135247849947156) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 11074084997) (lf 3424597) (lf 7453223278585886048278) (lf 11074084997)) (node (lf 1035927981128999046) (lf 7379517370382741323804) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027399367) (lf 9298239996915272777818) (lf 14027399367) (lf 14027399367)) (node (lf 1892519) (lf 141303753916524) (lf 1892519) (lf 1892519))) (node (node (lf 112709673787531) (lf 981891931620196380) (lf 882798990016725018) (lf 112709673787531)) (node (lf 34637770711055) (lf 837756400565698590) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439695047) (lf 1157559254048997388) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389599349) (lf 76973061865484) (lf 8389599349) (lf 8389599349))) (node (node (lf 936836693155217544) (lf 6346436645261274316816) (lf 7748524313849688014884) (lf 936836693155217544)) (node (lf 135802505322663) (lf 927836089694666796) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 882794047717539862) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329235005) (lf 1098956382188814350) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 7379409281792660979736) (lf 9076689904751377694788) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 7896125297933001785398) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 909818394999078950) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 765703198936973332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 9002776802378071228438) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 918820094346887196) (lf 12416524455) (lf 12416524455)) (node (lf 129206509478091) (lf 1157503178686709768) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549855912) (lf 7748272096877392019464) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 7527046280383705464964) (lf 954875284275494988) (lf 945864778902454298) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 9150566932148176764958) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965263) (lf 1157518572252381198) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 7600842263873569800208) (lf 7231889380094826070054) (lf 30238650343447)) (node (lf 12416622761) (lf 9150404811357684154414) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 90170758299674) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056895) (lf 882783599538503694) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798350) (lf 7896026202248525037592) (lf 9076707920249398837318) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 8855355991966666555450) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 909820594022334506) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 1125993373518610452) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92918464454789) (lf 3408249) (lf 8781559988681230073878) (lf 92918464454789)) (node (lf 102815948431499) (lf 6862963501421172195358) (lf 102815948431499) (lf 102815948431499)) (node (lf 42336231399437) (lf 141296371859464) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 738665108095582216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113809185431687) (lf 7379382255796850196496) (lf 135247849947162) (lf 113809185431687)) (node (lf 1523894) (lf 918826691416653864) (lf 1523894) (lf 1523894)) (node (lf 16174948497) (lf 141297310679060) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515448) (lf 9002902897670079692812) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 7896044212248988041232) (lf 909818391442309158) (lf 13745439023113)) (node (lf 4094124085) (lf 918829989951537198) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 130852689133594) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 747680004065902612) (lf 3547567) (lf 3547567))) (node (node (lf 1319069) (lf 6641539521041959993372) (lf 9003083080138081812562) (lf 1319069)) (node (lf 954875284611965122) (lf 8855365006862502707272) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 729169) (lf 141300398391364) (lf 729169) (lf 729169)) (node (lf 3350935) (lf 945866977925742612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3441021) (lf 945846087204503578) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 6862999530218191224862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936861435992506508) (lf 1157516373094875148) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507191861423) (lf 909801898767892488) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9346855575561) (lf 702640715162943504) (lf 7305676355290286866468) (lf 9346855575561)) (node (lf 65424633159703) (lf 7527109346167288709164) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 10805411860) (lf 119311307530437) (lf 119311307530437)) (node (lf 1702429936633724986) (lf 945833992576466958) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6107144219) (lf 9150512881256066826256) (lf 7748515309948968140842) (lf 6107144219)) (node (lf 16980091061) (lf 981880384734838830) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 909817295487451172) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490065) (lf 7247970324) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 6420241642551826022428) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 963883578411368526) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105553) (lf 1157540566511796298) (lf 2105553) (lf 2105553)) (node (lf 3293511) (lf 1126030756914511892) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 13221798021) (lf 3375457) (lf 9002749780780306956310) (lf 13221798021)) (node (lf 31338833174565) (lf 7600896313666168111132) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 1117024657439916144) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 1157559260625666158) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 927848736896958504) (lf 1071950177184858138) (lf 86321394720901)) (node (lf 96218744414351) (lf 7600977379558972555294) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 1157562552583929868) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131061) (lf 7231799293808627335180) (lf 8121131061) (lf 8121131061))) (node (node (lf 221207) (lf 6862963493724590800912) (lf 9224263839749136498724) (lf 221207)) (node (lf 3825655849) (lf 963864886713696300) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 1157536164975558678) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 7748371179367729233934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224588) (lf 6346436649659320827928) (lf 9224281871739832057924) (lf 990895282853224588)) (node (lf 12819226783) (lf 927841587252805686) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 91270270517286) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 945847186716147732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 882787997585014806) (lf 40134926016521)) (node (lf 11342749833) (lf 8043735265026314502172) (lf 11342749833) (lf 11342749833)) (node (lf 129206375243915) (lf 1157507576733286408) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846282987) (lf 747672307484491784) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 981897981551394894) (lf 1107994367903711258) (lf 1171471)) (node (lf 3288719377) (lf 1134993975972691998) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 909815644944941070) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 6272640659568023879692) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985504407) (lf 9150368766067990708240) (lf 7305793449980110340134) (lf 100615985504407)) (node (lf 16711622825) (lf 7896044228741662457902) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 93469293232154) (lf 5973401673) (lf 5973401673)) (node (lf 2105597) (lf 9002902898769591320590) (lf 2105597) (lf 2105597))) (node (node (lf 122608365592727) (lf 7822320290746845429784) (lf 1071965570348187718) (lf 122608365592727)) (node (lf 1153025970829459616) (lf 8855364999165921312826) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 6375989279) (lf 141298653560874) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 107759387836436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261111941) (lf 3506553) (lf 9002956946363166375958) (lf 110512261111941)) (node (lf 129205167022219) (lf 8855211861385427648542) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551661581) (lf 1125988426656464904) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314162220) (lf 945830694041632776) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 113811198697611) (lf 684626316653428752) (lf 1108019656671526938) (lf 113811198697611)) (node (lf 93091568025198314593222676) (lf 1134999473530830888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 981902380739748034) (lf 141298250317844) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16712130777) (lf 9076743917160580661260) (lf 16712130777) (lf 16712130777))) (node (node (lf 84628054252200188107210760) (lf 7527172381168909221904) (lf 9224281855247157641254) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 8855364992568851546158) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 135250735710234) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 909809593067159572) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 7526983236581629083676) (lf 1126034055449444460) (lf 29140078370853)) (node (lf 1630279) (lf 8043708269816829296716) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 1157560357318737988) (lf 1827037) (lf 1827037)) (node (lf 3473729) (lf 1126010965704917012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624500363) (lf 3359103) (lf 1107975676205760538) (lf 13624500363)) (node (lf 846771849111306380) (lf 8043600158137004769310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 1157532865769537548) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796782) (lf 9076743914961557405704) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361882121) (lf 6641539514444890226704) (lf 8781415881189735350308) (lf 44531361882121)) (node (lf 12416639143) (lf 837764097147093036) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319301) (lf 141303619682324) (lf 134704470319301) (lf 134704470319301)) (node (lf 138555311341786) (lf 1125977980355641358) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 50031738740763) (lf 981863892060422160) (lf 9224254835848416624682) (lf 50031738740763)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 141298250907684) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408153) (lf 137447140966420) (lf 3408153) (lf 3408153))) (node (node (lf 161631296618535) (lf 9297933718055750565916) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466154191170060422) (lf 981897976920883278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 1157559258209747018) (lf 1892547) (lf 1892547)) (node (lf 3490121) (lf 747680004065935382) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 1138821) (lf 3293515) (lf 82470620053526) (lf 1138821)) (node (lf 100616656707719) (lf 7600842270470639566876) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166964745) (lf 1080980467258097748) (lf 48933166964745) (lf 48933166964745)) (node (lf 892965) (lf 141301337915474) (lf 892965) (lf 892965))) (node (node (lf 42334217707533) (lf 3539327) (lf 909818389160312858) (lf 42334217707533)) (node (lf 1433647) (lf 7600896314765679738910) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 945844441829752844) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577380161132323242032) (lf 639588120148426764) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 79724190736521) (lf 7600770206279531741200) (lf 7453367401470543560740) (lf 79724190736521)) (node (lf 12819292327) (lf 9150503889449974857772) (lf 12819292327) (lf 12819292327)) (node (lf 1098997070630109380) (lf 88520752578582) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 138004414546106) (lf 738668406630465550) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 51129237069845) (lf 6346382606463792283672) (lf 1098971775352274986) (lf 51129237069845)) (node (lf 4228309039) (lf 7527172400960118521908) (lf 4228309039) (lf 4228309039)) (node (lf 1126020867820241098) (lf 1157562554194542628) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375389) (lf 909817289648668692) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9002758787979561713686) (lf 13355786375)) (node (lf 10920688686960707141640) (lf 9297996768450533867548) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1663051) (lf 10805583898) (lf 1663051) (lf 1663051)) (node (lf 16711999657) (lf 1157562559563251828) (lf 16711999657) (lf 16711999657))) (node (node (lf 112711552868493) (lf 981891932828155950) (lf 909834881834975258) (lf 112711552868493)) (node (lf 105015105872015) (lf 8043708244528061857822) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 88520215707662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641074869) (lf 891789696731136012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3557007381) (lf 8043555114444149587984) (lf 9224281854147646013476) (lf 3557007381)) (node (lf 3825541145) (lf 1135001672554086444) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 1157555956185153558) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606779068) (lf 7748380186566983991310) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636696870927) (lf 7895981166252251250712) (lf 9224317900536851087428) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 9298122883533751631926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 1107976778603741222) (lf 16980353237) (lf 16980353237)) (node (lf 3375401) (lf 882798990016725012) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 7453376400973216923670) (lf 1188989886728962057)) (node (lf 1342104577880981547) (lf 1080949680932519964) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8043708269824413548682) (lf 765700456466169864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 945830694041583624) (lf 15772246187) (lf 15772246187))) (node (node (lf 1215997190170869775) (lf 138551552360572) (lf 115455969345562) (lf 1215997190170869775)) (node (lf 7583703081) (lf 7379508369780556333096) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1071945231530573838) (lf 16174948559) (lf 16174948559)) (node (lf 136905775308983) (lf 7231889365801174908940) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145159) (lf 7379517363785671557136) (lf 9002893904764476096550) (lf 118209782145159)) (node (lf 12685107371) (lf 837765196658720814) (lf 12685107371) (lf 12685107371)) (node (lf 8120901705) (lf 141300532297754) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 9002956941965119864846) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843072142) (lf 927825094578389016) (lf 9002956974950468698186) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1157562554597195818) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 909835981346619412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 6198790635083801870468) (lf 3244411) (lf 9076897045045469675542) (lf 6198790635083801870468)) (node (lf 1053944579064422538) (lf 7600842271570151194654) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121509793849541) (lf 725162012774154252) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438094895) (lf 747672312182259720) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6420178585566483398790) (lf 6641530507245635469328) (lf 7453232293481722200100) (lf 6420178585566483398790)) (node (lf 16443154597) (lf 7895990184446622285868) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 107762944606228) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 78067070566414) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320454294) (lf 9298059812248247402512) (lf 1071947978162143270) (lf 972878685320454294)) (node (lf 95509714816837451367415836) (lf 8855401021365870575662) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 50033349713947) (lf 1157516374705487908) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 1125982378402168852) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 9150296715071022415900) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 1080976069211586636) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 141300532609094) (lf 1810649) (lf 1810649)) (node (lf 3195205) (lf 1126015363751493652) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 6272631657866327261206) (lf 1597579)) (node (lf 819750800968704134) (lf 783712105525526556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502125765) (lf 9298239994716249522262) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958119) (lf 1157562557281550418) (lf 1958119) (lf 1958119))) (node (node (lf 1207006484530069517) (lf 954870333587488792) (lf 1098969576328445978) (lf 1207006484530069517)) (node (lf 61026049810471) (lf 8855274911780210950174) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 1071945231396356108) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 882782497342128140) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674566190327676371080) (lf 9150296708473952649232) (lf 9002893903664964468772) (lf 7674566190327676371080)) (node (lf 16577388711) (lf 8043708252224643252268) (lf 16577388711) (lf 16577388711)) (node (lf 65426781003847) (lf 1157516373765963798) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732019261) (lf 945833992576516110) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85835946946058649289785356) (lf 6198817661073102192664) (lf 891820485607211076) (lf 85835946946058649289785356)) (node (lf 8523341871) (lf 1135006070600597556) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 1157532867514368038) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 1098968476816801812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 7748398205363540017174) (lf 11208417415)) (node (lf 92919941079177) (lf 8043681221830785957916) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459003467) (lf 725156514947497992) (lf 181425459003467) (lf 181425459003467)) (node (lf 16174882985) (lf 630578716367486984) (lf 16174882985) (lf 16174882985))) (node (node (lf 112711552966797) (lf 981891933633462330) (lf 1098986069003108378) (lf 112711552966797)) (node (lf 855780147877691534) (lf 8043735266125826129950) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125265038) (lf 747686058359308302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136355885252788) (lf 1098955282677186572) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 46732801187861) (lf 6862972500923845558288) (lf 1071946878650515492) (lf 46732801187861)) (node (lf 12416639145) (lf 7600878309163263246382) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1157560354231730198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634616894) (lf 7305676343195658960910) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882882575) (lf 783709906502271000) (lf 1126007667170312260) (lf 52228882882575)) (node (lf 2105535) (lf 1135007170112225334) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 1157532867782803498) (lf 16980353181) (lf 16980353181)) (node (lf 3506473) (lf 93465736462356) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110511187370119) (lf 3277175) (lf 9076689879462610255894) (lf 110511187370119)) (node (lf 102816082665643) (lf 7379454321087469649950) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1157533965012746248) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1125974681820758024) (lf 7584194605) (lf 7584194605))) (node (node (lf 113809185431691) (lf 6346364587667236257808) (lf 1126015363751493658) (lf 113809185431691)) (node (lf 12483739828) (lf 7379535391378320605224) (lf 12483739828) (lf 12483739828)) (node (lf 14027432081) (lf 1125988427059118094) (lf 14027432081) (lf 14027432081)) (node (lf 136356019486902) (lf 8781532961585907662860) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 963870386017198214) (lf 7527109330774125920272) (lf 891803992932794406) (lf 963870386017198214)) (node (lf 138001528610987) (lf 7600977388355065577518) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384969) (lf 141301337702426) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 9003083042754686468110) (lf 3449251) (lf 3449251))) (node (node (lf 270361) (lf 6198817663272125448220) (lf 1098993765584830546) (lf 270361)) (node (lf 112713432342661) (lf 1080966173606936634) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 945863684692525124) (lf 778321) (lf 778321)) (node (lf 3391803) (lf 1098987168514752532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7379454317793767399558) (lf 3375485) (lf 882795691481792538) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 9150368773764572102686) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 738678858970333196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740299874350) (lf 882780301003620360) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842271574581174406) (lf 7895909104260166680592) (lf 9002758795676143108132) (lf 7600842271574581174406)) (node (lf 1499191) (lf 783720901618548780) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 111061479538708) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243499579) (lf 882783596853755918) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 32437673631771) (lf 7896134284241535614992) (lf 9076870032243798425638) (lf 32437673631771)) (node (lf 16980091067) (lf 8855419035764380090414) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1157532867380150308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408145) (lf 107756703137812) (lf 3408145) (lf 3408145))) (node (node (lf 94569275629700) (lf 6420223628153316507676) (lf 94569275629700) (lf 94569275629700)) (node (lf 127008023109831) (lf 8855401038958056620110) (lf 127008023109831) (lf 127008023109831)) (node (lf 1777873) (lf 1157560357452955718) (lf 1777873) (lf 1777873)) (node (lf 3211591) (lf 137447141638164) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13221568645) (lf 3359067) (lf 7748371183765775745046) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7896026204447548293148) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614601) (lf 1080983765792981082) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 137449758998636) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 878304192522305566) (lf 891806189405683738) (lf 95118293049483)) (node (lf 61026049777679) (lf 7600959365160463040542) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 1107974028415385612) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 1098955282677137420) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 188437) (lf 6420223621556246741008) (lf 891802893421166628) (lf 188437)) (node (lf 135802505322647) (lf 8855401020266358947884) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 891801246972297238) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 6125057700878335901710) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120957017759884) (lf 7600770210677578252312) (lf 7748542345840383574084) (lf 120957017759884)) (node (lf 12819325087) (lf 918834387998048310) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1157536166049300518) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 882796790993436692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3309935) (lf 7305793441184017317910) (lf 1122313)) (node (lf 11342766217) (lf 8043708243428550230044) (lf 11342766217) (lf 11342766217)) (node (lf 113813212455051) (lf 88519813005320) (lf 113813212455051) (lf 113813212455051)) (node (lf 131956832010408) (lf 639585921125171208) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7527046286980976582794) (lf 112163273293900) (lf 108858899480602) (lf 7527046286980976582794)) (node (lf 1071961176664227982) (lf 9298140884738121613342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465169) (lf 882794047180668942) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 7453223273088327909388) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 7895990169053459496976) (lf 7305676356389798494246) (lf 47830836387863)) (node (lf 12416622745) (lf 819750798149206062) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 141298250317850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056893) (lf 8781532962685419290638) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 819738703521300504) (lf 945864780647383110) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 9298077849736501100602) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 1157536166317735978) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 891820483057057812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110510650499205) (lf 3424633) (lf 9002920917566147346454) (lf 110510650499205)) (node (lf 129205167038635) (lf 7527046288075924013086) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625469003) (lf 1071945231127920648) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389500973) (lf 747672307484540936) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198713999) (lf 7600743184681767469072) (lf 137447141638170) (lf 113811198713999)) (node (lf 1482805) (lf 7896134297435675148328) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 10804740116) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 909804097791148044) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 48929945346057) (lf 8043618164838932889616) (lf 8781559997477323096102) (lf 48929945346057)) (node (lf 4094124077) (lf 7822347324439237607470) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 141303216979994) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 765694402843820052) (lf 3383707) (lf 3383707))) (node (node (lf 1319065) (lf 6715326497336932417564) (lf 9224471030620763357266) (lf 1319065)) (node (lf 918844288368394372) (lf 927851482857455688) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1056857) (lf 1071964474259128388) (lf 1056857) (lf 1056857)) (node (lf 3375425) (lf 111057922768916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 90167201529882) (lf 13624254603)) (node (lf 103915460059301) (lf 7379508364282998194206) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769868) (lf 765700456734605324) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411798191) (lf 945830695786921992) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854093) (lf 6198817656675055681552) (lf 7453250307880231714852) (lf 26939175854093)) (node (lf 11437260579666835849238) (lf 7600896322462261133356) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134704738771155) (lf 17247862804) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067163867) (lf 78072573493262) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 50031738724379) (lf 927820696531877904) (lf 882798992701292586) (lf 50031738724379)) (node (lf 12684992669) (lf 9150666020136072118318) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1157536165915082788) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522833) (lf 130849265893396) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 6862963500321660567580) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 8855419053356566134862) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1712289) (lf 141300801044554) (lf 1712289) (lf 1712289)) (node (lf 3342663) (lf 1108019656671526932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 882795696314450053) (lf 3408225) (lf 9076536757075279380502) (lf 882795696314450053)) (node (lf 22542605918217) (lf 7822257242551085383708) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 1135039055949430896) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1157560360137310318) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 954870334661230632) (lf 1098971775351734298) (lf 95117487743109)) (node (lf 131403384971431) (lf 8043699237328807100446) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491847) (lf 88520215658510) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528305913909) (lf 738667307118837772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 679959) (lf 7379472327789397770256) (lf 7748542328248197529636) (lf 679959)) (node (lf 3825655833) (lf 8855419034664868462636) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 945844442500841494) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245757) (lf 738668411462385678) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1302559) (lf 6420223625954293252120) (lf 945863681135755332) (lf 1302559)) (node (lf 516157) (lf 954863185017077814) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 141298385125414) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 91266713174036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 8781532967083465801750) (lf 40134926082057)) (node (lf 828755251310133384) (lf 8855419025868775440412) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 129207314800843) (lf 88519813054472) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 765686706262409224) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 1117005970372755534) (lf 1126008766681628698) (lf 25840603766799)) (node (lf 7583703087) (lf 6420241649148895789096) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1157536164438687758) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923154006) (lf 7231871351402665394188) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118208171548823) (lf 9297942718657935556624) (lf 7453367402570055188518) (lf 118208171548823)) (node (lf 1531963) (lf 8043618181331607306286) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 141298653020186) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 909805197302775822) (lf 2105593) (lf 2105593))) (node (node (lf 855771900802154638) (lf 7896107267041817853976) (lf 1098987168515063878) (lf 855771900802154638)) (node (lf 1614019) (lf 9298086856935755857978) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 1071950180607967274) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 1071964470836232212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 1071939182069121046) (lf 92919001391241)) (node (lf 837765199746654346) (lf 774706005782396958) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344237589254090412032012) (lf 725157614727577612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 74774038659080) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 5829873768000938803216) (lf 1126034055449444378) (lf 96217938911367)) (node (lf 12416622757) (lf 6862972516317008347180) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 91270269943828) (lf 117661972979906) (lf 117661972979906)) (node (lf 16712130745) (lf 9224317869750525509644) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107194376) (lf 7600959357463881646096) (lf 945847188461338662) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 9150512897748741242926) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 141303753916442) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 945838390622994452) (lf 3326217) (lf 3326217))) (node (node (lf 3020234789) (lf 7600770212876601507868) (lf 3020234789) (lf 3020234789)) (node (lf 1468220762757857351) (lf 8855365009061525962828) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 909835987185123398) (lf 1827033) (lf 1827033)) (node (lf 3506497) (lf 115455969345556) (lf 3506497) (lf 3506497)))) (node (node (node (lf 909820592747806859) (lf 3383707) (lf 1125990074983677978) (lf 909820592747806859)) (node (lf 103365704237220) (lf 9150404802561591132190) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535523106831) (lf 891801246301208588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913600174) (lf 9224317867551502254088) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 82208726765350394861289480) (lf 6715326490739862650896) (lf 9002776810074652622884) (lf 82208726765350394861289480)) (node (lf 12416639127) (lf 7527172396562072010796) (lf 12416639127) (lf 12416639127)) (node (lf 134704738771141) (lf 135250735710228) (lf 134704738771141) (lf 134704738771141)) (node (lf 138555311341754) (lf 6051207674188580175886) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 6107389979) (lf 1080943083862753296) (lf 891806191956049962) (lf 6107389979)) (node (lf 4228341815) (lf 1116988373556199470) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 1157555957124677668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 747687700647411732) (lf 3424537) (lf 3424537))) (node (node (lf 161631833489447) (lf 774704906270769180) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 1107996569813041226) (lf 1925315) (lf 1925315)) (node (lf 3539273) (lf 765694402843852822) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1597573) (lf 3342667) (lf 1071939182068449302) (lf 1597573)) (node (lf 127005875314855) (lf 7895990175650529263644) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101460473106039095304) (lf 1135023662786642004) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 958533) (lf 1071972170840522834) (lf 958533) (lf 958533))) (node (node (lf 42334217805837) (lf 927848735286345744) (lf 945847186716147738) (lf 42334217805837)) (node (lf 26941189316623) (lf 7822257243650597011486) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 1157540562351046668) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 76967558938636) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697059469) (lf 7895918111459421437968) (lf 7748515306650433257508) (lf 114908697059469)) (node (lf 12819292311) (lf 9298077842039919706156) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269653364932) (lf 738678859641421846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 747675606019424270) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 6862891440528599253016) (lf 1125993373519151146) (lf 33537051025421)) (node (lf 4228309023) (lf 7822320306140008218676) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 765703206922960934) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391773) (lf 945846087204503572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 9224119716864478986262) (lf 10134610055)) (node (lf 10920724719606218145800) (lf 837755301054070812) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 50033081294923) (lf 93469293944874) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503794345) (lf 1126035157578367094) (lf 15503794345) (lf 15503794345))) (node (node (lf 95118293049477) (lf 981891933230809140) (lf 945863679390810138) (lf 95118293049477)) (node (lf 131404458746023) (lf 8855364983772758523934) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 141296773840910) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664330421) (lf 945832893064888332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004497941) (lf 9297933711458680799248) (lf 945846088949710884) (lf 29139004497941)) (node (lf 8120639529) (lf 7379508373079091216430) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1098966829831716886) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609204125884) (lf 747675610717143054) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915343) (lf 774702707247513624) (lf 1071964470836559940) (lf 52228882915343)) (node (lf 1564861) (lf 963870384271835190) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1157560355305472038) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 891806189405683732) (lf 3408169) (lf 3408169)))) (node (node (node (lf 92918464454791) (lf 3211639) (lf 891795196839772182) (lf 92918464454791)) (node (lf 163830319906859) (lf 1134992876461064220) (lf 163830319906859) (lf 163830319906859)) (node (lf 8634004080183119200394) (lf 882794046778015752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498567338) (lf 74774038609928) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1216014783430656015) (lf 5756068777307456864272) (lf 1071972167417741338) (lf 1216014783430656015)) (node (lf 7583703057) (lf 7379517376979811090472) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1157555955648282638) (lf 14027448465) (lf 14027448465)) (node (lf 135805189939383) (lf 7305676342096147333132) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819742003801809030) (lf 7896026197850478526480) (lf 9076680881059448520742) (lf 819742003801809030)) (node (lf 16845873339) (lf 7600959373956556062766) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 111061479538714) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 9224317870850037137422) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 8043744270026546003992) (lf 9224317903835385970762) (lf 1318945)) (node (lf 46734412161093) (lf 9298140900131284402234) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 891820489163980868) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 945864778902454292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7379382255801213173892) (lf 3277179) (lf 9224470997635414523926) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1157507577001721868) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648386740367253582) (lf 7231889363602151653384) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 7600770206283894702214) (lf 6862891436130552741904) (lf 7748380198661611896868) (lf 7600770206283894702214)) (node (lf 134702591025317) (lf 8043564137036567134252) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 141300398063636) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979483) (lf 738668406630416398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161576584) (lf 7600977371862391160848) (lf 1107976775717978150) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 765702107411333156) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244303) (lf 90162369609748) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063557) (lf 9297870667660967264284) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486189767) (lf 1117004866230616140) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 1071965573770756166) (lf 1810641) (lf 1810641)) (node (lf 3293509) (lf 130849266565140) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 106661890015364) (lf 3293523) (lf 7231862349700968775702) (lf 106661890015364)) (node (lf 1035927981531660455) (lf 7379508363183486566428) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13490512069) (lf 1080981566769725526) (lf 13490512069) (lf 13490512069)) (node (lf 2023655) (lf 141303216980076) (lf 2023655) (lf 2023655))) (node (node (lf 1207006484530167821) (lf 878288799225069596) (lf 1107976775717404698) (lf 1207006484530167821)) (node (lf 34637770743823) (lf 9150422816960100646942) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 1157555955514064908) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541456) (lf 891789696731086860) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 936836693155233932) (lf 9297870661063897497616) (lf 9224254832549881741348) (lf 936836693155233932)) (node (lf 16577388695) (lf 8855364991469339918380) (lf 16577388695) (lf 16577388695)) (node (lf 47834326425623) (lf 765700457405693974) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731888189) (lf 78072573542414) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736280084) (lf 6420178589958019465240) (lf 8781541999571487998020) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 900819989488533558) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 891803996489564198) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 1107975676205760532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3211631) (lf 765694407273168918) (lf 13355901063)) (node (lf 11342766245) (lf 7600977378459460927516) (lf 11342766245) (lf 11342766245)) (node (lf 181425459019851) (lf 1157502079175065608) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711753897) (lf 7748263089678137262088) (lf 16711753897) (lf 16711753897))) (node (node (lf 6346382602072256233604) (lf 927851487487967304) (lf 1107993268392067098) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 8043744273325080887326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 1157516373229092878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908508340) (lf 6125057699778824273932) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1237015) (lf 7379481334988652527632) (lf 1098968476817391652) (lf 1237015)) (node (lf 12416639129) (lf 7896026214343152943150) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 1125988427595989014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186097745982) (lf 765690009226657806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664234464075638292494) (lf 7379508360984463310872) (lf 9003083072441500418116) (lf 86441664234464075638292494)) (node (lf 1548473) (lf 8043681238323460374586) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 891806195512819754) (lf 6376087631) (lf 6376087631)) (node (lf 3522857) (lf 1071950177184858132) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261111943) (lf 3309943) (lf 9224263832052555104278) (lf 110512261111943)) (node (lf 96218878664843) (lf 8043537107742221467678) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162635) (lf 909815644542287880) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 6051207670890045292552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365063) (lf 6420151563962208682000) (lf 130849266565146) (lf 87420906365063)) (node (lf 1491124) (lf 8043618178033072422952) (lf 1491124) (lf 1491124)) (node (lf 16174948553) (lf 1157562552718147598) (lf 16174948553) (lf 16174948553)) (node (lf 135805122822326) (lf 9224254819355742208012) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386419851398) (lf 7600896307069098344464) (lf 8781541983078813581350) (lf 963870386419851398)) (node (lf 16845856939) (lf 7896125293534955274286) (lf 16845856939) (lf 16845856939)) (node (lf 16711885015) (lf 10805411866) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 82465117093908) (lf 3482023) (lf 3482023))) (node (node (lf 270353) (lf 6346391615862070296604) (lf 1108000964973789266) (lf 270353)) (node (lf 117111478853765) (lf 1135009369135480890) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 1157540566109143108) (lf 761945) (lf 761945)) (node (lf 3522875) (lf 1107994367903711252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7379454317793767399556) (lf 3391869) (lf 891802890870751258) (lf 7379454317793767399556)) (node (lf 33538124849165) (lf 9297942726354516951070) (lf 33538124849165) (lf 33538124849165)) (node (lf 990906280989769924) (lf 1157515273583230988) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192090831) (lf 9002893888271801679880) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574514024582) (lf 8043483056850111528976) (lf 9224119724561060380708) (lf 7600842271574514024582)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 115459526115348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1702429936701104186) (lf 891790796242714638) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 50029859676187) (lf 8043708236831480463376) (lf 7305793452179133595690) (lf 50029859676187)) (node (lf 12685058221) (lf 9150566940944269787182) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 891802896977936420) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440913) (lf 108856348983316) (lf 3440913) (lf 3440913))) (node (node (lf 98967322140804) (lf 7379454319987958022172) (lf 98967322140804) (lf 98967322140804)) (node (lf 118211393151111) (lf 9150548944137946316878) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105561) (lf 1126008769299300422) (lf 2105561) (lf 2105561)) (node (lf 3227975) (lf 1099009158747635732) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 11074117765) (lf 3539291) (lf 738672809508896790) (lf 11074117765)) (node (lf 1384489) (lf 819740902544556060) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1117012562812010586) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 141304022384748) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 927848736225869854) (lf 945849385739436058) (lf 112710479093899)) (node (lf 61027123585039) (lf 7896107270340352737310) (lf 61027123585039) (lf 61027123585039)) (node (lf 131406606491851) (lf 1157560353560641548) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 1125976880844013580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221205) (lf 8043537100045640073232) (lf 8781541981979301953572) (lf 221205)) (node (lf 135801968320663) (lf 9150548925446248644652) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 1157533965952270358) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658288700) (lf 7231862345302922264590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120958896832669) (lf 7895918115857467949080) (lf 909834884116725828) (lf 120958896832669)) (node (lf 12819292335) (lf 7896134305132256542774) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 945847192018108454) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 891803990382395412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 7453367393773962166294) (lf 22541666230281)) (node (lf 101716168319113) (lf 8855364982673246896156) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314784459) (lf 141296371138568) (lf 129207314784459) (lf 129207314784459)) (node (lf 136354878521512) (lf 675614712372822024) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7527046286980775231620) (lf 954876383787122766) (lf 1071965570347876378) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 981871588641816606) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 891801246435426318) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 7748371178268217606156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 8043564121643404345360) (lf 7748398214159633039398) (lf 47832447000599)) (node (lf 16711622837) (lf 7527109347266800336942) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 91270269943834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056889) (lf 9002893891570336563214) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 7379535382582227583000) (lf 9002956972751445442630) (lf 105014031999119)) (node (lf 2105529) (lf 918836587021303866) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 945849391041364010) (lf 6376054815) (lf 6376054815)) (node (lf 3260715) (lf 909834881834975252) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 9076707893861119770646) (lf 92919001325701)) (node (lf 102816082649227) (lf 7895981169550786134046) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 1157555955245629448) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 765686706262458376) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911371) (lf 7895891089861657165840) (lf 1099009158747635738) (lf 96217938911371)) (node (lf 64324987297813) (lf 963862687690440744) (lf 64324987297813) (lf 64324987297813)) (node (lf 1522266157846528083) (lf 17247191060) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13872528070710125068344) (lf 945832894810177548) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 31337759285257) (lf 9297996761853464100880) (lf 9002920926362240368678) (lf 31337759285257)) (node (lf 4094124061) (lf 7896134300734210031662) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 134151224066074) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 882787994900283412) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 6862900449926877265948) (lf 1099009158747635820) (lf 1319057)) (node (lf 954873085387358340) (lf 1080973870188331080) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 729121) (lf 1157555959272161348) (lf 729121) (lf 729121)) (node (lf 3408193) (lf 1071967769371164692) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476787339) (lf 3506557) (lf 1071946878649925658) (lf 11476787339)) (node (lf 95119232770189) (lf 8043591150937750011934) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 1157518572118163468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407143362735) (lf 8781596009781667708936) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 26939175854089) (lf 6346391609265000529936) (lf 7748398213060121411620) (lf 26939175854089)) (node (lf 11437512784544570728470) (lf 8043618180232095678508) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510330785989) (lf 130852689133588) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067163835) (lf 1071934784021889038) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 3959676955) (lf 8855419019271705673744) (lf 8781532978078582079530) (lf 3959676955)) (node (lf 16980091053) (lf 9298239972726016966702) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 945846092506480676) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391763) (lf 134148203429908) (lf 3391763) (lf 3391763))) (node (node (lf 1324087980348211239) (lf 7379472334386467536924) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7896134315035445444742) (lf 9150566958536455831630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9445732885817342951584) (lf 1071967772794011722) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424585) (lf 1126034055449444372) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 9597689991) (lf 3440993) (lf 9224110709665224228886) (lf 9597689991)) (node (lf 26940786663433) (lf 7896044218846057807900) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 1135043453995942008) (lf 13490495625) (lf 13490495625)) (node (lf 15503777959) (lf 1126030759531855982) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 981891932425502760) (lf 1107978974740693018) (lf 112709673787525)) (node (lf 105015105904783) (lf 8855355976573503766558) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 141296773791758) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329169461) (lf 747674506507796492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 679963) (lf 7527046280379342618640) (lf 909817291930681380) (lf 679963)) (node (lf 8120639543) (lf 9298140892434703007788) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 1157540563022135318) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664395965) (lf 9002749776382260445198) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 17044242358287) (lf 7379454317788934766616) (lf 8781596042767016542276) (lf 17044242358287)) (node (lf 516153) (lf 8043744286519220420662) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 1071947981584711718) (lf 16980353243) (lf 16980353243)) (node (lf 3260711) (lf 1071947978161569812) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188972293469110281) (lf 3457393) (lf 9002893895968383074326) (lf 1188972293469110281)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 738678858701897736) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 882780298318872584) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 113262784921678) (lf 945866977925742618) (lf 43432789811215)) (node (lf 3288702993) (lf 8043555127638289121320) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 945844441963970574) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923153974) (lf 7305658327697637818380) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118207768879239) (lf 783705508455759888) (lf 7748515307749944885286) (lf 118207768879239)) (node (lf 67623924883483) (lf 8855274920576303972398) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 107762944606234) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 9002920913168100835342) (lf 2105585) (lf 2105585))) (node (node (lf 999887088878010510) (lf 8043681219631762702360) (lf 1126008766681940038) (lf 999887088878010510)) (node (lf 1630403) (lf 927843786276061242) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 1157555957527330858) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 1098986069003108372) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 1098960780235997206) (lf 110511187435657)) (node (lf 1053944579064430763) (lf 6715398556030482104350) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827939109294114897932) (lf 1157503178955145228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574799) (lf 1071931485487054856) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 6198808649475800924176) (lf 1126035154961088538) (lf 113810124955783)) (node (lf 16443187381) (lf 7527055302971760164908) (lf 16443187381) (lf 16443187381)) (node (lf 119860996235458) (lf 141298384551956) (lf 119860996235458) (lf 119860996235458)) (node (lf 16712114393) (lf 1071933684510982156) (lf 16712114393) (lf 16712114393))) (node (node (lf 101715094462601) (lf 7822320286348798918672) (lf 8781596026274342125606) (lf 101715094462601)) (node (lf 4094009373) (lf 9298086850338686091310) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 137449758998554) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 82470620020756) (lf 3178765) (lf 3178765))) (node (node (lf 3557105701) (lf 7822131141761518780444) (lf 3557105701) (lf 3557105701)) (node (lf 179225630408775) (lf 9298086866831360507980) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 1157536168196784198) (lf 1827025) (lf 1827025)) (node (lf 3522881) (lf 1071972167417741332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155085) (lf 3441023) (lf 765703198936973338) (lf 1155085)) (node (lf 95119165653132) (lf 819742002056183838) (lf 95119165653132) (lf 95119165653132)) (node (lf 61028197556295) (lf 1157533965281181708) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317645164718) (lf 1098953083654602760) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 82209907429036952849072140) (lf 6862900443329807499280) (lf 9076563786369625047076) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 7600977387255553949740) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206597) (lf 141303753916436) (lf 134705007206597) (lf 134705007206597)) (node (lf 138555311210682) (lf 7231799294908138962958) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1286173) (lf 1134986279391297552) (lf 945849387484594218) (lf 1286173)) (node (lf 4228341807) (lf 1135002772065714222) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867210) (lf 1157559255659610148) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473689) (lf 765702099425329172) (lf 3473689) (lf 3473689))) (node (node (lf 161631833538599) (lf 6862972507520915324956) (lf 161631833538599) (lf 161631833538599)) (node (lf 1646665) (lf 1080977168723214414) (lf 1646665) (lf 1646665)) (node (lf 15705358530) (lf 1157560357721391178) (lf 15705358530) (lf 15705358530)) (node (lf 3195211) (lf 882787994900316182) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 1138823) (lf 3391821) (lf 1098960780235325462) (lf 1138823)) (node (lf 100617059360903) (lf 8043564128240474112028) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039078920) (lf 981902374967394390) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 958501) (lf 1157555960211685458) (lf 958501) (lf 958501))) (node (node (lf 1206988891270283277) (lf 981891930814890000) (lf 91266713174042) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 7896044219945569435678) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300615) (lf 88520082161676) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323012656) (lf 738667307118788620) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059465) (lf 8043492064049366286352) (lf 882795694166409252) (lf 114908697059465)) (node (lf 16577454263) (lf 918828890439909420) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716100) (lf 1157515274254319638) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 882783596853805070) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237069837) (lf 7379400274593406222360) (lf 7453376426261984362564) (lf 51129237069837)) (node (lf 8523341879) (lf 918833288486420532) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 1157518573862993958) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 90167201529876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 7231889371298733047830) (lf 11208351879)) (node (lf 10920724719606218129416) (lf 7527172387765978988572) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1486237360290627659) (lf 17247862817) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081609) (lf 1157562559697469558) (lf 16712081609) (lf 16712081609))) (node (node (lf 112710479093893) (lf 927848737836482614) (lf 107759387836442) (lf 112710479093893)) (node (lf 131403384938639) (lf 9150512888952648220702) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 738678859104550926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 138555110105300) (lf 76973061914636) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 46731190542357) (lf 774698309201002512) (lf 8781596025174830497828) (lf 46731190542357)) (node (lf 8120639513) (lf 7600869301964008489006) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 1157559254720086038) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243729007) (lf 9002758783581515202574) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52231030431771) (lf 7379481339386699038744) (lf 1098986069003436100) (lf 52231030431771)) (node (lf 1564857) (lf 1080963974583681078) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 1157562554328760358) (lf 16980353229) (lf 16980353229)) (node (lf 3424553) (lf 909820588183601172) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110510650499207) (lf 3228023) (lf 8781541974282720559126) (lf 110510650499207)) (node (lf 163831125213227) (lf 6346436652957855711262) (lf 163831125213227) (lf 163831125213227)) (node (lf 8634058123378647646346) (lf 1157532865501102088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389533805) (lf 1071931485487005704) (lf 8389533805) (lf 8389533805))) (node (node (lf 1216014783430770703) (lf 5829855753602429288464) (lf 1098993765584617498) (lf 1216014783430770703)) (node (lf 12550856885) (lf 7896026211044618059816) (lf 12550856885) (lf 12550856885)) (node (lf 14027432137) (lf 1157559254183215118) (lf 14027432137) (lf 14027432137)) (node (lf 136356019618006) (lf 7748398199865981878284) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 963857191877664902) (lf 9150404794865009737744) (lf 9224254833649393369126) (lf 963857191877664902)) (node (lf 12819325099) (lf 8855337970971087274030) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 141300800765978) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 1071934784022609934) (lf 3350935) (lf 3350935))) (node (node (lf 270367) (lf 1080947481909264408) (lf 1098989367538319434) (lf 270367)) (node (lf 1459212463857270853) (lf 981886981804605498) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 1157533969039278148) (lf 14966972575) (lf 14966972575)) (node (lf 3522871) (lf 108858899480596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379454313395251101828) (lf 3309947) (lf 747687700647411738) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 8043564129339985739806) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 88520081489932) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740367253550) (lf 7748398197666958622728) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7600842263877932630150) (lf 7379400270195359711248) (lf 747687705345048612) (lf 7600842263877932630150)) (node (lf 134702859460773) (lf 8855220876281263800364) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 108862456250388) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 747675606019375118) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454280) (lf 7896125277042280857616) (lf 1125991174495895590) (lf 972878685320454280)) (node (lf 12685107373) (lf 9298122879135705120814) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 1157518573728776228) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293455) (lf 91262015455252) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499013) (lf 711654511487467548) (lf 99517413499013) (lf 99517413499013)) (node (lf 113812943986823) (lf 1135019264740130892) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105565) (lf 1157555959406379078) (lf 2105565) (lf 2105565)) (node (lf 3342661) (lf 134148204101652) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9463472261) (lf 3391829) (lf 7305649325995941199894) (lf 9463472261)) (node (lf 1035923583082487942) (lf 8043591149838238384156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 110514274869385) (lf 1135024762298269782) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892551) (lf 141303619682412) (lf 1892551) (lf 1892551))) (node (node (lf 95117487743115) (lf 954870333855924252) (lf 1125991174495322138) (lf 95117487743115)) (node (lf 61026049810447) (lf 9297996769550045495326) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 1098966829160628236) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 945832893064839180) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 711647914417700880) (lf 7453376408669798318116) (lf 936836693155233928)) (node (lf 105015642742935) (lf 9298086849239174463532) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 1157518572789252118) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366109) (lf 1071934784021938190) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 6862900447727854010392) (lf 9002902928456405270596) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 7822338321638029361206) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1157533967026012198) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 1125990074983677972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 8781415873493153955862) (lf 13356032135)) (node (lf 101716168335497) (lf 8043699236229295472668) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 725157614459142152) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549855944) (lf 639585915219591176) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 7526974222789667537028) (lf 927853686511222860) (lf 1126007667169984538) (lf 7526974222789667537028)) (node (lf 1071952929991475342) (lf 8855419026968287068190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436465225) (lf 765700456868823054) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 6272631652368769122316) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 2080579607) (lf 7527055287578597376016) (lf 9224443983734231646244) (lf 2080579607)) (node (lf 16711622839) (lf 8855256906177794457646) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 1157562553255018518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 7453367389375915655182) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798358) (lf 7379517368183718068248) (lf 9002920943954426413126) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 8043699252721969889338) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 1157533967294447658) (lf 8523604059) (lf 8523604059)) (node (lf 3162411) (lf 1098971775351734292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 84122371432581) (lf 3375481) (lf 909809595349286934) (lf 84122371432581)) (node (lf 129204361732267) (lf 6420241643651337650206) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551710789) (lf 945844441561317384) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 7231799291609604079624) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96216999387271) (lf 6862873421732043227152) (lf 134148204101658) (lf 96216999387271)) (node (lf 1523892) (lf 7822320299542938452008) (lf 1523892) (lf 1523892)) (node (lf 14027399313) (lf 88520752545812) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 891789699281633292) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 7822257235954015617040) (lf 7748542329347709157414) (lf 1253401)) (node (lf 1126004373065261226) (lf 9298077843139431333934) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384921) (lf 17247862810) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 738672804676943892) (lf 3514795) (lf 3514795))) (node (node (lf 1319071) (lf 6420178592157042720796) (lf 1126015363751706706) (lf 1319071)) (node (lf 117111747289221) (lf 918844283602698312) (lf 117111747289221) (lf 117111747289221)) (node (lf 761937) (lf 107762944933956) (lf 761937) (lf 761937)) (node (lf 3277117) (lf 1126008766681628692) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 909817289648668698) (lf 9597722763)) (node (lf 59926403915789) (lf 783713205037154334) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 747686058225090572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 7748542312855034740744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 7231889378995314442276) (lf 1187857)) (node (lf 65425170161703) (lf 819749698637578284) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400518164) (lf 141301337702420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1702428837122097210) (lf 909805195020632078) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 3959660571) (lf 8855364976076177129488) (lf 7453367404769078444074) (lf 3959660571)) (node (lf 12685058205) (lf 9298140893534214635566) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157533966891794468) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 115454224056340) (lf 3457297) (lf 3457297))) (node (node (lf 98967590576260) (lf 8043537106642709839900) (lf 98967590576260) (lf 98967590576260)) (node (lf 127007486173319) (lf 9298122896727891165262) (lf 127007486173319) (lf 127007486173319)) (node (lf 1777825) (lf 1157562556476244038) (lf 1777825) (lf 1777825)) (node (lf 3260743) (lf 1108016358136594452) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 13221601413) (lf 3318163) (lf 8781388851895389683734) (lf 13221601413)) (node (lf 26940786663461) (lf 7527109337371195686940) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1135026961321525338) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 1099009161767583854) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 981891931754414110) (lf 93465736462362) (lf 112711552835723)) (node (lf 105015105904807) (lf 8043681222930297585694) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 1125988426924900364) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131093) (lf 6051207673089068548108) (lf 8121131093) (lf 8121131093))) (node (node (lf 679957) (lf 6420241635954756255760) (lf 9002902910864219226148) (lf 679957)) (node (lf 9076653869361651826838) (lf 9298122878036193493036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 909815645481811990) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672121417788) (lf 7305649321597894688782) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 9002920942854914785348) (lf 990895282853224588)) (node (lf 12819292319) (lf 9150512902146787754038) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1157540564095877158) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 909818389160312852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 7748515298953851863062) (lf 40133852274697)) (node (lf 12416524453) (lf 927827293601644572) (lf 12416524453) (lf 12416524453)) (node (lf 120410282221707) (lf 725162012505718792) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549610152) (lf 74768535683080) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7527046286980976582788) (lf 963883583041880142) (lf 1098987168514752538) (lf 7527046286980976582788)) (node (lf 3288719401) (lf 1080950780444147742) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 1157533965415399438) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 9002749775282748817420) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 8855220860888101011472) (lf 765703203366191142) (lf 47832447049751)) (node (lf 12416524441) (lf 7600896323561772761134) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 141298384551962) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 891790798793261070) (lf 1056881) (lf 1056881))) (node (node (lf 122606218043535) (lf 8043618169236979400728) (lf 9224317901636362715206) (lf 122606218043535)) (node (lf 2105505) (lf 8043708259921224646714) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 1157540564364312618) (lf 8523604047) (lf 8523604047)) (node (lf 3309867) (lf 945863679390810132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187370117) (lf 3473785) (lf 945838392368316438) (lf 110511187370117)) (node (lf 129205167055019) (lf 8043555122140730982430) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 1157559253780561928) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 891787497707880456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 8043465042451602014224) (lf 1108016358136594458) (lf 113810124955787)) (node (lf 11363716799950966136868) (lf 1080956278002286632) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 90170758299668) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130805) (lf 9002956940865608237068) (lf 16712130805) (lf 16712130805))) (node (node (lf 84628054252200188107210772) (lf 837748703984304144) (lf 9076707902657212792870) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 8043708253324154880046) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 141303619682330) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 891795194289242132) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 7379409283991684235292) (lf 1108019656671527020) (lf 1351717)) (node (lf 954875284410613892) (lf 1135017065716875336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 106390194915959185433296928) (lf 1157559257807093828) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440961) (lf 1098989367538040852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 1098968476816801818) (lf 13624270987)) (node (lf 103915460010125) (lf 7896026205547059920926) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 882794047046451212) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1080995317913796814) (lf 9002956938666584981512) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175837705) (lf 6420178585559972954128) (lf 765702103854563364) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 9297996777246626889772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 141303216979988) (lf 134705007206611) (lf 134705007206611)) (node (lf 138004481663163) (lf 1098956382188765198) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6107160603) (lf 9298140877041540218896) (lf 9002893906963499352106) (lf 6107160603)) (node (lf 16980091037) (lf 1080959576537169966) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 1157540563961659428) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375385) (lf 135247849275412) (lf 3375385) (lf 3375385))) (node (node (lf 1324087980348211239) (lf 8043555121041219354652) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486430125394151096454) (lf 9298140911126400680014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 1157555959674814538) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 738672804676976662) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 10134560903) (lf 3473761) (lf 7231871356900223533078) (lf 10134560903)) (node (lf 31338833174537) (lf 8043618171436002656284) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399305) (lf 141296371245064) (lf 14027399305) (lf 14027399305)) (node (lf 16175128777) (lf 1157562559160598638) (lf 16175128777) (lf 16175128777))) (node (node (lf 95118293082253) (lf 981891932693938220) (lf 1125993373518610458) (lf 95118293082253)) (node (lf 131404458746027) (lf 918821193858514974) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 725162012908371982) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028053) (lf 765688905285713932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1234031379621265428) (lf 7600833256674315042832) (lf 9002920925262728740900) (lf 1234031379621265428)) (node (lf 3825639449) (lf 981879285223211052) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 88520753250326) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606975676) (lf 7231871352502177021966) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 34636696870935) (lf 6420241640352802766872) (lf 9002956971651933814852) (lf 34636696870935)) (node (lf 516145) (lf 8855401025763917086774) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 1157555957258895398) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 1098969576328445972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885655154697) (lf 3482023) (lf 9076680872263355498518) (lf 1188989885655154697)) (node (lf 32438747504683) (lf 9298140883638609985564) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509461643) (lf 747686057956655112) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 891787497707831304) (lf 16846250187) (lf 16846250187))) (node (node (lf 43433863553039) (lf 1117009268907638868) (lf 111057922768922) (lf 43433863553039)) (node (lf 7583703085) (lf 7600842277067709333544) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 88520216379406) (lf 14027448525) (lf 14027448525)) (node (lf 1684412239320891446) (lf 747674511205515276) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 118209782161559) (lf 6862999522521609830416) (lf 882796793678037030) (lf 118209782161559)) (node (lf 11585104751533025091626) (lf 9150422825756193669166) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901717) (lf 141300398063642) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 945833994321805326) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609750) (lf 918817895323631640) (lf 9003083073541012045894) (lf 999903581619609750)) (node (lf 1663171) (lf 8043735281518988918842) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 1157559256062263338) (lf 14967070927) (lf 14967070927)) (node (lf 3391797) (lf 1107993268392067092) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261177481) (lf 3195259) (lf 9003083047152732979222) (lf 110512261177481)) (node (lf 1053937981860438154) (lf 6862972508620426952734) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724082885) (lf 88520081440780) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 1098953083653931016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198697607) (lf 6346382602065745772560) (lf 7231871364596804927524) (lf 113811198697607)) (node (lf 12685058213) (lf 7600842279266732589100) (lf 12685058213) (lf 12685058213)) (node (lf 119861130453186) (lf 93469293232148) (lf 119861130453186) (lf 119861130453186)) (node (lf 16712114361) (lf 1098955282677858316) (lf 16712114361) (lf 16712114361))) (node (node (lf 119307280507017) (lf 7896107262643771342864) (lf 9002956955159259398182) (lf 119307280507017)) (node (lf 8389107757) (lf 927837189206294574) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 141304022384666) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 1071939182068416532) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447624741) (lf 8043492070646436053020) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 8855419052257054507084) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 945864784204152902) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 1098993765584617492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 882796790993436698) (lf 24740957921293)) (node (lf 103365704237196) (lf 7379535385880762466334) (lf 103365704237196) (lf 103365704237196)) (node (lf 43435743043599) (lf 909815644810723340) (lf 43435743043599) (lf 43435743043599)) (node (lf 1076488969238724782) (lf 6051171644292049518604) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 82209907429036952849072136) (lf 7379409277394614468624) (lf 9224137738959569895460) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 8043699245025388494892) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 137449758998548) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135045110511911098) (lf 675618016679084046) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 15944730714125) (lf 5829873772398985314328) (lf 8781596028473365381162) (lf 15944730714125)) (node (lf 4228341791) (lf 819754096684089396) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 1157560355171254308) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490073) (lf 882795691481792532) (lf 3490073) (lf 3490073))) (node (node (lf 100617059377319) (lf 7379481341585722294300) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1117005965742243918) (lf 40136939708425) (lf 40136939708425)) (node (lf 958573) (lf 1157562556744679498) (lf 958573) (lf 958573)) (node (lf 3244363) (lf 891795194289274902) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p40454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10bc2a883d698f331dc63c83b8a60b0f242d0846ea60716642cd83d699b3336466b83b89327264c05d89a8a6031f541d152f789824bdc2fa52ff885e11ca549ca93017e02f45304a93952602ec5a252fd8c22084a97dc3bb07a94b9e97383a2a5934b2436452f987760f5a97bc40b09494bd61de83e700194bce25284ab0c7619e2978c75110494bbe3a58852a5db07442d492eb8156065a974c86f101d20863a788210bad202e1af87bd8b26195c138845d0f7a208c40552e78fa621e643d8878a25344a42b19122a5cb0d2418182d0a5c70db40f092e198da31ac1dc52df86da078413c4d819b02360c1dc47c183a64b342f683b88f0f064416c878710aa1f0296ec6410bf94b6e30e85fca5b3336c66e83b8a5af36146c383b8a5ab18442fe52d39f5617fc7d752d1889610a2670ccdf19c20ee2919c4292466091a967c30307714b360e981648377073c1c981ba8ec71d8c43087fca5970eec2fe52c98bf2186c30c80310019219e40b8866a58f031c962c7650fd94b0e8f287fca58318542fe52bf8c8617f295ec63d0bf94aee31e92b4a573031c3cd876590921d9295bc3bf0c86112295ac6130bf94ace32092b28f9321ec3e452b3869a098a958c6390bf91d0e3b287430f3607e21f9c3bd07e54abe4378784a55b1cdc34392ab874620f441f87d8a55321bc41c48639092218a953c3bb081a0fca952c07104ea02b2951ce8705c63a4a413c85d104d4a86919842aa53f1ec4122529da446091294dd223250d4a6639e87391802197c5fd529785160a4c65852958e7a1ce45be8b770c9a2d42949c3ab0c76190c15652918be2179c00f800d00264a3e0078476a51b0ec400c801705014a262f883b7014604320fbc1f10e7a1ce42f385df075607dc31c86f90df60d3494486770cf20aac24c92450af949c693883dca517205c3f852898c1607da943c28904914a1600e80e4a4ab01bc92a528384921d1e3a387b8a50310b49198248a4ff48ec1ee527d8e8e1e8293dc7a107c249e63a387f2a4ef21843b152758a4600b40a652738e7a1cec317863107fa08541ee81f924e31fc440b879ea4df182c31751efa3de0f72936c7eb0e821ff421652638c1617f2906c73d1b93182c33b47ff90921ffa0fbc73903ee1be46e4920d24c549ae1df801708ca0f5a931cd4b022a33ba906d263249204749068d4ea4d3359c3018db8a4cf0ec4039801708ca09ec05a5265823a354a931d263023a355a931c5ff24c304746a7525f902e203292ec40d0c5d496e1458244a4b30a4c0fe52579c3611f46f55255802e00326e4c1f70e721bec2bc834d1b91494e0948cf8a4a31cf439d85f10bda183c2108636a49f17b42f380190a0d4936006825103dd488630784a28f2721743c9475d90ba1d7290bc047021d372619d855903e20ec41d582ad1b9236f46fb92171c1a4884925827aa457040c00e806f01cd48862f383b70762488412387b70e8a200c2158455089e47d46468dd50512005c662806f032a02d2910c5e7076e0ec41358269191a35ec00a81eb042a065405a806f198a0a24910922aa42f37dc225842b10061d143db8e0d242e492e9249234a473183470d4dc9a48a0cec2ac8dc8a4531ae45bd4bff8d6e2ffa900c5ff1bd137e62ff8df89b9348a4924860f1b9147c603791f09b93480491c91dd1b921edc23e9246a4931cec39c82e30d5148a69149239a47236e2923d20f085948a66e491dd0f6e1d14401828b076209ec0f883ab055a10ac216847d23ea183c6f151f58e7a1ce491491f4a48b0f042fe52338f6e483e40b8802a3e300a40064b2f858e1b220fbc7390c7e19048f886fd241e179c2ef857d0ab207c41d582ad0bf617dc39e873b246636e4706828b165e10b43fe87410f3207dc1684b2f83e21cf41da83ab08f2120423e8cc11bc600a491b83fb1c22148c690831705e22cbc32e8b32a467179c2ef857d246648e691c92438bfe36fa920c47d247f10b491ec3e12477481c3fe52398e761ce435384f90c0236aa919d20f0bce177c2be81f107560ab439d8739246617fc70c86a709f218046ea52378e76148436352358bfe3862919c5590bee0a2c91587410f32482639e873b241148c61328244a45f08540fc5209a41207e2916c05702cd07de175920903ed48ae3d887fd048a10ac914c73d0e72194432b8b74a41f179c2ef857d1b9337cc39d87390bfe37e435384f90c0237228facae90c9a2b9a8f8c641067617dc39d873d241e47c48fa92092449489e2ff8e20a3eb47d470c522585164774911c7b124431d043cc81f8a40348046f451f1a3e236fa909c0250019483e39d920f0e721aa41719212a43f09bc22a921d82fe023290dc06f243300740065217a3ba091c1348d7aa427484c08a8cf2a42b01bc006521383e248462fb873d0e760ed430086031ad618bc318841d0475483e39d87391a9e17fc6ab86a905c648363018d32a417479c1245209842a18c2903c8610fd51ece42487b2a40b47a4124520383fa1d0c3cd52018bfe378a8ffc73b0e722c9c5ad869516b947f6135845515fd47ee5fc865f17e547e6363830d0a5947de29184dea3eb17fc70651f38ca2195c60851f18bfe36e28f7c3fd0c5d47b614591eba3ba47a60fe91e78f6247964308798a3c711f41f051e19a460a2c68751df8e7a0a6c33c51dd851609228edc61b0d91) (ReplayFast.packedGroup 6 0x2e9c22e8b8d0be2179c1da83b10b1e2e4c23b807d0e82383c3278aef014602ac4a48a15269a0c9419087e31591163e32683c51ba1117639d8ba90e7a2e9c39c8bab0b1e2e4c326845d0e7d1a0e3308e0c88bb1e5c1e1873d174e163c5c984b50e722eac32685930e762ea439783b507621a0c03e845d100e20243a4874d107221cc34483a1057e0b0c38c8aef15921a3c34a87e396fe078417446838b1e2e4c34180330be20edc088934912911e5e34180330bda17c421087970e7a2e9c39c8bab0b1e2e4c32685e7076e0ed4679816709fe26cc0a88d210fc3148c0a547978e7a2e9c39c8bab0b1e2e4c32686830066177c1db83b507620eac014802d07d2070c3e08d21174a29f409989b28b1f1a0c019873d0e76163c3cb83c926711e5e39e8ba70b1e2b2434180330e722eac2f683b7076a1e5c327933d15dd1e5e39c8bab0e762ea439fcb9b0d261d04707458f8b1e4d3c707873f0e831cec39c86a68e7f163c312821508961a0c01983fd115217c42f685e7076e0ed427083c92612374423683c70fc21f8c39f87410f2e1d5c5cc8cf302ce13fc4d981510bfa3484218932297331a0c1fe8029005e0f9c0208cc11b362e6405f81f4a69f1cec5d48739175617b42f3868f0d262e6c99dc3c90a0d163e34180330e7a2e9c39c8bab0be217b42f3864f26b22bbc99b89490b1e11dc03e80ab142a4d345cd933b26aa4baa99dc68300661cec5d485ed076e0ed42a3933aa5d71ce45d583610b2e1cf45d384bd058a073439d8ba90e5e0edc975534d8e722eac1b085970e7a2e9c25e82c5039a1cec5d4872f076e1a4c29f92eb8daa214442987490e961e143b6881d031e03f42eb81a501724c5453e458f8e7a2e9c39c8bab0c9e2bbc9ac868300661cec5d4872f0bda179c1db83b507620f0c1e48b9b0d2614fc2c786d510a21d2440784ef02ce26cc09392eaa6931cf45d3873917561934644808126422852341c73b17521cf45d38739175622a42f885ed0bce0edc1da86830c9e19345778b9326b24d4c9a7846d08ee01cc03e80a30156252450a81cd058a165c1b093490ed61d243c2818f03224d342a389b326a24a440b153598e762ea42f683b7076a0c9c9ad933aa6a71cec5d48b9b0e722eac34993530d4e315a9a9c73b17522e6c29f873917561a4c39786d510a61d2c3b6873d174e1a0c3268b930c9e2bbc2f885e726a64d2420e8476a69301f40518949039a4d22341c73b17521cf45d3873917561cbc6288417083a4d4c341883b0e96214c9ad935917361a4c29f86d4a6b31cec5d48c5126b6105c20e873d174e4d4c341883b0e961e9c6e893590a8e26cc0308ac90c12089a9adc325064e2b2403089b2a6b3314420b841d0e7a2e9c9a9868310761d2c429873b17521cbc2f685e726af1b549aac68f0a0d1a0e39e8ba70e5e17c42f385df0d121a0c25a84b1097a196c5c98b99129211dc08184aaa6a70b0c1628ac900be25229a8c5ed076e0ed40b3534f8e7a2e9c39c8bab07922e4c326841d18a14d3639d8ba90e7a2e9c39c8bab0e5e17c42f685e7076e0ec428381950d1e285436a934102fe214c327864d0e962bbc5c9876d08ee028c4a4934b858a4d2625e8100a68f159c6f85345858a12f4344534386b61c62975d2eb14294d061b085970daa1c64428933f90de21b299ed337129200d499dc16713654cde2f883b7266d4ce69288630a66f028c08847e5902e1f9299ac6250bf94cce3a8878080b30164006533183c218c2997c1730dd2357a995c2e9059919f66dc8c8904ce35e233dc67d0bee19ea994c3b10bce0edc0cc8a15192233e40bf8d56a64f17b41db83b502c6007c0b353218bce0edc1d88198a4c336e4706828b1b3548de6f7847d1c3d1d166f98e0d26421d149308e02971f1cec30986c68e8b1cf43a280010c1619f45c78d9b054e330423f8de3264634840898cf2971f000439e873b0e7217c42f683b5075607c4318862f00b208ec00c801503ca37442108cf319121aa491b932308a2383c9278e11062e348427582f1171d49e6020885d8f2e1d5642e87548e8b0f0439e83ab0e8a17dc30986170c2a19ec70882ab1b3626c40fb932a9363378c6cd83b507620eac012801d019e348462887c113611d161e0873d0e760ed41d883ab0cee19f431c93291a424c9c9968de308fe3304013801d019e366c62887c11362384436386c90a120bac0fe879f0e8a1fc41ef83fd07fe0f4c6e849b18bda177c1da83ab0d6214441788533062e26c40fe8945006e1e863d0927907bd4cb61d5802f00520aaa993c73d0cee19f431c93291a420f042ef83b7075600349938cc1038636e470a85e70bbe0ec41d58d4f069e16042b3833d033a2a22995c00d264f36e470a85e70bbe0edc1d883ab264d4ca66dc8e150782179c2ef83b707620eac992800d2646378c23f8cc1264f01bc0648c8904fe065c6a7834f0b02159c19e8a1f12a601fc57a5325875600ac01282aaa647148c98c53218e7a37cc706863d0cee19ec30a82a1263f378c23f8cc0a63b0e4c0e0531b83c208ea98cc3bd07f54c262639308a5e7177c97953178982003497a83bb08414c561d585df03814c4e0e88194a623175c395887910314c3e42986d2a61b07441b4838f07714c2e05f80bd13194c261e48420a60f1544280529b85124a6a97bc3bb098216fc98192f70bea)) (q (ReplayFast.packedGroup 6 0x2f8c39c8be70c8e0a546bc8099116606a43048dd10ea310741e947118e7a1cec30882330c6106a60d4827101320a5445985e7076e0ec400689b30f490d6e0a88cf283531d441ad802b004e06a21adcc51052a35e41da835a83531cf45f185f1076e043c4b482c50e5e12f4344883d0e9a207c3ec883b0e96214c6608c270e762f9439c8be70bbe0ed41d883ab1a421f040e189bf153e151c19381ab03521b542eb871107451d462ef83b70756007c00e8d211982070c54f819d1a9d09c604c82950e7a2f8c39c8be707620a04583827112d205f49908a3086b708ec6cd821b15a109c614a873d17c61ce45f383b105022c1c327867d013222cc2f883b70222043403a921881330a5439c8be70e7a2f8c39d85e7076e0ec404c827105022c1c3278c8918a20664518807f12d20b5e02880530c6d09c604c82950e762f9439c8be70e7a2f8c39785ed076e0ed403e800f1736314460f81670c9e26fc5838547064e026c36a896910b60b1425e8101049f1d443b94099852a1cec5f2873917ce1cf45f1872f0bda0edc1da83b100660d6c0b389bf0a8e0c9c1278969013602645838a310c9e33cc9a081250d1e2e62127c73b17ca0edc1da80330bda0d6c0b389bf064e151c0e5801700fa0a5416b8ad10476184439c8be70e7a2f8c16284bd04e22c1c0528a3106c2093c5c3873f0d2a049467c424f87620a5413d88b30e762f9439783b505d21a3c36a85fd10a6093c129874b16a22ed43eb837d074509c6397864f04e218246e8435b80660a5439c8be70e7a2f8c2f885e7076e0ec41408111160e25a43278c8900fe2ea216bc0330be217b41db83b505ae0444975896885af1cec10a80330e7a005c99c4295852a005416b81eb05ae0a5439d873917ce1cf45f183ab04ea2e9c318860b055a2d44323926085af0a5403e81d70e762f9439c8be70e7a2f8c3978787179e150c25c8271160e07845c3869506b60c8436a82d710a109c615f864f06be09c434492a90f751e1e14a807d03ae1ce45f3873d17c61e1c019805f12d2073416284bd02021dac3a487bb267a2e1c0f08b070c9e0d7c138533d8f0e01844df873b17ca1ce45f3869526791e1e14a80150e762f9439c8be70bce0edc1d887870d2a2e1c0f087a5832a17c41db80b7016a01bc0874787852a005403e81d70e762f9439c8be70be217b41db83b5269225a4087806f269a28c405a859706c207845c383210f0e04943d2478783921e1a9a6c3b70bce0ec40ca5349852a00542f383b7076203bc9a481e1032a02da9a4c5ed076e0ed45c387a5267b1cec5f283210e722f9c1ad81d70a8e4cf416bc7490f7e0b5a99ec73b17ca0c84994c72f10a21b528efc63d23bd2e962f883b700be044214ac5e7076e0ec414a8ba51753066451842958e762f9439c8be70d221cf439d86310c162f9456883250c6e2e9c0eb873917ce0ec42f383b7033228c41b08597039217b41da8ba912d20a5401992eb806a1e960b389be852b1cf45f184bd05861ce45f3872f0756089c3d287a70e921d2c436876d0fae20ec38c80ff07461a1c05c829505664a525d4c73d17c60b0c39d8be50e5e17c41db81110066017411389bf0f52151c3a688570da92e965d28b870e722f9c39e8be30be20edc0f081e504722c1c088817d12d12e9e39e873b0c2208b43184ba58e762f9439c8be70d2a2e949248e0e974b1ce45f3873d0c8e2f8a5cdc73b17ca1ce45f383b507621a3c34a8b9985d22e1a5c9c78510de1de25c6c74d10792dfe1da83b10d1e0ba2564c3b11592079c577c00f05012b262f883b7076200344d981e100ce023c086807504fd26ce1d8828100e209ea0bec17d04ca193c03f80b71911252639e873b0c62018431748a98e7a1cec6be82390c6d202639d845c8f2f1b542038857107e1fda39fc73b0e721aa222ec60d0d9102ae39e873b0e721cbc2f685e717562e9c5d4845d171a12e42a180ab0f2e1cfc57782bf0c9e1a2441d874b0fea2024454840690132b2403e8809136611745c685f1076e00cc01b811112912b2639e8ba708ba2e3425c873b17521ce45d5873f15de193c39782bf0d1220e43a487bb0f2e383c34a8b7f06be0ed41d8827114fb075c174473f8f2e1cec5d4845d0e722eac1da83b10e7e1a545bf82e9142b1cf439d81e10c6d22a61e185068e7f1cec5d4880913660c9c3cb873d174e11745c6854309721ce45d5872f0be2179c70786d50c9a215c5c9874d0fee22a4203873f078611da454c809136611745c68033006e4cdc4a4480990121e5c055845d115217b42f383b10a0e4a342c782d107a6025c128827e90131e5c055873d174e1cec5d48739175617b42f383b7076a0ec4577864f1c1e1a545bf850705d2059c00987e3847207aa3cbc73d174e11745c684b90e722eac39785e7076e0ec4347879715de0afc327835f0d1220e43a4886d0e32165c0ca8a148f2f1cec39c873d08ba18bc35486110c6e1a3c45483b507624c6c0f0803304f60a04038800f0e7e163c4d9473f80fa1cf45d3873b175211745c6854309721cbc19386d510a61d2c39f81cb0eda285404f8949058a040239fc07d0e7a2e9c39d8ba908ba2e342a1873917561cbc9a092eb0c9a25240518b928b1f4c9c00640ab8e762ea422e8739175622a45cd869301560f5400b8741265102ae39c8bab0e762ea45cd86930e7a) (q (ReplayFast.packedGroup 6 0x2f2c09282c717110d7e39d873d0be20edc0878047008a18da07dc73d0e760eac4bd936701f600cc00e801f004600840268bd509760d7c5bb926f05650d7e39e85df07560edc0e18ab70e76306466389c7064e151c0e5807d0e5e0ae405d810119421db49b0874b0d624c3a0d4c73d0be24bcc33d40fb8e7a25ec66389c725ea03ec5ea803703520d7c241c73d0e7649ba1afcc3118961cf42f885df095631542428bfc83531cf439d8025004e30e49b0860d0c5d03ee9b381a90e7a25ec66389c70bce0edc1da83b1090602e4012802701f62ff425987d916ee036c55b835f057a2c8498d8b89024a4d921afc73b0e7a306466389c7064e151c0e5807d0e5e0ed41d580fd0eda0d7c3a583850e991f6639d873d1832331c4e383270a8e072c03e872f076a0eac15c80fd0eda0d7c3a583830e9b214c05586d30d620c5a07dc483004e02e49b3873d198e271c4bd92f503521cec60c83270a8e072c03e873918361cbc2f680dd01be2adc5bb838905720d7c07e80fb0b9612dc0a8809903664c243c68c030ea61a4c42786d486bf1cec39e8c19064e151c0e5873918361cbc1da876d0ede1d2c3a688530fb21b541d1869506be2e2498d8b2089071cf466389c712f64d9c97a85ed0be2108431280070002177c1da83ab26a6120c25292f308ca080415580b104ea08ea241d3670e7a25ec39d8c19198e271c2a381cb00fa1ce460d872f17fa4da45bb867b017e0ae46628cb701fa120c23e876f19761d34232881f0132164c2eb53698e7a0eac10082ab05664d6e31e8676a5eb001c000873d0e76177c1db83ab005a00a40e18ab70c1e4d6c3178c0d25ea04cc5fe80bd19414d9e39e897b000e000466389c7039601f456b803505824d9c3dd93690e961db408080fb096602e45fe92f526a54da616080350e761cf460c83270a8e072c397877b0f4e214c0ac812d26d2089436981f10d624d829b4c00700021cf42ef83b707564bd40148bfd1862070c05e8ab6a6cf1cf44bd8ad70582331c4e380350e7630641938547039601f4397801d003e008c010936902021db43a5877b10a64d9c0ac53698e7a1cec2f885df09662ff425582d98c1618c20d4c73d12f6001c000873b1832331c4e383270a8e072c39781a905b212dc25984bb01322ff45ea92f526d62b5c01a815b186a1dfc00f802126d14dae000873d000e4bd439c8c1b0e7630642f6804d2612300c34986a719f106a639d873d1832331c4e383270a8e072c39782b905820af45bb8ad7164208040d4815b186a1dfc00f802326d31d3c668885926cf4d8435886d285b31cf44bd800700021cec60c8cc7138e0c9c2a3807d0e72306c2f685e7076a4d8c0198037006a2f5456b9369047606a405882d90d1e1a4c99d8c0285b3492467c41a980660ed439e803515ae4da411d81d70e76306419385470e72306c397936726362e2434a81a905b14da639e85df076e0eac013802b040232740e18b7701762ada9b3c7390e7a306c2f383b707620d849b2c19514854d8e0e5815b02021dec42a876ca6c31cf42f685df076a0eac2998317181a04d4055535f8ace304a9adc73d0be20edc1f6802307d22ff40878bd512f600dc05e8c30a6b30fa431753538e7a17c41db810f12f617b42ef84b3097612dc5fe8bd5013212942328420998f4c9c9a79349025a01f439e88c10e761ce41db800d00e201bc039934d262a290c55b9353198e4d64055813f181a16d49ad816b17960b1c354535d851e367a9adc7390e7a306c1b0859703921cbc1d883ab031e1e0c3c587530e9e1e3443a81af0e2a0dfc371834f17954d6639c873d18360d842cb81c90e5e179c2ef838526b2063c3c1878b0ea61d3c3c68875035e1c542d886e30b02304a9acc3850e761cf460c831d0e72306c1b085970e5e179c2ef816d1826160437181f70e2a0bcc435935590f61f0a663c7390e7a306c1b08597076e4c5455b812d0e76306439785e70bbe355c663816d0346304c2c086e303ee1c546d0886b06121d4c05587c3063a0bca9a9c73d076e4c5455b87391836230439d8c190bda179c2ef868f0d261a546018b890a024d4c0a684df06120b1c2c08bcb03ee05ac69b53538e7a0edc98a8ab70be2177c26b8523182612940b68bfd194a351c23f8d42a69f17b41db83b5001e059a9a4c3b7076a17b40b153438e7a17c42f383b7076211bc21b80770866304c0868197262a2ff44bd8a43156e02f40b68ca4a67b2164975c8230efd4aa615d8688a4a7363c6d7828b1bcd388662b83ff1bad380e03b8c269bb31cf430b82a70cf1349e2cb85d6984f009c006419186c2064260fc69526852f8e5f1862e97cb368469383b507560c5c71082f101552f8e0268630979f1dec42a881c976b1d343b74ba990f61e3234bc7391c1e1cec60e869718092e6e0ad8b93032121164308844936726cc3d24b5196a237425ccc08f001925a66f18e030a1638423d2c73d0e721e944b48c1a970f01e413f4b518c1235e2583c11112f52b4639e873918361e944d9c9b300192a7e6ec844f1bf928c639d8739183a1adc60749bf8bae1b54977881c92d3194459148b396fa198460047a58e7a1e923dfc3b507620eac010802b0f811eee39e873b0c6d1e96326865716411e1e39e873b0be217b41da823b0842184431742958d2a494a0d4c6d50f7e21bc42840998e7a) (ReplayFast.packedGroup 6 0x165c39d8c190e5e307c38c8b7f17110e2607a80cd0e7a0ec404c828116421e9415ec085191103d615e80f5002203cc3a4880f0e721cf460d8597019a230439d8c190be217b42f383b7076a0ec41c4847708e60f0c1e48c030d2614fc2778127138e058c0309291170e07aa1c4c2bd01ea004404c837b071203d404c80110e7a033446083b507620eac6328c791912007c22787a5190209fc25bc07900190dee066873d118217c41db83b1010202141bd438981ea107415e437b92f62c84086804704fe01d4006431d8f4a026215ec0f504721eea07ac73d01e61d240d98c030f0a0af407a873d076e0ed42f68167138e04945c485f1019a04444bd8bd50f7604f40f0807f16410af639e85f1076e0334088897b0e72306c2cb81c90bce0644040827108ee0f245ea873d0be20edc066811112f617b41da8167186a00dc4e341b38e7a17c41db80cd022225ec40787850e72306c2cb81c90e7630642f386930a7e04e40c884ef01020f0c23b827082731cf42f683b7076a049c09c413d8e7a17c41db80cd022225ec2f683b5185a00dc09cc167138d03d65d3873d0be20edc066811112f603cc3a488070f0a1ce460d83610b2e07242f385df01ea0f0c1e48099010212dc0c78c7108b607dc2118c990b024d7a07ac5ed0bce492428340f38e721cf460d83610392033439d8c190e5e17c42f685e7076e1de442880f3171203d44e38547064e05640ab8033024e0444601897b006a00dc56b8bd50272075c0f08b2100fe4d5c15e83c30792026425b87bc82731cbc1da83b1063903d62f683b7076a058c066873b0e7a17c41db80f512f6044402d805d0c6d03d639d873d183203d460680f3171204f409c832503662b5a09cc73d01e62e2407a8c0d0faa072439c873d18360d8439788510e76306429d813d0746206c2f683b7076a0ec40b381b30272004418ec2e90d1e1b5209cd327076e0ed42f6816701de1cf44608067001a1cec39e8c190a761ce460d85970392033439785f10bbe04e455b85b50712175c5bb84b7096609c45fe934301b210cc20784a482731cf42ef83b7027202ac1bd838317962ddc06a931c83670edc1da85ed02ce00cc39d873d183214ec40d876b0e72306c2cb81c90e5e01845ea84bb0bae03fc2da80b9262a2ada09ec0cd0e7a23042f683b7076a0b0415e82b915ae2c845bb92df049a059c02a858e81eb1cf43ea873918360d840e4873b18321cbc09d813f027a2adc055831d070a0e8c39e80f317121cec2f683b7076a059c07a81b312f6016c31b41b3819a1cf446082c1057a0ae456b8b2116ee015496f824d001903d639e805d00c225ec1608ad681e71f543c787790e721cf460d83610392033439d8c190e5e17c41db832101f6271c56885c90a76150c6068bd5269204ec09f8ab701560e141d181b3017204344bd80f50e7a17b41da839f058203cc56b81b300c22adc09d92cc81eb1cf439d8c1915a2150c5ea853b181a17243bc80fb138e0c843ea878f0e72306c1b081c9019a1cbc632813b027e2adc0558385074606cc16080f515ae01846164ad18e7a1cec60c83210e72306c34a93288fc31cbc36a40fb864207242a3812502ad033639c873d18361cec60c807d198e271c0e58547064e03ec5c480cd269a4bd2179c1cb0b2e04940c840cd8e7a331c4e387e1156e03ec5c482f3019a23042f383b7076200340379365024a33540ce8c9c8f531cec30d830b0d9103ee07d83b507622e9c17480fb0c222e9c39d873d0e721a3c35387110c5e1ea41e4873d05e6033446085f10bce0edc1d8800d24aa01c4087819504f602da3d4c0fb174e0bcc066873b0e7a306466389c7064e151c39c8c1b11821cbc2f885e7076e0ec40068073032a290c9a08ad108da0262110c2210efa20fc3d4484f83962e6a3e1c73b0e7213e4353475390aa1dea179c73b0e7a306466389c7002a005c14a868f064e151c39793390daa214c3a587d7109e1d4c3e1873f0fc22adc07d81f126a602ac098838505e50a5639c873d18361cec60c85ed0bce0ed41d882948fc31d34066873d1182003400b8015198e271c39c8c1b0e7630642f685e7076a0ec414a873f24921a3c066873b0e7a306466389c7064e151c39c872f0bda179c2ef83b70756003c00b93390daa1a9c3c3885309fe1d2c3eb93530fc206fa9a9c0fb0e761cf460c8cc7138e0c9c0e5873918361cbc16381ff17962ddc1ab837d07460ae415a897b01362c8299cc017001e1cf439d9338a61f38846f452f59486165c09281911726055a61cc7d707451d361db806f262903ee066873d118230e4006873d076e0eac038806f0e9a0aac98a8b77156e02ec4bd8091011e02643d28db901f6366a68cc3b507620ba261cc73d0e7617c42f683b5002a003c00b823b0f7610843ecc60f0c610a5628382e918060a545c4474d8e721cf460d85e70bbe0ec41d5807100de01cc65681f7069e16046668bcb0dd2304a07dc73d075602e414482ab16ed033639e88c1000e03ec1af8029004a009c06780d116ee2ff433d80cd1a2a342c69191e108fa3464321825f01461112066c73d01f6331c4e3835f019a2adc0688bfd0b72033c5bb83890052009c01280b90e7630641938547039601f439c8c1b0e5e179c1db83b126c204c435880ab0da6213c42887530e921e343c281b1032a290c2cb816b0322)))) (q (q (ReplayFast.packedGroup 6 0xec41db81970be221b4321847301321e2c3d28d4f0faa38546f985671481249e39c86410df523c621c85e70bbe1604460c64310db0ef430785fc9073182497044399072179c1d883b7032e10e41de873b0e7217c42ef924904f221b437d85f70c7e1a9c2be847309ae12bc1fc800d10e3014c088486d8762492413c85e7076e065c2ef857f10da02642da87a50faa27ea436c5f10bce1f0c23b48398bce0ec41db819708720ef42f685df075621b4924827910e220e45e38a2515f205b42da8a91037e1d043a5800d079e13fa41cc3b1249209e42f383b7032e10e41de85f11182290458f87bb0b6a4c5441c800d0e820f3c23748c1876209e439c83b5075605cc52289fb0dd2370c64c82671b0121c61d882790e7231a469d8d5f1a66099c5918b1f0dd22be2436c7390df920e61de873b0e7217c42f38493088611242fb83f70d4e203e1e484768e970ef48fb4439876210e403a87790e951f860bc8d5e8e9710e42f383b1076e065c3a585f700ea01dc1de85f10bce0edc2398099095e1e9408880cb1be632241fb8451081e37423a5c07700ea179c1d883b7032e17c42398099095e1e943ea80cb0192282c066874b1c1a198451b44398bce0ec41db81970be20eac086878b0fc201e42578437086610e43a582b1101e20462f383b1076e065c06687391022291432789fa90230edc98a85f1021a033439c88110c9e25f45be8c0100fe02fc62e4811819a2c445758a5b163e19840b68d52901f0eac15885f1076e04346dc8c8919823834147893d141601fc57544af81321e9425747e18be20edc08685e70762065c239837b81321e943ea8c8906f623c23eacd4f191205fc679474990da1d2441c86888f830c943ded2ab0d111eee0b9816b15691e2e39e873b0c1e18c43c281e10e7d1e161d882808ef3492413c46ff8dfe282a3a7c33d048d1d2e39e86150ced1bfe39c8b7d16e24cbc5a1453f82e6357a276c33d168512be1d88c8904fe0e261bd88f1010a249a1bdc081010627ea079c3bd081a0f52066c73d0bce0edc1d880cd01e6066452140f7881e0192079c0cd0e7a17c41db83b507620eac079812d01ee04443e0897b138e12bc04c8081185a054463042958f4a3222138c3b103c20a0207bc0f7019a17c42f3827103921ce439e8c1b0b2e0d84019829518060e241bd818f019a23042f883b707620204042897b1642043400e827f050201d4008800c895f179c07b80cd0be211ca1bdc0f7019a17c42f3837b04e311cc138437b8e7a00cc14a8c030bda179c257868f0a0e004c06688c108960f4c276837b191113b639e8033052a300c1c480f7019a115a257c7850e92214439e878b138e1cec60c8547064e1f8222bcd4708aa31a21c4c0f701e604b439e85ed0bce177c1db83b5075606fc55b816b02da2f2c60985810dee12ba14ac0f701e604b439c873d18360d842cb873b18321cbc2f685e70bbe0edc1da83ab0d2614fc14a81bf156e05b460985810afa1b8c269871510e21d2c40884ed024e115a14ac73b0e7a306439c8c1b01e604b41b085970bda0edc1da84570a7e0724193812702b62e4c0c641b3817a330207cc5ed0bce0f3427f40f781e604b4066873d0e72177c1db83ab037e2adc07b8c1302da16c4634878b138e04c405580f9024a2e240d98d5f0c7e0b1c37f41b38e721cf460d86e9058e2f2a07cc73b0e7a306419385470e72306c1b085970392033439785f1076e06343c287490ef2206c0ad85d7006603e458340f781e604b439e85ed076e0ed422b80f70e7a0eac2ef80f3025a0edc0df8ab70e72179c0998c0d052a06cc60184d70afe18fc37d42958e7a03dc29d8295180606ce0938cd481ef1cf41d585df01e604b41db81bf156e23041d881a102d62f2c29d874f18061e2c4e3812703661b8c1a7807901ee0e223c5c0f3025a4d223a7c73d0756177c079812d076e06fc55b816b179614ec2f683b5095f0a5422bc163138d0e261c4800c852b1cf41d585df01e604b41db81bf156e23042f68133181a135c09e852e83671ce439e8c1b06c2165c0e480cd0e76306439785f1076e1a4c29f871510da21c443a87490e961d3c3bc881b10221e2c2eb84ef0322115c138842f17fa12cc257897b17aa04445d2805d00662b5c4e3832502b503de39e83ab0bbe03cc09683b7037e2adc0b58bcb033e1ce439d85ed076a06cc3dd8c0302c603dc4e3801302620a5405582c70d5d1eee39e83ab0bbe04b41db81bf156e17b42f383b502c6271c0998c0d09ae1dae1a6857e836703cc096873d0bda179c1db83b5002200640b189c70266303407b8c030273135c27f40f78e761cf460c83b7076a03cc09685ed02c6271c19385f1019a04444bd873918360d840e4872f036604e43a48c61186a1f5407b83a28b6b0ec413c80990f4a19f229dc3b10756190c31f834e87131cf41d585df01e604b41db81bf156e03cc0ce80cd071231740bf8c9c871304b439e88c1076a0ec41d5801d0052009c3e089c726c204f630685fc81eb037498a40f3871203d40798749019a1cf446085f10bce0ed41d883ab050211dc2398b210a7616d463292e104d231d403c9291036604f460183c917a916d629d873d019a0ec407a82811642179c2f8838908e623041db807f04d609bc4bd8d671a0e044403c92908a771cf407a80f30e9221b439c8c1b06c2) (q (ReplayFast.packedGroup 6 0x215441d84bd0d0e196c2f885df07560624136802d005612ac15988b2887319845be426d84da03c464e8151194109b6630815118c9062639c805701f225f407d80cd097a0ec42f383b70332291439d8c1d0d1e4c9c4e483270e5e151c36a885910461dfc4298855103a072c2ef83ab186230b461a8159031204b42eb81c303562ae207dc0cd058a1cbc39c873b183a1a3c02b932713920c9c2a386d510a6215441d84bd0d0e196c3b681cb076e17c42ef83ab0066008c010801f003a03fc0e184ab05662ae460080c116f903e61db85f10222007408640578d1e1ce439d8c1d0e7a1cbc1db85ed0bce177c1da83b1075603e4019871100ae09b420b8439033229140e4845b13920c9c2a386d510a6216442a88230eda1dfc0ac812d01f62e94318860d0a660c5c3c640fb839200cc0668739076225f403182c5097a08e407d445b8e720ec42f383b70872066452281c901f209b420e805700661cec60e88c30be20174030897d15b21a9c192800d08b601fc0408b2317ce4c1403c877888b7033425e82c50be2179c1d881010ee2208c3d5822703ae0a0423b8294887303e413680570e2200cc39c873b183a230c066872f075601f421c89c900ba01844be8ad9039a0b1425e832502021dc4006882300e201bc3d5884105560894343929716f910e603e80f900661a3c39c873b183a033439781cb064e151c36a885310aa1db421c934b12f910e639c873b183a151c19380f90066072c347872f0daa2164411877f02b204b413684170e7a0edc2f685df0756040c02f81c30c622ae430683d7826609c62998c0e84db015c07c87110d1e1ce439d8c1d019a1cf439785f10bbe0eac5eb86370c5e12e42a1860f0c1609b413889c900ca0c9c08186d509560acc4298c0116fa215433082bb10761a1a138c739118603342f885df0756163c02d807300e21d34037897d09460aac55c8c0116fa02ec3308cc484db0ec407c873d0e7618dc11c87390d52015c46183b70bce0664522826d1392163c02d897d15921ce42f885e7164601fc14a8c8918da11cc134807918e909b607c873d0e7618dc11c87390d522f5c02b80330d1e307446180cd0e5e0edc2f885e7029e0c9c0328797021a0f0c006807500ee4b7c23785b51645015e07c80330d1e1ce439d8c1d1186033439e872f076e179c1d8800f0e7e066452281c900ae2f5c31b84b90a86015402889c912fa0c9c16286d510a621543b6810100fe2b2459140578e720ec42f383b7001e066452281c9002200cc347873b183a0334397805700a627244be83270a8e0b1425e86d510a621543b680fb820201fc1408b2281f31a3c39c873b183a1cbc1db85f10bda179c1da81671392282c07c812d0f0a03ec210826d0e9209c400a823b06121a9c0a5852309fd09c639c89c911860edc2f685e7076206545228127180a13fc291800d0e9a051a07dc7390e7630741db83b50bda059c4e48547064e1a3c39786d510b2208c3bf81cb01f204b40ac8a0b10a6215440e885110de201c2f885e707620f0c3e183d707922f9c21c8199022229144be80fb006a02045c58ad904e20a5221cc0cd096a1ce439783b70bce177c1d8807d032a29142ca85d708b6108c2be8c170aba157c6a543d78e72230c505837d0e5e1a3c1db83b50bda059c4e4873b183a03e409687850bce0ec460283d7024e29140cc8095087103e650585f10bda26cc07c842106fb0f343a040f99366282c39c873b183a1a3c1db83b50bda059c4e483270e5e151c36a885310aa1f5c40e81cb019a09b43a480150e7e08ec3d486a701f216243898bab058e07fc5e68b7d05760df41d1835506a629140528b228b13033439c872f07c6135c6008c17096216b42eb858d0b1229140538be69367282c39c873b183a1a3c1db83b50bda059c4e483270e5e151c36a885310aa20740e580cd0bce0ec44d9840d14620f8c60084b10d4e13fc26b8c170b5a175c0ca858d148928c64d9860f1416103413687390bda230c39d85f10bce177c1fd86a70bfa13fc00684df00e601bc2c08639095126ce50587390e76307434783b7076a17b40b389c9064e1cbc2a386d510a6215441d88c3019a1cf42f885df075610843e1852d24921a9c1e48be7096a28943898bab062e184431881ff16fa26cc9544a258e7618343634a0b8e760ed439e86370c5e1844924823a93f714cc38949c788b211dc5f3497b864a0c9c56c806113911e5e25c85430f2d249e11d863091e31b2c389478d8e262eaa3b7c73d0e7617c42ef84a9094a182c1f3862e8317073405e85b901fa1da43b7887b107e1e343c481b10736062a3ecc523028d0a5614a809888731cec39c84390d4d1f561de8013081e0f4a3ddc5e708ed1c4e39c8a310e26303a3c2c1cb064e151c0ab933d0da90fee1de860f07f51d2639e873b0fb11c4e09a8d2a88730f3c006426d877a0ec41d584390e260d3c924860f04d90afe1e7847684db179c1d883b7032e1a3c06687390e5e1eec4788099096a1e943ea8c891af229144fd826d0b260afc3a487188e270ef42f885e70e26183c2fe863f08e51c4e371868f0e2649243c24713819a026425a85e707620edc0cb87390e5e1e943ea8a4513f6164c38982bf0e9123c62f885e7257e11ca3ddc2530bf91e2e3c58a41144a05e44f3478b8f762a440b68bc6887310e449388f10bce) (ReplayFast.packedGroup 6 0x6a4126827e84db1ce42f883b70096043c4be873d0e762e9c13641b3814a1ce42f883b70096043c4be85ed0bce0ed41d881670332272452281b30032018407dcc61186a03c464e40a58e720edc2ef83ab014a070455c40a788ca01cc05740a58e720294522807d0be20edc025810f12fa1cec60e80cd0bda177c1da81671392029c0d983c305b22f5c1eb803515b2189407d8c9d19d202ec05e82d5180249cc67b84a519ba477c5d3926687af012c39c85f1076e043c4be80a5148a06cc2f680cd0e76307403e83b502ce27241e182d917ae029c39e8c31189630d405d80bd05aa03ec5be8c0118aa19d431842d98a8e12f416281cd006e040420387730fbe1fea0d9c739076e0ed42f681671392015c2f885e70842141c5eb8c05006e049c61a40a780ae1ce42f885ed002e005421081ab261e2f5a052c04900ae1ce446185ed0bce029c55c81b3014a0032053c3b72629029600b80a7014a141c25a8b2283671ce42f883b70096043c4be80cd0bbe01cc0498095094a2c8c5f38c010ca206ca07dc0570e720ed41d88a45024e04946028b8b07920ba40f080b680c3015c39c83b70bce0ed41d8819905d229140928b8a80971ce439d8c1d01f625ec07d83d7083a101439c804b12fa0734019845b10461dc407f81010906210c3ef87ad107a20fc42b873b183a1cbc16c8ad900c208e44e4854703561b52241c07d019a1ce439785f10bce1a1c34482d5138e371a16cc2150e7a1cec11281f105b2013222dc739009625f407d841d080a0f5c019873b183a033439787ab10821a1c32d804d03e208cc56c83250449012e07d841d07ae00cc02b87390e7630741db85f1021a017c02e807d15b2272419281cb0a8e012c2418c05096a2c8c04f8a45024e116c0ad83590efe2e2c4118d190f56075c11344b58e722f9c02b80cd0ca21a5a241c0570bda179c283404b8e721cec60e854700fa015c2f685e7014602845918a4506ba012c22dc1270b22213a202c03300ae1ce439d8c1d019a0edc2f885ed0bce17442e784bd096a25f45f3810d00be017405180a100fa2b644e48b23148a0c941ae884f024e012a1ebc0cd0e720b0c1628ad900be25f216ac7390be2177c32d848509563002138c0570e7217b42f383c309d6012a07dc73901f6272439d873d0c6e08cc02d897d04db49bc026c5f10bbe0eac02640fb81f604b439c873b183a2f5c2a180cd097200cc39e872f03960c9c0ac877f0f02208c3ef88590ff61b5420383c30c6e08e40d5c0570e721cec60e85ed0bce0ed41d882e90a0e06265c5869b180903ee39c934913922f5c019873d0e7618dc11c80fb0e721cec60e832700ae033439785ed0bce0ed41d882e9171606243cb8cf9078604a402540fb8e724d244e485df07560edc0e18ab917ae00cc02b88a91a0e03ec65441898e72177c1d583b703862ae416a8cd1193a03ee0d581c70e721cec60e8543019a12e402b872f0bda179c2ef83270266303c29986b10da6214c42b885910aa20fc411881d0fee1dfc2eb840702b613a41e1804b8a0e3012024c7390bbe0eac1db80fb003e070c55c81c70042008c01980cd0e76012c5eb84b90e7a1cbc2f8835f0c6e25f402482c513920624343865b009b12ac159804c83131ce439d8c1d064e150c06684b90e5e17b42ef883d108220fc41188570efa1fe43698159080a1ac4288827081f71ce40258bd7076e17c42f685df076a0eac087897d01f600bc01681650386272455c8037186202ec24182b316f903ee39c85f1076e043c4be804b0e7a1cec2ef83ab0c6e120c255804d04020aca026c739180203345be86610ab9012e39e87390be2177c0c4897d01f611e41f384a504da012c305845b25e5012e07d826d0cb60f9c0668739031225f425e82c5039a1cec60e872f076e17b42ef83ab0066007c026804b03862b644e48ab9064a151c343883d107e215c3be86d302b21ac41eb445b8506062439e873b0be217b41da83ab084218c4100823b0556116c2af858924e631040788c708b13312c0788c7c8abf0004003827508ca02c222dccb724e632b207dc739031225f439e83ab180203ec22d802b0aba0acc992860b26b5157639c8c010e7a2df433d80bf1989116e39c8c0108b603ec0c4897d0e7a0edc2f685df076a0eac0b281c313922ae405e8c31198a00d433d8ad90c4a4da222dc0fb019a12c439c818912fa0b140e6872f076e177c1d58033003e070c55c80bd0d0e03fc21cc841040f208c3b84189876e17c490b40fb8002001c39c80cd0e7617b42ef83ab0cb619845be82b30f7e081c0158021005e27245d592c913f5015e39c873b183a0334397868f00ae4c9c4e481cb064e151c36a885310aa1db441d80fb00fa06241af897d058a12f434381010cb600dc01a8bd715b218941368c0126d210e2136c5f10bbe0f9c255418981f601f439c873b183a1a3c02b932713920c9c39785470daa214c42a883b0eda072c06680b901fa25f406780d116fa300415d84b10cc21a1a07ec2c5097a03f207dc7390e7630743478057264e2724193872f0a8e1b5442988550eda072c06683b70bda179c1da83b10332291407c897d058a12f407d8189017200a401380fd01fe01fc0408037006a2c8c5f38bd715b24c6c98486ae8313033439c805701f225f4162872f0e763074347932713920c9c2a386d510a6))) (q (ReplayFast.packedGroup 6 0x114404c87518dca2f723a6c73d0e722fcc5fb8bf90cbe1b9c5ab8255176d1a5e34b8db88e83045467047219a7636cc2f385df1b861604357c5670e4e2fe234dcbe117be193c57f46978c161a6c1d8827f0d2e000c2fb8739076e179c1da83ab1b7a1d0403b8cb1056234ec0cb874d0e4210dc37c88111b861c9c6e0861b0c324b5c6d784850d5d1c8665883b70be204341d8827f0e7a12bc3078daf090a1d248fa865f0e424a623a6c077000617e42f885df086612ac1f283d28e8336f41d8827f18ea17e42f885e70bbe36cc239845507a61d043a483e509451d2604c873d0e721cfc5ed47419b7a11f40268dae8e7f197457e864f17b91a6e1da83b1075601cc037871705621844306869a811f1d3439e873916b22a945fd80bb12de02440478bdb0e43195c58647178bee17c42ef80f50c2a1292389cb4517a6197c5e8469ba5ae1a6c6e046d39526256a357c3b7262a0ec41d5929703ee298c501834f02d62cda34bcdab0be2177c1da83b10756182c30786110c1a0ab46de8daf25ae370434d8c750d5e36cc03b8cb109564a5c0fb84850d2d1abe39e85f10bce177c211847d08a2128c2378bdb0132197c5a5469b9b7a17c42ef807300de36cc2548cb1252e07dc240869796be1c9c6e140f58e7a0eac33d86770c2e0aaa036c3b701e901ae036800100d51a260e481270646056a342c6690852483c41945d1966248a45b245cf860a0b441c981448b1f13440874589898e166c2fa455f8e6e1a1a2aec4cf021913a615d868489731a942d18720896b1ce419a86a10dc106660e881988907092c13f445b829a052400f833302cd10161b0871685b32ea4435427180261d4202bc13f065a015a136c5d90bba11ca0d9c54b0b8613042fa41ab804a038a0c4c1c90e66349a050c3270a8e175c5e7815680c301cc22140578a9e058a025c01f001901261d883b50bce17b41db87391186015c02482d9014201d40c4804b1392141c03081ab180a0664522812b17160ba4008858e8097012c0d5c04903120074050807505b2015c39c88c319f2003400881aa80970b6402b8739076e17b42f383b10a0e0184025418985b2015c39c873b183a0edc2f885ed0bce0ec4030811112fa07340c4812d26a227241938547036621543bd81570a0e012e0cc804a83131ce42f883b700c204444be81cd05b21cec60e872f0bda0ed40b289c9064e151c0d9885510a61dec36a818917ae00dc623827102b506262f685f105b21cec39e84210c1e18c439c85f1076e018416c83b50bda05944e48421009200a439d8c1d0e5e151c19381b310aa214c36a80a100ea230c1368189001909b601485f1076e044403a85df076a0eac11d8299037e038a0c4c0570e721cec60e81e5249e06220d9c7390be20edc030811112fa0b6406681cd009202e43b681b301f90286202806188b6012403787391186486439c80570bda0b642f38507180a116c024806f11860edc2f883b502ce27240308a45024e00346728c350052108467483ff17ad018602b87390bda0b642f38507180a1cec60e84830d362e2c136845b009201bc03e88c30be20034014842117ae28540308b2312fa028425a44838e720edc1da85ed02ce272402b82d90bce141c60283b119f2049c0ca8a4488b70b64007801504d9101616c80570e720ec4202845b002209e40d58b231afa32441338dbe88b7179c2f882d908b611bc0248077080a007439c88c30019116e39c83b117ce09fc5918295010a4c8452244058e720edc2f883b1022225f4202827f0e722f9c5918083052910162f887bb05b3012439c88c3076e17c42f383b1080a0b64037807500ee065c22d811108bb17c42f383b104fe11cc257445b883a11cc1e9440580ae1ce439d8c1d076e17c42f685e7076a0ec400980170032066408882e902ce29144be8b8b1392049467c8c350d3600dc60283cd17ad0b6639c88c3001a1ce41db83b5009200942f6801d02ca2724013804d0e7a1cec1d582d905d60c5c30686310c5e289410a83fd0a12101422d83d71a160544620445b9a2a0544625440599ba33a41ebc7a103f50b6639c83b7076a012401285ed003a05944e4804d0e762eac478873b0bda177c22e8532814b0a64131404b980a049c52240498092012c0528417081a09b216ac071001909b602b8739076e17b42f383b507620ba40b381ab0a0e2e2c4e48cf902523012026c40d009906ce03e87390be2179c9908477148a02045f340fb864a089a052c04b009b1cf439d804c8093012c39c873b0e7a0edc2f8804912fa043c20b804d8c1e18ba024c04b009a105c026801101de012411c8066809b012c02480570e72230c2f685e70bbe013403e801500c22f5c0528cf9174e103466e850719ca30142718cef001a137403981f70b01029639c807d00c22f5c1db83b50bda059c4e4804b00ae179c9a68a45024e3014206850680c31ce41db83b50bda059c4e480570e763074066803705b2315c1388c34809b1ce41db83b50bda059c4e481d70096015c2f383b1033203ec5228127024a30145c58507009a01fc59181e10e9101361e187390e76307406683b5075630b416c803517ae2b641e492e30529012e024873911860edc2f885ed0bce0ed41d8804b021e25f405281b302ce06644e48a4501f6049c0308c0504da4c245f38ba70102003402682950c16) (q (ReplayFast.packedGroup 6 0x179c1d883ab0c2e1c5c07a867500e610cc21e810d032e1be413f834f095e1e9441f828910a6215e59e89fd168205f4495485381aa093434b861701721c5c03987390bee03d42198675087a1be41d8827f07560d3c1db85f1021a179c0cb84af0f4a20fc144847900060b4417581fd10a31e7c40b8767018a031c42881790dd6357a428c73d0e722dac5b7817d140d20fe638826b1b351e961db80b9262a1e941448add15ca293c56d91f502f2353a3d2c7391b4e1e9469b47fb8ff62c4241dc23f0dce2d723fdc5f10846179c239873d15fa2c3456f865f0ef51fe614782890efb18446cf408f81aa02e41d5824d08461c5c158877d0d2e17dc39c807b0ff207dc37d86f9067615643fd842d1006205c3db824704920a3c706864b011d1fee240847f1b3e18746f347f981720eac15884230bce177c1d8834f0b021fe43fd8b37176e0a3c3dd47fb8846179c2ef8581076e02e498a84810f762a240608b3a8ff3108c2f385df0b020edc05c93150e721eb414784810ee22d7c5ae8b570fc31b9c3f040d581aa1df43fc80771022364c0fb87fa902317c42ef86170c3a128a3fdc7f900ee01bc2f885e7049a0ec406a877d1a8e0edc0cb80d70bbe0eac1a785811bfe1e2c3058df709461c9c30c8dfc8ff303543be824d0d2e17dc39c83b70be2179c1d883ab197601cc219843d021a31740cb8ca50df209fc6608ccd069e12bc13587a5867a201c3728af68efb17c42ef84230c164882341c45504d61fe215ec4230bce0ec41db819708ba17c4239873d0e72177c1d5834f0b021a0c15e877d08ae252c50b8bb102fa2eca22bc42308ae159c3d0477d8e7a1ce440842bd8d0617c421185e708e61ce411f82bd169e1b9c41d46838846179c2ef85810e721a0c22b87a10ace201a341c4230bce177c2c085f108e620f441d42bd8846115c19e87a084a317c42ef87170951035612882bd00ee1a0c06a81f70f2d035603b8df71a8e179c1d883b700de065c12686970bbe0eac1a785811bfe1cfc15680d50ef91cfe6a38dff067a179c2ef85810e721cfc3938dfd0c36364c145875196761b945a0473f819a1bfc3308bbc8d07351c12686970e7a0ec41d586170cf6364c14181f7069e37fc32bc33d04921ec443082d10f320bac0fe42bd84a2093434b85f70e7a1ce41db85f10bce0ec41d580f50562331465d8073021a31740cb82bd198209ac32b86830df210dc257873f16011a0e65283b1075633341a7833d15b62be43318af28caf1cf41c491f50cc6197c58642bd876201cc126827e84a3093434b85f70e7a1ce42f885e708461fec128806f08e6182c3a881f70df61be419d8559057a02642158803102e1edc12382490b6a198c32f8bda8b6b32341358e0c857b179c1d883b7032e093434b83ab0ef60af414182ad2502187423e8c7d08aa378a15ec73d0ef6108c12686970d0616d415e928123ea1974644808514110af639e86630cbe4a6451a8657057916d62f885e708e6093400183b708ba1e942da81111b361fde11581ea8d071cf412387b7102e200c21686830cba198c573477b991a11547064683819a1e943418aea8ea3182c2f383b1076e01bc0cb85f1084611cc12686970bbe0eac1a78581107e21443dd87510fee14fa3a8c7390be2108c2f3847301321d443bd485181321cf45ef8baf17b219743d6483f8846179c2ef858107620edc0cb873d0f42115c19e8567176e2f0450f8bc715ea19740428c8c907b2bc43758afe9077108c2f385df0b0217c42398c991abe38548fe826b15e205e452948119782287c5e2817d12a5115e22b8d4e900f2bd43738b1c8f43326422a8e1484a31e8412847fb8ff601bc40387a183ee1e82403c7fb00de0946652860b0846093434b85e70bbe0ec41d5834f0b023334128833d0ace2eda3fdc24d076209fa3fcd2a1048d1fde30882ac8faf108c2f385df0b0210ac21487bb0a7f14fc3dfc6630cc2033229fc73d0dfe197459e8a090dd614fa3ddcd530ace387a3d6cd53067a387a3d0c61119591e5e3088d928f1b24bc4b280c1120109362fb8739049a1e061a686fa849b182c126477f9bde385423f845517b228b40b68a988ee717c42f384730bbe160439e873918ba32ec6528ccd1982159c22a869a849b01e42f385df0b020edc03a9315076201c40cb85f1021a0eac254824d1a8e37fc65d8df70ee60954159877d8f16186c3938dfc8ee71cf43b9877d1b260a4c49b89310cba24f23bec61d0c3637746fe84850e4e25ca3b9c73d0ee602f405f8a690cba29ba126c0790bce177c2c083b700ea4c5403885f1021a0eac1268251090211fc6a98e1f1bce159c30e82b30e9b1d3448380c112691d3605e80bf14cd09461d58cc5194a333423e8567196e187430c82b319921c9c066866116e1093603c85df00ea17c425485e70b020edc98a83b100e2065c0868739049a354c6468cc51c3e159c5fb8a3317f225b455186e700fe02ec5db8b0b04962d5a126c0790bce177c2c083b700ea4c541d88071032e17c4086874d199a357c3bd824d04a21dc43b9894d02d623a23bdcc990be2179c2398e150ef311543a447738ee202ec501816d16ad1dc639e8aa9154a197c531474d80e201e43a685670ac2352c3b887c31aae1dcc02487071a9d1dce39c86eb0dca4a645dd825516b91dc62b38c690e7217c42f3846f1a7e) (ReplayFast.packedGroup 6 0x17c402748b39b2e34dc393850b0aca301a454c86b10e301540b3486b8e7a1cec1db85ed076a48b431b482d8fda20463938849105e19aa3e0ce1b0a22348a258c0ab0e7a1cec39c872f17462e545968ba1173e29dc5098b91158e12c41c582bb038e0d8432687c08f2f14344168dea8a1b204428646978e7a1e5c5aa409381261a5c30883ab076a0ec40fb92d68d2f184434b4869972a215e35a8bec90a31cf439d8c090d6a2e7a416cde10a1e3452408c50b0a2234723fcc30902991a5e049860f0bee1ce437d86f90ab2182c34b833b03ee34dc6c787f91b2615e408e8d968ff311f4940842d24c2200c40b87b70bfe091c6d082692492358a34bc1f71b3d13b623c82830cf5024e1d580930c1613b465887f90c3a0ab434b47f98c1a18446de8dc31b821c9c6d783ab055a215c42882eb102220b46db850b0ff120b62fc83b10756137c217834f105920461d582ad10224a546dc4857811e17b42ef85090a66009442882eb02821b04076884d08f21ee2428c3b107560d3c168450d9c12143469547f9819a2da43608661109a1ee694583e08ea31efc39e8bb90cbe2ef234bc08f0bf217dc1db85f10bce177c1d584930052112422280e701da15fc0df8523001a0fd404e887089db184427646578f721bc43e8886889db18341d5860b055a1fe41d8834f012620ec307882d0d2e195c6cf8d3709da369232bc4790e76179c2ef865705a20bac42b8b43167e1c9c3a886b30afe2ce44288e0c90af1eb4393866b240620ba32bc6571ab51a5e1d883ab069e17e41db85ed0bce177c34b88571b3e34dc393833d102210bc5e385651b2e137c1688533028206543c548578516214e6a9811519ed214639d873909ae1a9c91a44ed8e4e13b241dcd5f022a3402416c08f0bf217dc39e873b076e17c41da83ab088a0b4418b802501ce003404e82d785ae0442408c0cd0092026432692608ff30ec41d5834f0c16333466282b1194a1844306833d195a332494b87271685013e02781108fc31ce45af8b5d0faf1b9c37292808f4b1c9c33545d18e7617423cbcbf10cbe2faa2e8c5d10f2e1ad43598b2c8f2f1cec2e880ab0d6e2da23bec7fd0cd61bfe430882c8d2f386c1458da484a349ec0fe417d8a120f8207ac6eb0dd20122049c5e70bbe0ec41d5834f0b02024c06a8dc31b6634ec2b3860b1b7a03d430e8619055a05f46e040f59b7a36cc39c85f10bbe36bc251847d01ea2fe43738bf681ab179c2ef858107620eac1a7860b01aa37fc6fb83ab0c221834156817d1bf9035630780d50c16179c2ef858107620eac1a785f10946094407a86110c1a0ab492b8b3b16861c9c3dd453f9c1a11f46f1425187620eac1a787ad067a184430682ad1ab605f6393825081ab385430583b107560d3c06a82490f6e205c401860f0e7a1ce42f885df094648dc5dd8bb90c9a10a206ac60b1abe179c2ef85810c1e1cec2f885ed0bbe0eac25192370c2218341568e2716b62d7c5ab86b30d6a05e45aa8b2b14c6050429940938bce177c2c083b107560d3c0498dc31b6634ec2b3860b1b7a1efc0be80d5176d05f62f885df244103563df92990dce2fe2049c3b107560d3c30580930bce177c2c08dff1a8e37dc19e828b0f7e364c40880f48127182c2f385df0b020ec41d5834f0be2024c06a817d0a7e1efc91080f48a7f1cf439c8e0d0f762bd45e0864f178909362fc801707a503d639c8bb7177a1b945dd40938c160a0c2f385df0b020ec41d5834f04ca03540be82470f6e205c40180f50fae4bb404940f5849a10b43dd856701e9093639e8739084a2f1c5e08bc50cc61934706417d8f5a0cf407ac28b0c2234da06ac60b1c3e0a2c3088da681271ce404c8bb30dca2eba047c5f70e7a1ce41db85f10bce177c1d883ab0006093434b80d5017203d415880930df61be498e808f00e610f421b810d032e09fc257817d012607dc07a877c811f024c0fb808f0f2d09460248b710dd22d0a04ac69116f5024e06a80b90756093407a82b10d2e000c39e8739076e17c42f385df07620d3c049809500e604340cb853f095610cc21e861d095e09443d2828f10ae0354126869701ea177c2f880b90126025429f84ab0c3a01cc1d582b1086610f41d8834f076e04342f38197095e1e9441f8251051e11e400182d105d6214492c453f8bce0ec41db8073032e02e42f8810d07560d3c98a82b100061cf439c87e1086e1fe4147853f0dfe1c5c4988a03166e20ec03f8c988ff3179c1d883b7032e354c3d685b513e629440b68af48fc3179c1d883b7032e02e42f8810d07560d3c98a82b10e7a1ce4257825102fb0a3c38b873f16b22d74498817d14051cfe32e8937017a29a238bcae70cba2b7a128c5e707620edc0cb87ad191a16d457889f30102246204ac093076209341d5834f01aa02e407a82b1011e1a5c6a382511bee37fc03d8df3051e1cfc19e91f5012a2cd2049c0d5017209341d880930e2e0942049c853076209341d5834f076e035405c931501ea0ac434b87390bce024c03981970ff21bfc3a8853f0ee22d745ab87e1166d1d4639c8e1f0f5a1d4229fc6ff0e7a14fc32e8b6a8ff3093407a80d50ff21a5a049c3b1049a0eac1a780d5017203d4158808f0d2e37dc03d80930e7d214e12685e70bbe0ec42c0871780e609fa07ac0d50172093434b80030bee1cf439c83b70be2))))) (q (q (q (ReplayFast.packedGroup 6 0x65e2f685df0a5601b405c85f10756065c155860b095627f42e882eb101a230c4a589c524b21e6443087b1048a25a44f99249141612149004a0b8e7a1ce45ac864f16b920362e882eb0bbe17c403680b90956023c2fc85f70e7a1cec39c8b5516c62da45b38b650cba367c6f38e0703fa11fc3cf8df7102e1124406855909aa13843498a098d4e38624fec9fd05120a4c6de49fda6ba361a4fdc289246127ce4a58969048a09a46bb850b1add27166c7850b1b2d252e6db850b1b5d22ce1f08779a40e1ec216bc3b104f5065e2f685df0a5601b405c808f0bf217dc2f885e7075622cc924882f0c1612ac159825f04c609d44a5857f256e24d42398197138a012c17582c703da0b5c31283d3138e1a5c4b487791b1e37a414991fe8ef301b42f685df0a56179c2bf85f1017212ac04792b7126a1de4710872713931c1c02449c7890212146ee41978bbe179c2bf80b907560acc1da8317032e0a4c2e849c580da02e41db85ed059a4c5422d49659b1e0bc468a4945928a02ec53b48b380da02e41d588b312b7182c15949378a16382a459c5ed0bbe14ac03680b9011e17e42fb873d0e760edc2f885e7076a0eac13192b30afe4c5445982eb062e0b1c30584ab256e24d416b83fd0c6e08ec00f804b00aa051a49ac5df0be202e42558e1f1bce37dc461847f09610b5e2ef85e70afe023c2f8806d017212ac95b87390e761aa416b8d8f1bba37a4149848123fd0b5e2ef85e70afe17b4295806d090a1de416b829306f5230e6f3850b1c0d22ce2ef85e7011e4acc2bf85ed0a5601b42e888b30cb60a4c6c782d71b4d22ce305816490bf11fc6fb406d8c22183c036484990924d1c6a548498aca15846a341978bbe17b42978da71a6e367c6d28d0b032e365a049c73d0e72033460886e7178101b6049806d105f17dc416c7390f0101b604988c30c1a01b235bc3e10cd20afc3f644b18e722fbc5f886e517d10dee93881fc863b20b41f042bf909220ba14ac56317d1065e39385650a1e301a036c06d054217b42ef837b0a560edc2f383b10afe0a546f38def1bd637846a187270aca301c2878d15004a24d40cb8c7d148205fc67442958bbe179c1bd857f00da023c2fc85f70e761ce42f883b507620eac14a92b7088e037c006893512ca0afc23b83170d4e0064995429586f601b415087790bbe179c04783b70be20ec4251885f12b6092c07c89350002033c0ca80ac81f30edc2f885e70762065c239896f063a1c9c23e8b11146e0a54042809880db17b42ef837b0a56023c2fb873b0e72179c131857f0c1601b46f38def1bd637846a187270aca01246038c150d6e02ac16386a90d2237a2036c37b011e17dc30585df0bce15fc12f85ed0a5617e43bc80f900da0b5c0b28727138e0ed41d58025003a0c5c28682cd0ba202ac98d81f315a90b5e4598d9e82cb4994703406d811e4adc1db85ed076a0eac6ad8e090aca0b5c012801d00da0c5c2868d2b02ca2ab45ce813113890b5e04789c881f317b42ef852b011e0edc2f883b50756128c47882d7004a007418b81bf0a1a0b342e880e9263603e404f9337096224dc6cf87bf0d2d24de0f982f115a61efc69142d7811e17e439e873b076e17c4006893505ae039a478c73d1c3637f4704847d0ac223c242fcd5b023a38223bcce0b023a357a1bdc5f90bce177c3bc84db09be24dc42f895b049616041bd89b19bce37bc6f58de30e4e01244bdc64701990dee2fb873d011e17e439d85ed0bce0ed41bd8025003a037c22293090c6e08ec924850708ca27f44f9897b004a0a0c393804917ca1c1c4d8437b811e17e41db85e70762003449a8197115227ec4f989fd057e0dec393897a857f17c42f382be86f7023c2fc85f7088a034c1bd49fd876a0eac18b85e707620edc0cb8d9f1c36354c69187c119ee3234178817f142527ce4f98d5e93f724d42fc808f001a17dc4b2814701c21112454c3b70bda0ed445449f3823234ba4adc5f9011e17dc1da83ab04c20b4418b8025138d217e2fc877909be24dc1da83ab12b6009442f83171a2a379c6f78deb1b1e0bc439380aa939317e44e3c00d126a252a42fc5f90ef2137c2f385df011e17dc13185810676097c49b855909b61cf439d85ed076a0eac012801d062e0b3498d863707fa4c24222847907ba1fac430885f1076214c4bd89b38e4e1bc24bdcd5b022a33f249bc73d0bce177c150867b093216023bcc08f0bf217b42ef8533004a003430589350ef2379c6f78deb0e4e0124066897b1bc51de62ef85ed0a66009430589350bf2023c0068509107624dc3bc8da51b3e1c9c02480cd1b3625ee4b2864d0131256e49a895a90d718246c54779804a24d42fc808f001a17dc4ad828304962594435844512de0c7423e83e10fda2124417866b0e4e32543bc8e10863b37f46f98727063925be2f385df0b021cf439c8e0d1bee1eec3bd869a90d70a0c2fc808f004a003423c80e107c21fc440b879f03fa07e4175821510d605124b2c08f0bf21cf439d85f10bce0ed494884770796006411d863692b717e4047800d0bee097c4a5c3b1251a0a040f1801124a124de01289350bf2023c00685f70762098416781e7050124d62fc808f001a0ed492a800f002a08ec928492b8ace10b2461c60d118523c68fd8b5691873334664860b198a1c9c02480cd0c8e3302027d34f076e) (ReplayFast.packedGroup 6 0x11f46fe88490e4e301a0b2c08f02c90f2e03a80ec870f179c0fb85df0b0217c42518d5b199237f442f82930ace2d5a02cc01f00b10c866cd82ed8bfe368216bc05524e50a1602a873b0d921b1c175850904a1078e1df819780aa17f20c4c8170ecd04fe28883e081ab47e4364408f8be2015439e863d0cee177c33c82a1094a01b61df85fc80ab1844307860b00da0154047885f138e28c447882d105d61c22047c06d0c1601544fe85df0be202e4255873907560acc5ae8b5f0762023c1a78b3701aa1b9c56f8a0b1c2903561d88055075601b430589fd011e0d3c16780d503c20b5a047c5f70e721bec37c81f714620e1a02ac60b0bbe17c403680b909560eac159808f0bf217dc1db83b104be4c5402a813f10be111494492ed031218341e584851bd5062639d806d01720eac15981e301aa17dc2fc85df0be212ac047885f0892065c39e87390c4a062405e893d12761cfc359893309ae1a4450441898e76078c39e87390e5e23dc5378a6914da29844e784bd058a16dc39f854303121a1c5c6881e83c729ac05e8938827f01541db806d0172023c2fb860b07560acc98a825f105e177c2f884ab0bf2179c1d88a63027e18340f18d5b0b0211149768169140504fe02a882f00da02e430583ab056604fa02ac3b700da02e404785f70c160eac1598263262a097c2ef85f1095617e439e873b0e720ec402a885f138e02fc06087bf088a0a441428c291bce4a24976847b121a236c484890f12160d841e586b511f60b1c956832111f10156036860b00aa18346d282931c3501561db806d0172023c2fb860b07560acc98a825f105e177c2f884ab0bf21cec2f383b50d62078c2c084452512015418b82ed0da21acc50a8143001a4a3405484768da32aa405d897285db2a9c05d897080ab023c03680b90c160eac15985f704be17e42ef85f1095620bc2f386b103c616042229289076e4c5406a85ed076a0b3498d82ed0a66007c025805502890bb6161873b128a215c5f841e38c16023c2fb806d01720eac159826304be065c06a85f90e761ce42f685e70bbe0ed426f84dd0a660bb416381430d5200340f1823b0026141a176c3b700da02e404785f70c160eac159931504be03542fc83b5059a4c6c00f804b11520512161c73b05862ffc05542c38d661ae45cb40d58c22183c06a413f8bbe17c403680b909561cec5ad81970e721cbc1da83ab0d620bb45168a17062e1b445aa812d058e04fc354896923fe2c9c4d484d70f0a04a45a940d580da0b0c30589fd0bbe17c405c84ab07560aac39c83b101aa28c41a7860d05a20bac3848b5f16ba2cdc36886e71c4d1c2603689fd138e07f43cc88610f621c246f784851c3d1c2639083b107560d3c38487ad067a12146a147219b5e12146de470993fa0eac05c82ab0e7a2cf45a1865d049236f2368c73916be2d7459b8a170dce369c1288dee81ab01b4161860b13fa17dc39c885f01aa1bec37c81f7070f0cec2ac8d872502364a06ac06d0c16217c16189fd0bbe17c405c84ab01aa18346de87211b810b0e308806d01720eac4ad82c2864b29ec05e89468587183c16187eb00da1c2416180b90e7a1cec39c872f076e17c42ef93150c1612ac3068637079637ac6ad83fd090a2d7c5ad8b5d157e298c1bd8387064a067417a87c70fbe1a4442d86d08e130b0c38487eb8c1a3692384c2c300da0a4c1e5c60b24710b0e30782c285df1aa428342c390a601b405c85f10bbe0b0c30584ab1b3e271c5af8727105e369a161c5f703ee01b442986b1011e097c13180b90bf21cf439d87390be2179c2ef83b50756182c31b84ab07fa0b0c1758317058e07f4354879f12d2205c2c087f1088a0bbc2848143001a0f2c51b83df1ade181c6f442ef832e17e42f685e72676136a161c5df0be201b405c84ab032e17dc0fb808f0bf21cec39c85d105860bb442f8485089237bc26b87270d4e01245bd8b610d2637a2176ca2d16550b0e2e885090bbe17c403680b90956065c2fb81f7011e17e439d87391852379c70f83df0fd61fc443088170ffa1e7c52081fd03f2112417782ed09ae1a9c70c8a2d08f60b0c35a80490d262d82161c73d0e761ce45b98b7905861c22516c73b16be1ad45ad48538c1e177c2f8806d0172182c255808f0bee097c2fc83b7105e4c544298d9f138e369c69b87710e4e02ec0ce89731a16043c516804a90a701b4305829310a51c2638492ac9483217c6fb87bb085928de2f885e7146b09d423b4a31832e17dc39c85790df1212e418884a90cb20c44324a2d876e17c404d810c832f183c0cb4a178e762d7c3598b5a832f18440cb4a15954202ec4b5486990d22fc2461c8c31c35284e05f80c1120920362ef85e70afe17b4295873d0e760a0c406893710922fd45f98bf90d66197c70d480d8d2e203470f494b9296370249bcdef126e389a4e2c9c51b4927ce39e873917d62fbc3278b08832f18340cb49c79b1e12146cf49698bbe17c403680b90956023c2fc85f70e72112442f8b5f16ba2d5c8ff86e51c4523c61d883ab03ee0d3a42fc9c710be379a0cbc06d017217c42ef83ab032e37ac6d288f10556182c2558e1b090a07dc39c806d1b820a245ae8b5f07620eac71386e7069e2cda478c1971bd601b405c808f0be2179c2ef83ab105e389c30584ab056615fc95b88f0901b179c2ef857f0961)) (q (ReplayFast.packedGroup 6 0x12fc1e94a0989f611cc1e849098c1e24224d8c4e11327005c97c43db88fa0f6a4b9c029005a3bea4b8c2f103f925be4a389698c0618044a4494b8f220e8a4a4c11d20d5251e31c89398c164b2a49ac479247d208e903882307c1243614481fc921747a41224909881a0fe247dc5ff21d523e600b92fb07a615242d085f4915318cc317887b867221c62a6858e90df180486f48698f660912433c33b05d60b42430c2890489215e10a81ea90ab11fc91e842890a70e541dc4851868a0b3a424c6390e0520c6172822903d920be265810e905b1d1c412c33b048d11ae23592f8811703c4045482388f219fa40fc2a7041d207623c83f690370c2416848198c720ef4960481786ce09fa409c8211101203617586be90070cec12447f980324be23fac01903dd1fc621483fd08960f4a3f5c40f004601923efc45508511f7623f83e08e7f2e343c342bd847a0af20e5c6630e7d062e259818a8143072c050474588f21d1233bc65b0ced1f6e98589928fa701644a546898a821a22274c73709d11f4642880cc880b1ccc20247cf80b2494a3e6c05526d106460e481908dab1cd436a418f8392063a0c6c1c903191cae398872a8e5b1cc43964101839a04020adc1cb02b5055e0e5815682b3072c0ac47158e661c5238cc7330e311f2e3ef87cc8f23208c3c847618fa21d823adc7d10eb51d7e40b875e8eb3205c3ac47c790aa1fd208fc86f023d1e9e43787ca8f3321ec409436390620d8a3abc8610ead175e41285d68f0f207c2eb4785903a175a3bfc81b0bad1dd640c85d687471f6c1d143638f9e0d8a08fc775023d1dce1dd9254835b071c0d641af838e06ba0d8c1c7036103fe0e680fe89731ce425c455d83aa1572053c017014d0f5600c83d480c30efc030448386ce120a07ec1cd01f91d9e39b93448e4b01544a44723805a4c8a0d4c05503511c861dd93028e3f1544984471186624c6a384c01525491b863df929882230754088410b83aa042a087c1d5021d0f4e1dd83d2821b0754086419383a2064a222c3bf0889070e0e781c2837f073c0df468d8e7a1a3226dc3c109b513661e084d887a30eec1e843f9877a0fe21fac3bd07e90fde1de83f689bb0f0426e44df8782137a220c3bf088111261df844882cf074c0b3416183a605820b1c1d302c5110e1df8442888f0efc22346af8e721c922c7c73b0dc106f60e781bc8383073c0e045438e721c8a296c7390e3d12c60ea858e84e30eec138405783a6015a256c079256d129e02c8dae88f721543d343cd8746175c97887dc876f1f4c1d1438787461f7c3ee429580524c6212cc06f020602c212ac50b0ac248fa0cbc293051e44ca06ac4ad0bba129a02cc0590f5209540cb8de30bfe03546f4425580b21ea439d805900aa1b241758a250a121cf40cb862f0c620ff410a83d71b3617fc6d080d5a492484202cc0d50782015496e805884a749b41ed4195974e015439e873b0c621c443c3408f8bbe17c42558e1b198a217c161405980b22e9c06a80550e7a1cec1da83b1032e190c31887110f0e09543e182e9059d016606a83c1011e01542f885df075601646f38def1bd6363c39385fd0c860a542518cb70566217c1498b5e80b30164321819681f30b0c3df85d080b3179c2ef8581052a035402a873b0e7a18c410a862f07fa17c404785df09460f0426f850900b20bac1eb8da51b4e367c6c98d37195a271c3574059832e0a542ef83ab076e023c06a83c1038217b426f853309ba0acc02a873b0e7a18c431785f10946179c1da83b105a20b3412c825300b208ec98481e5032a02d43b9896f079a03e41c38da4879b37fc6af877f19310a562f385df0b0201d402a873b0e7a18c431780d5078217c42f685df09be1374299802500b200341e68420832f065c06a416583fe18c206ac70901aa059404789b082cb035414a84b10c86150c0b242958be2023c2ef84b10c86128c02a873b0e7a18c431785fb0bda01d414a86c70d9214b40a0814300b203940068421002e2e9214ac0750be2023c2ef84b10c86128c02a873b0e7a18c431785fb02ca2e9c3888299004e1c843c341658bda177c29584b10c8617c404784a302ca11ec14a472181ce49545d244b181aa12c234bcd7b0c063832258c4b10bbe17c404787210956179c34b8543811e1d9c2a182948ecf179c2ef857b0bda14ac70d8935198912c6390808f0bbe17c425585e709621a5e1df80790afe1122258c721011e0eac15985df0be212ac2f6852b0962387c49b86770d2d12c625881648e43078c04780550be2177c25187850c4a1c841db85df07561d9a3c2c08f02ca0a54258c5df0be2023c25185ed0a5611ee258847b0f3211f43c247999bfa142c6f847858be2023c2ef84a300aa20349394767861206fa390c0750532009c07640a580ea029206ac0550e7617b42ef80d4852b17c42ef84a31bfe48dc2ef85e70afa17b42958dff1c1624dc14a8d5e8e13190441642c385861cec43441978782065a368c02b0ff11a1e3788867100519de42f847d197509561e08055076e17b42f385df076a0eac2c084df0a6600ac18486250422084c0e08255028a21c400644b18bce177c371857b0bda14ac4e28d9308fa12c2312c299004e084a2a1c5ed0bbe14ac0478055076e17c4251847b0f2e00ac1848213029a0a6498a447b8bce177c371857b0962) (q (ReplayFast.packedGroup 6 0x41fa5d0c2e3059d2dce300860b0c722dcc9658b9f822e3eca412c2e310492e5e10a82eb03f52dce141817d0846183c5688b7310323814703915d05123d045cb8b9d8c0246725cbc3bd00322914484840d091e12741ea83d311f216842394b7d8c022dde2ff919e96e705f440c8b0916d318045b3c1171f752cd626183f6966318048a04b09877a108c00c8a45121210342e183d507a61684569c4bf08e61dcc2544ad1845a083a564d2e70e5920960f782cf04ca2092554c2e3059929de17281ec9327132c0864973802a485240ec239082e18ca26acd950be905f626a8b350c0605f44c9881d0c0225cc53d847d090244040148f1492e70a2c14790df004e3c5240ec5ff00021ac440e8a7b08fa12044b98f17222e00945544973805225cc78e879f081a13e49078b30903b0004145828f103a29dc013802b1e3a2aa627c8b6894ef43ac55484f908964be24c9c99314f611f4240911100523c624c9c28b051e43940138f1892e720744b88972903b00bc0148f1282fb180c300881d02fa440459a847d14f60a2c86f82830c22084c569899308521ff4903813f061240324c9c60108fa29ec14590df0caa3dfc53b8b890fda1ecc1238113132529de3fe8805240e1d1c09f82471327403419d881a82fb17fc40e8ad30c062cd40be8a7b08fa120488b84f91ade35b45648b9716cd213653b880482fb2cd43018ad3103a0a0c145828f132617fc0be826b15522c2423e87bf1ada445c56884f9109a483c5b34b09885248cc3fe833b240e2114568813f161213e440d90189613136c28491e295a30f0488b861109f2084c2fe84dd09b60bac37985090d7e1b3c3534aa9a1c243ac23e84f90852136c3fe8509155105f6564847d08521ff49038ad10ee63adc27c817d09b52b4673f8f1d002e13e41ee83fd25f5264e2ff844b08aa264c3b98c6b18da3adc27c8b3907a1264e73f89931e39194621486510cd12b2678b87731d6120765698603166a2df430e881d159218042ff8a7b1ad235ac885847915a12b2640e8b7d0c3a2b4c3018b35051e18042ff8d691ad63c548858ac915a32c2c1fb4ac9893a123c6b58d6916e62ddc2a48b08903b2cd440e8b7d0c3a2b4c59a865b0d620a0c10982eb159210344848a450a1211e421487fd108a2b42564c44b081a24241e884d7148a187426e84df09e213e41f18b6115912df65698603166a18045be90df0516183c53d84790e462e6e8068b9582263dfa5bec5ff15a6180c59a8b9516f92e5e402826b14ed2df66b18d6121d6103452284f916f92e56145881d903a29ea569c603166a1354569911108fa18048828a7b05060a2c14790e51e3218441098b9508521ff4903813f0612404a5cac4550ee63ad253dca7b0c921954334824517231d1c41a4ad38c062cd426a8b9121ca18743009105081a0fdc23c8b9515a6091432a8a7a972b143c30e840d07ee170c23c85091aea35dc32d8283051e084c78c82eb091e1a3447c862f1d6a1b3c22a86bf08522e4e907884c9723180c59a84d505162b4c12286010caa441453d881d8c1e103440e4b8b8c1e0fda569c7b7241e1804882860f081a2b4c1fb801708f23ad422a8a7a971311f4590cb2123c528b620e8a2c970f0bac1664b7f8a461c8c1fc84c116ed2df65b584bf07a12dee141824896ef0fe426f841515b102de05b800301652dce6b48d6b16d7137426d851315b12da626e84db25f615d420d853296cf2ce45984b658e061be41b586ae8c6f07fc31b4b6386e21aba5b0c32f0b1d1236246841107ed2b4e2068ad307ed2d5623f87f0966b180c59a8b2716a741d45a2c1151f112cfe31c92449673137426d854b08322b6259ac6010c061354893894722091fc63f883dc966313741e88559089610aa596c5ff2031208e8f281fd0506208a593c63916470f049314b2195f210b2585c411082a2b6426f84dd0a362c2627b85f4932713e44c94b07881a0f4a57ec4f925f12be62ac8af78a12137a579c3390b1d2b9e1fe83d295b315bc2ba85f495a711e496883d294db13e426d44d58c021352518c34507710bfe30882fe89ab180c26a894885ff08c417f821089ab2b4c5368a3109aa2b5e23e84290ffa2aa690391e289ab047426a860314622aa48364ad589921a32569ca6d09aa180c5188aa915a61edc32a82470676047408d881b1fed2b4e945811d23c641b2536c4d50c0628c45368aa98c22196c017840d0a1e0fdc2848479155210a43fe884514f60a0c10982eb15a31afc3678ac98c5e2b1e261868c9553112c22a83d3002e045c7434aa78bd614ba550c5ff1e39290e08b811b1e9d28c626a86030c220474965863920e926c631c92ca92df06243db49698026019a287c02f121113564b4896f1462180c521850f1542135408e8aa70f6e483c4d88428954f047414582450c961a144d8c47d20d91356145844b08aa195432482450f621edc37f925f0cd211f42128eb113621352550c50f14db142c529c1171f01143e145850f14a629b453dc4290d0a20143258a778e8e0912536c40d0c1e11e424083f7023625ca535c013081e4bea530c40907ed294e22586550c9209143d887b70dfe497c334842509aa138420683d0948b183c20683f68a1f14242878909005a045c7a74a438c06290608b8f88946f0a3c1224a318c06285a516c01325f5285e08b8f7a942b) (ReplayFast.packedGroup 6 0x20dc420884310f20e1c410870d0e592fce02c885f17e52fee23e8bf7a4fe10a25fad20707b92fbe240847d196d1f8602c83b507620eac5f787e119624b5c5f9c9fd05ad1f865f887e105ae369a5f8c28f051632b25f7c4a70f9e1f846f74bed8ef209125f5c0270ee51c5e39e871697d30b1c0f7487f971a21fa5f3c22b17c11c5e5f2871715d52f963df873d161a197c5884be18042083a1b4c5a506d206625efc5990b012f7603b800c97b700641e94bd98bee10541fc854d0c5d2e7e017821296fb0e640e04ad38aa215241f944d58d7e05f426a8ad30c022df25cbc3fd0c652df6568828314f611f45cb8b7d23112e5e3008ad105062df453d847d173d2df65688611045a08441ca82830cb61ac45cb8a7b00060054008847907ee4c64208841516fa044407285c5028214ba5bec23d05612b4e26a86bf02fa18045698b7d227a2e7614582e317712b4e35f860109aa2e7453d847d15a62e7a5dcc2cf059a0cec17591ea95a71afc5ce8ad30bfe18040be84d5077a2ee408e8f07215625cc750826b048a1ec48f281fd05d62aa25e8c1171ed52f2e08880e4978f045c71e4bb98c022eaa5cec6bf0516180426a8baa9673407c0898f92961311f421444d58d7e05f400c85ff15a62e5c58484d5173a07bc0f68265042a2ce45d9c28b25392ce611e8f231672457a5cec5ff173a0a2c53d847d05c646d25cec2e322bd135600c8b97077601345228909081a11e42e183d507a629ec2a485a1097e0a2c26a4b0982fa1afc00c8b09172f196c11e8611045a2e9c568821103d607b41418329072a0db453d82b1077209fc23c81cf03aa01bc0724b0982fa1afc2ff8ad30cb62c2400c83bb173a08545cb828b14f611f4911824504ca09ac0f7800d05c63b440378f38972f05f400c823d172e07bc08e8bc71e092e762ff801903da2e5c1458a7b08fa047417190b6972f0474171908a967300645e547618ec22012569c481051e29ea42bc715267e4c02429c2bf0ffe1ecc240828f0ca2091235fc17d10ae1afc00c8601104b3eec08a90a8901b044c81d46bf82fa215c35f880d0bee18042ff885315a646b441282e30f6207b416691e5172d2b4e569833b059e0b8c5b148538bfe1804406861100aa215c35f83c102fa36748a08b3922d120360be88570d7e0f042fe8bb90c0217fc4298ad317a246b437b86f5104a0b8c35484df0f620b343678509108a2032569c423047a2b4c5ce8bb305c63fb408a90d4976728c40f781ed059e2f1c11b88f10692330c1dc4b9da50e0a243d887b7240e479490781fd16aa0bac5d982cc90a70f042fe8853173a1bdc26e84f922d208b40f682c704212ee642b817d067617fc5dc82cf05c62f6259cc4f916720f525ecc1151fd92e7616782db05a20b8c8b48e191c2e2e725e8cba123592ee616782e321a9214e6ea9141045a214a569c3c1148a242420685c307aa0f4c27a8ad2973b28c49674857964e1afa418c63924c5208e13288568d7f05f441186bf17722e74418915d003217fc8e88b73042a07e43cd87b3048a09945e6c2e303dd20c67038e050c2208b45688211072a18042ff919d23a2006441881ed03d62ef61b683b897731afc411817d0c722ee4305894717b62df25ddc61507ed2ee631c86bf02fa108c11e89470c162eec56882a517be2df25b1c7030df616745b14bb1990a320c1dc4b699a9635241dc46bf90462ec45b486bf02fa006458485ff177208540fc879f0f36483c3d9824504ca19540f78429176611fc5e64bb982fa006458485ff03d607b413282450f62481c5d9850b0fba2f325d9c2e3237d1afe30086bf16cd214e0f6885303d51afe0be86bf045a2ee235fc01916122ecc28581eb03da09941b682450f62211408e8bbd211218445d3821105d60e5419486bf07721b3c2f9868d0c61214e1b68dd322822b444298210976737946f3914d0c2208b456881eb03da08441b688538652214a5d8c8230c722ec4305894717a205f42ff8601176608540fc879b0f660474122826517b207ba5d9cbb303d92f6617190aa97632f64411817d128e18045ee8bb1045a2eaa5eec60b0c722f425d8c9470bfe18040be850b03d6099412287b1240e1f745d88b7322860a9c79a4bd98c72208c0be8bd90c16251c40c86010bfe463c5edc5fd000a2dcc10a81f90f3e1e6c90787b3048a092432a833b085615644244bd98c7205f4211823d0c162f6c4a38bd9045a2e9c1528bd103da07ac16d836d04fe0ee42fe85e90be607440ea800b17b92f7e5d3822d0bfa002c00281ed03d620c41b6827f077217a42f981d103aa2f7623680ae97b705f4568894717b32064300913889c7138c7cf4bd788aa113c75d4a3185be2142411c82314622e744118a3102fa0a0c568915d05123d0411e80190bfe2f2c8e84bd3866615540b14a3182fa18e430589470c0217fc6e68dcb233e17f400282e303da0b3c11b834914612f4600285fc9777180489e482382fa0a0c568882317762f345b44bcf90961e725e6c17d047a00642ff811d1e1e43545e5c2e303de2f1e3b982cf068a09fa5decad117712eee1448bb9823a42225b9c2e303d92b463088ad0904705f414186390c1618042ff8b730a16251c5d8882317670b8c5d948238bfa001416782cd03de0cec175826510461ec41234bb3822e3ef25d8c60102fa182c5688bab823a)))) (q (q (ReplayFast.packedGroup 6 0x9ea047c0b3174e02cc017802b019e036c02a873d0e7617b42ef86310406080404786c90a65023e0d485f10bbe129439d86cb18ea03e404740b380aa1cf439d845d0166142411e80cf07560aac06d8001000e1cf42f885e7076a13a40168023144a043c18b804d0ede11b433d80b101ba17440e344e9800207ac11e80cf07560aac06d85f10bbe12940d480dd047213a46f18cb710be282a274c0b30a12015439d86c70e7a015439d862f019e08f41d582ab03520374059850909d22714461867705ad02ce00085b503d6085405945b580aa1cf439d845d97c6117206ec23d17e2307a059c23d019e0eac15580db0002001c65d80550e7a1cec2f885e70166008c087862f009a1dbc1f4846d0cf602c465085b5107e0a2c5a640b3800207ac11c823d019e0eac15581a90be2177c252873b006202cc32580dd061a1b2a06ec73d00aa1cec31783fd047a0eac15581a91976037417581fb07ae1e6c6f18cb710a6379a06ec23d07560aac0d48cbb011e0a2c06e464b9b3632b44e389f289d317c4067810f047a0eac15581a901b60024000800700aa17f426d86450e3e02c40fb883e816717c42f6873d00aa1cec31780cf0062043c11e83ab055606a406d8009000e179c2ef83b1028613a429585fd05a2191437b84dd262623c438f80b3107d13a60a18808819f036c00080550e7a1cec2f685df004e00a4012801d08ba07ac10a80cf0c5e0ff427485330d920bac38544e9876a0eac512831709d21f4438686ef0c96366a386c3b50756289418b87d10e72378c4b2864f17451bbe1eb82f10c963482274cd2b022633f222ec0550e7a1cec1da8926819f0ed41d58027004a14245128317005232ec2f885df019e037422e84a30f9e1f0414580f91b491176067801d00521cf402a873b000e00043178025004e1424512879701b632ec11e85e7076219ec23c80d109b6137c38f8559016210b40cc883f0ffa11748f281c70d7207ea0e3ce1104d6325206ec73d0ba236946f582d708f219ec92b40cf804a00a40138509144a1e5c00e873d00aa1cec00380010c5e0ed41d5831701b60a0c06784db0e3e02c441f82d10676488c12440db997608f4000800700aa1cf439d85f10bda0ed41d5870d03d608543bd80270052009400e862f0842037414182ad01be036c06782450cb648343d887b70f6a18e48f2920f10ca071c2848b8f062e1e5c26d84df0f861c7c2ac80b1085a10ac16887a106761bbc3a287071921071e2f683b5259a015439d85df038e1b242998a5516322c544d18aed02621ad469541c785d607d427440dd8ef6007401485ed0e7a015439d80010e1a07ac31783fd076a00949668027042a32ec3eb8ccd0cb619e433d863908f2037406881c70d921b1c17585090e1713a41eb8d15022633a2274c3b507620eac685811325b1071e2f685df076a0eac2998317038e1e5c26f8559085a0b444168804838f1cf439d87390e5e29544908b19162e2c5458989a315da071c1c685bb097a0b142a38327255a04c4274870b1a5d33362f885df09461f3c38b8c999b3e348c623cc4707ae0bac17888091c35311e2848a250f811f5e65d85f10bbe09143d891e50fae128c38b87fb83f2367a3ebcaeb0e722ba402a873d0cf219ec31c8479109a1f5c8fa8e148ef7000411e800719761cf42f885e70ff600bc9968023021e01343b7846d0cf61c5c0588cc513fa1dec56e470d80aa1cf439d83b50e1a009c00e89268e1b015439e873b0ff61c3431847fb847a015439e873b07561fec0d482ab040218c23fdc5f10bbe1294000800719760eac64c82b1198a383442f835f0ff6311c0584ba58be217b402f8ba50ee61082663cbc502d628fa65dcdf31bf237cc92486031ae532962b3833d25011a6e39e87390d35324622a8c9099430ed41d883ab1942115463c844f194337442288c88993b0c240a24c998be2177c1d584a905621c5a12cc00f04b132363eb8e14990b35cc23e8d6e990336e402a8283051e49846608027041d31f601782108e1b0ed4011870c98eb38441348d7e97fb012439e873917fa2d72636c0cd0c9a0122635c021001931a64b780c698cb1b945484c6180f2098262ec09d022127266e18b3d139236fa421c07904c51d463a8884298af01cc2328444989717c42f3846d08960eac15885df0952015439e873b1896282c147804d0c5e129c62ac3fd1861312e2f885e708da112c1d582b10bbe12a41da83b10e2e09ec625884d009a2e9c2538bf325ad312e5d389fc988f112c6de8cc5109a27f4620cba7186b180c6bd47498be2179c1d8827f08e61fec5058749191a0a3c63a474988aa09ac3a48dbc986311fc5fb4c2d805e0fe2614c275002a07aa60fc9fd198930761da83b1075638546c082691b8519f633e8c1d1ace09ac6364c1d84d209bc63a47f780221fda5bdc3d1002e11ca35dc7270d752d0e39e8429085611e407a8b7b0cf513b65a1873d048a13b42164c1b8e721be437d855906764a0260cc1951b8e0b5c6c54c1788f20942426c84d0851305622583d0967b2cf46de4c0f833a031a32bc657049130365d382ac98130a4c0fc4c0780460fe2602d20f0855300e99f877e9803491c3db4bff88962f6a5fec65d16e92d0e07a824690872cdc39e884316852cf66e187271b81210e32e8b3c906f038c254470d805e08ea274c2bb09d2) (q (ReplayFast.packedGroup 6 0x23e2f380d70bbe1604055805911e21cf465d8739011e11e433d87bb1c1a387c6de87ad03ed023e39e80550e7618bc1fe8cbb011e06546f180ff1a9d023e65d80d7019e037439e80550e7618bc1fe85f10bda18c411c8421011e37bc1ee87ed0ffe10a43b987a0832b32ec05580d70e7a015439d862f07fa06542f385df0b0206a43f6805911e21ce40e3833d0ace07de5e286470125071e1ee8d42835332ec06b80cf01ba1cf402a873b0c5e17c42f686310472108404787ff085210b43b98456832b01642538dc31a7603fe1ee80f98ace49b2067c0d7015607c402c8cbb0e7a17c42ef83ab094a0aac33d80f9019e1f846de40dd80b20ec413d80ab03e232ec02a873d0e7617c42f383b501720654318862f01ba08ec019841d08da0964650867d15ba247404c8b010576197c25e855f087203fa0cac0ab050606540f880550e7a1cec1da86310c5e0b5c11d8d6f083a182460c419581ae02ac02c85e70bbe23c42c08059076209ec05581f11976015439e873b0e721cbc2f885e7076a18c431780dd04761c9420e846d04b2328433e891d13422bfc04c8af116062c1458081cd09660b142a383270b5a162c1c083570799037602a873d0e760ed4318862f00be08ea067c05903e20eac155873d0e72037416b8b5916ba378c32780ce81f332ec5f7885f1989035e0fb80aa8167006400640ab80b232ec02a873d0be2177c1da83b1075602ac23c84a3094a02cc31c8dd90cf24b5c1418c1a816702cc6d38e15174e180c6c140b381f21cf402a873b0c5e18c42f885df0156129402c808f07621b8c0598ba7032a2e9413d87730be2179c23986e319761ce42ef83b107560d3c2c08199095e20f422b880681671cf402a873b0c5e18c42f885df0156129402c808f197617b41da83b107564b5c0598239174a10841dd87730032003413f80d701b20af207cc73d00aa1cec31786310be2177c05584a500b2023c2f683b507620eac07c92d7107e02cc00a806f04724c5a07cc059174e06543b9867c81b70a0c42640ab80b2023c65d80550e7a1cec2f885ed076a0ec41d586310c5e02ac96b80b30472108406d883f0ee6363c6cd805907560aac65681a908fe27f450540db8156363c6cd83ab076a0ec402c92d71976036c1558cad035211fc4fe845c81b702ac65d8d9b01b61154638873b0e7a015431880b3047217c431785ed0842023c3b940db8156363c39d873d00aa32ec1d583b50762016496b862f07fa036c141867b17f6367a06dccbb048a21343db847d241e367c215920d0c72369c2b38d3681671cf402a873b0c5e18c41da8d630476107443540ab8e7a01645d380ab0cf6483431c8283054e49a402c8cbb01b6307405982691bc6330423f8ca51a9d02ce65d80b3194a34ca06dc059076209ec65d80db0e7a1ce44268b0d16222c3c3268c8c81b732ec0598603263d02ce6b7847f195102ae5d38cbb015614fc0598603190902ce0558cbb188214fa055cba70d2e32ec39e80550e7618bc1fe8ba7032a02ac02c83b104f6023c2ef83ab0166378c1ee87ed0f661ffc21680db0cfa1dcc0e08d4f056205dc3b840b3832a0f0c5d3805901661fb432586031add02ce1d8827b0e721ecc3ff8429085a1154226855901660cec07a86fd183a036e5f282448167092412382b50dc209a440540ab80b249a2047ccbb00aa1cf439d83b507620eac0038001011e02ac0598059094e36e496b80270c622e9c3b7835f1962080413d847f03521d246de8c4b016102ce02a873d0e7602cc9ac8a248167015439e873b26b2015439e873b0c6202ac0178da5076a0eac0168317005232b465d873d0ede0b0c3e684810cf6367a055c08f1976015439e873b0be2179c318862f016600b4014804d07ce0fa41af87cd08da289433d80ab1992384470d8a9f052612045a540ab876a0eac0f88a25062e1cf433d85df03860b0c2e880f91a46331417880ab128902ce39e80550e7618bc1fe8631042a023c02c84a70166009468780db1b822894404850905d60f5a06dc51105e20f5a059c08f094e016439d873d00aa18c40f885f10bbe12943e68cb103522fca055c0ab0e76120419286b31b82386c31e920c811f1cf411e80b301b64cb4014808f01ba1dbc33d408f81b602cc0478d9b009a18046c5408f811e099412287b123ca015490440db8166023c06d828304ca09143d891e5047a0ec413d80550e7a1cec39c8631042a078435481f90641036e06d8025016608f41d8808f04f6099465d80550e7a1cec39c81c7040613a433d80d109da1fb4325863103c21aa4900464b80aa1cf439d91ee8b6b0ff41ee44ed847a0ec4047827f1976000400385e70ffe10a42259313015d0bb635482ec89d3080c65d81c700aa1cf439d87390be2177c251845d0f9e18c4317821507fa13a41ee87ed0f661ffc123842d0676156407a86fd1b4d13a611e91e10516311a22ec73d0e72033c5ae42039976015439e873b08f219ec318862f042a0ff41018d8f0f9e4a72101c47d1931071e39e8de3038e11e433d853e838f1cf402a873b0c5e0ff46cd823d05ae0f7493087ed0cf218e43d987ff09da385206dc0b3011e099465d823d00aa1cf439d85f10bbe0eac15584a50352037412287b1240e4794318862f042a0ff43fd8bfd17de033c1ee8de2819f21343268b58816708f41d8808f174e) (ReplayFast.packedGroup 6 0xa9c109472f8b420252392c1eb06da07b238bc52902951c36116861103d61c2e00082108ddf00bc98c46e180f2111223ac4bf095111c623a85e508e11b2e010822f04151ace30e8b9e8cfb01d414c80270c7a185c33e80a48d3715e426f469984662f82121c54b04851a5e240842c8cef1874017820f0cee098a348c0790c86187401788430cfb083c33bc25f071e1956195861e8ca7098c30f825e83870e5c0a085c50385192e2408649885a1d8c06346478c86318230fc36700b117d611686110c69177e0ea81d30042177a2f8cc6f0bce318a2f6cd3502fe336a2efc0110bbd179e0e781d31939177e11580628bab07540e7829901c50ed630c83b48ba307540e781d31382235405e89948b5b18741fb45898a9214fe2e18094829f0004903875723ca0f7c02181fb0a12053c175814a8a7715e4223450d872617040df425980de040c0078259015e0dce1b9931289db1b0c5b044e98a92135c29744af8b9a174c2ea86e70702215a253c52509b5117607584578b8a05041cb81be887f0dd42a1443988720204042891a887327d404188e687cf19bc34643b98d1a150c30f92b0876b00b42949318876315e426e43ab80e2097c1c8826086fb166c2d084dc86bf043c057435b84620c04108404980922ef2192c04916150c860248b7e85db012447c42c380922daa142c04915b1090e0248588836701240d941e380924bda07ac0492619025602485f480b30ee4024c059009218fc0f140938f221f1202accc71565013e0b68a22809301641df8055257e01641df80550092013631d85fc8093024c7068db9107601641df8055009201341419261051e1efc64087a91982384403b80270e4e084c00680e70612013c0288d2113860d6c628404d812620ec6dc804d067a353a026c059077e01542fe8049012638346dc83ab04921ec43d788450f2603d41218d21009a0ac404a404d9076024c3d48e110e4e0154013804d05d61b0428485112632378a026c02700b20efc03b800d00aa024c166821105a6079410a8d7903be013433e424380b20efc02a85fd061214ec16840f580b20efc02a85fd1c1a0eac15680958a761d42026c059077e009c0068773002a2d42024c4790126383441d8db900b20efc02a873b0e7217f421d804d2492383c0248ba72526498412287b10dfe02545b78b790f4a03d434c8e1116822cbc5944049812601349248e0f00b20efc02a85fd087610c441d8265048601245d3809580b21cec9499261012a20ec39d86e50d222db2024cc8900b20efc02a85fd086211e4706873b0e7217c402487271c221b1c36487a90a120bac9498d9b24c209445a78de30106124c086893a809b024c02c83bf00aa17f4218843f1af201641df80550e7a1cec2f885df076a013430486070956374470786310c5e09c411d837d184d024e0498059077e01542fe863b186a024c02c83bf00aa17f431d924a848701641df85f100e60054058806103d600340688045021d0336998827a813321fc2af409380b20efc02a85fd1076024c04c86e512f5026641d809301ea196c02a873d0e761ce40248099167a1b24066865f17920b1c3549242819b196c0248099167a015439e873b07560334156832508f218bc02a873b0d8e196c1da83b107560ab496b8325050a0f8c25340998cb6016439e87390756026406682ad064a2dd42188649169d03363d4883b00921c9c5d38320813320ec0248727012603d42ac805900aa1cf439c85ed0bbe0a0c145865f051e1b845e480990f52332424980271bd6084c18485331816137c286409980aa1cec39c8da50d920b1c17640938cb601641df80550e7a1cec39c83ab0bfa0b0c04c80cd0d921ea417582ad01264924121832508762dbc32f8c10864b1b845fe424390761c1c3738da1051607f43cd87b30ca6090a049c65b075603343d482ad0e76015436482eb107601641df85fd01320b0c1d8827b01261c5c1348d63051607f45fe86e72415033641d8059077e01542fe80990e4e0334190c6031afd033641d80990e4e492491340998cb601641d883ab019a012404c864f086210d45fc8b1f0f7e09ec6068b70858701641df80550bfa196c1d8832113922cf492480cd0092026413d864f05850c8602c83bf00aa17f43d485ff242249246df42d7886a17f2161c435163d024e02c84310876024a15ec46504e10aee2498448840711cc00b846c81b711e406d420184d609120fbc5bb071a4c420e3c65d0cbe21320d4ca2f153605ac5d740ff84d648ca06ec9cd14ae05cc52840d789ae15f2067c0bd01762132055c18f01fa2ed43c4404d8c1201346e8409998da0262049c73d0e72024c57f8b1d0c9a2c6a049c2650e7a1ce48f9869a80b301640678093009a02ac3018d6a819f024c924860100b201342ff8dd681571804049c059009a374430286091c1e49246bc408f803207aa02cc0cf01ba035c05581f100b232ec02a873d0e7617c42f685e70bbe0eac318862f047208541fe842111e216040478283055a024c0fc879f0f364a2c90787b307be14245c780ff09be24da07fc05901fe36e46a78195867a092207fc0590bfe03fc3e987c31b7d03fe12286551685024e39c8de3094e37bc6a1833d0ace2f1412480930f6e1934602408f81ae033c06e80590be21cf402a873b0c5e17b431882390842023c32d86452595))) (q (ReplayFast.packedGroup 6 0x2576007921a928b183496542fd85fa0b741654943805203924a0c60f081a18ca49bc22d0c65249e0ea81d1075e17cc2f4846d123702dc47c827a920b2b9c1ee48f983aa074400a80ae91e308b410848d58c0234f2468c1d5039e0ea407480e5004e0ab2461c509028d21fe0a28149005a14aa435c02501c9217e0ea81cf2509215e94585b4907f00a424980e4907734f43008d4c905b35041ff8c3a901718246c447d9839e074c3ec418d8dae1aa209cc6011c0104ae0c681af17521e0a021c1d5039e07440e98001105a010c00a812b11ce234447f880b024e257441d813912c205b42f8c5f11a7920ee0ea81cf11fe074c468814712be04cc68286091a2120e63a98c389017010c00a882d09d3338c1d783b3075213a2095c043002a20b41d983af075204ac67184e98c123362104c3610e2904ae021882d0412074c0e7899103a2261c00a800109d204ac4da816b0be104ae000801509d2074c0e7899103a2261c09589bd02da17c63048d30825713a409581130c123412274c4e90be204ac0898d108257074c0e88987039e051c0a28139137204ac16389ac8be3074c0e7899103a2261c4da816b1a7913a60e981cf132207444c389bd02da34f2104c043001e00544168001039e074c1048c4502a200d46888147028a0bac2f38509188a054468885ef076607442f48d8904760f5c4f68dc5024e148c27f8ace8413000c0008043002a003c30483b303aa073c0e881d3187a054401a8d05028a08244eb89ed047607fc07184e913fd08260e981cf187a05446828145006a0ecc0ea812504122b0c539823b03fe038c59284e98176329a104c1d3039e05141d985e7058e08ec5658a4b02d634c2021c043105a31dc1d983af0752317c30492e1002230ac090883a83cb07540e98215006a01ac615404383a2074c4c380431016074c4d781d511a2073c4c881e5134e082443581f1000217842f385f10616324c41f84e9107120fe0e989bb07f2144463d483983aa074c021880b135e23440e7899103ca269c0ff806b105a31dc4dc8c5f09d604ac43f801a9017010c00085ef0bc207540e781d305d605146318839042a01ac1088c2b0c361874649853318f614444058035137520e600081d3039e0bac0a28c63107e010c116882d18ee0ecc1d783a9107120fe0e781d3149604c44ce40438086317a0f2c001000607540e78856808707540e9804300d630ac4168c770bde0ecc2f483a9003620fc42e885f11860c5c30686350dae0792461c85f10d6010c0ea81d300d620b400d8c770002073c0a38139137213ac095887f991e0b8c4d641398bde17a409c486b83a6073c4c889bd02da319a42fc04303aa074c0358c2b18de20b400d883f000217bc0e785e9024e04940a88c63028e142442f8035159e0f5c27f852318f5217e2f781d50bd225744a082e30a0d21760ea81d3158a26bc01a8942907f20b463b80010bde073c2f481d305d605146318151059a0b8c0f2c507191e13ac4dc404398de00041d981cf075e074c62f804305d6051463182f119260b340f282e90c1a1b5c3644043842a000400181d5039e074c41f88d11322010c42bc2830176038c62d4043905a31dc1d983af0752010c61580111071010e021885d03e920fe10a882d18ee00042f783b3039e0ebc2f483a903a6049c092860925c200440f28c2b170a054427f8c63028e142429183d718f520ee019882d000217bc1d981d5039e07442f481d311ce261c01a89ed10760a0c41f82eb03fe08ec63781e503ea317c506879f02a204a49458c631452051c27f85090a460f7c63d483f83a607444c381cf13ae00040a28a110262318a41dc1d1039e275c0ea88e70002000c071883a905b000400183b303aa073c0e881d30032004c00b8c5f185620b447389d7130e054401a8c6313da051411d81ff035620ee41f89fe905b004c00b8c2b07520ecc1d7801925c220ec10a821b105a31ba41dc01718be048441d483f8176316a41ed1e503f520ee009801718be006400083b303a6267411d85e70226318a416c005000217cc3088633041e0f9c2fe40eb86620ca410840d78b3216f406b40e981d2001c075481f882e008c1fb480b920a04c446a48099b220bc468b4807859a1fee1b282d08a6b0b1425e855e8a6314d42ed85308fef0f041de83bf0b8612942f5852a8fc3007c0a641c383860b440ddc1bb0726070428f87e083870e5c0e181c10fc3170426f424d88ca09323ebc5f70fa7084c10882cd05a20e4419882e100b11f462a8854907f11f3e2ec85e5095109de13b805889730dc425c47cd80ee124c22247c5804e185c40f47c388aa10aa3e0c63b09321112187c02b061e084a3dfc61104211eee11580110042184456881ed0fee1eb61088395065201223d4c59d0a851e86130826304e60a5c02c470b8c2208b419a832f0e1607b23a4c2730c2208b41258ad1041a00041c781ed065201621d5c27504c20eac3a447978aae154c1ea47918c860e541c788428f13006497c844717b615442df859909820252121c5bd04851dc62e28b7c8e93005413a87490ee207ba3bdcc030e291dc61b280588edf18f412f47638c86191c12f839100b11d5e008823503d51d46008823503d91d2613a801518520cc40f7474589be13742a485328e7b17140e045ad805e16b239dc01104561c9239cc0270c2e) (q (ReplayFast.packedGroup 6 0x29fa0cfc1cf03aa23f41d983af033e01f4080803505d20784524419f875e17cc2f4828108ee07841e486328323073c0ea88fd03a227541d781270d3a0644538807d0502075c0f08a49006a0c8c1134185839e07444ea83af0bd2082454786af0d3e2a1409384ef02531804678409981321cb2066c1770143073c0e880cd151212d40e880cd143e073c54488ab0be602845e0868d02ae331c1b085970cb6074c4db81291786151c193833f03aa254c02a81c50f1616ec3968881110620841c384b305722edc3388b3a82af0ebc2f488310a8502860e980cd136e04a45e18547064e0cfc45581d1143e07544a981cf151207141d785e9058a12f40508cc70a8614d40ab835906ba06040c28b8115ea4d8c0198035159a0784388827b030f184496e4157833e12f416283cd0746060c0c3820725d603f40ce8156833f0b140cf40a1858a151c19383610142067e0d381a503420e8c10392eb13fd02861b08597097a0b142a38327079a175c0d1819f049e03f40bf80a082530cfc06681d3136e074450f81d512a6073c54480550bde0ecc0e283af0bd20edc0948323063e2b345c0862917821e2c25e85bb06a61abc2c7862d198e1ac45d685970a8a07da1a9c1d3136e074450f81cf1512071434786a30d422efc66385910a821dea19fc1cf03a21cc43c54129819a14d41db812903a626dc0e88a1f03aa254c0e78a8900aa07141d785e907464c0461c820725d60d4c99f847b175a0e7456680350d122efc19f86af198e189c2cb8405044e2f040eb84bd0c9e040457a807d05010e760668535076e04a41ce4535839e2a240e884b5871a1e2a1dbc1d1019a287c0e78a89075e17a41ac8361170214d4663439d83a626dc0e88a1f03aa254c0e283a306a618b45d64353a5d6081c2a2870e867f1a3c34f8cc70b2e1c52094c1d512a60b041628acd0c522f02066c05503aa073c0e281d1131203340b58355120e04a42e485d30b9a15042a2854715562a5c558833f0f160d4c1ce838705820b14526862b155d0e760e783230c5a29321a9c5ef0766073c44188770e561ac42c7868f0d3e0eda19fc1cf03a216da094c1cf019a05ac02a81d1025229343c58989064607540e7816b120e0b0401a8355038a17cc398838106a60e1c1d1817f1106081c08085cb097a1cb4557865b0d1904a60e780cd02d60754483898900aa07140e883af0bd204a419f839d06360c9c18f8a79156229d43148aaf097a1e2c25a86b10d862ab42d9872b110220844cb85358d421aba25ac1cf03a205ac3c581d5120e12f41aa85ef038a12d45b0899715661bf43478e250e2a21cc43a8b8d10421ca429a433f839e074419f85b787021e2a19fc0cd02d604a40ea81cf120e01540e281d1075e17cc2f4833f05720b145338aaf07ce1a34315865b0ce22a5c551878b0e0612ec2db85430e5a265c409433f819a05ac09481d5039e241c1aa8989038a30e41d18753040e1c3c54b833f0c5a2ac21dbc71515650cfe066816b039e26240ea8907038a04a41aa8c390ea60e8c103870f152e18ac55783b70f920e1c43b885b075e17a419f86af0d1e1b5219fc0cd06aa05ac02a81cf03a20ebc4cb8ab3080a1c5434a864f14ea03740f0827b047a0cfa387c037097606a60ad817f020104a60e787370e6a2abc3148ab0819b26240ea81cf038a07441d785e913be23b41bf81a9147e1abc06686a10d3e283c51c8351063e04a42a08c2106a627bc3148a3b058a30e43a9815b006e18b45154353806a0b0441c815a819b07440d48a3f131228f4193854703a228f439a85e9075e150c357868f039e277c1bf81d511da22440e285f310621b54346885b14760b141c3835306a227dc50787030bee190406641a9839e07444ef837f13121c141ab81a9147a0c9c2a386fd03a2073c02a8e130f16073c0e889df0b761ccc0ea88ed038a21f451d82c5097a0e1c1e6885b0e1e1b5243ec1cf03a2277c2dd873303aa23b40e285f30d1a196c396887d1102220c97783870daa0ae43878a07104219c42598a3283531c144c486fd00aa384c0e881d511da073c4ef8a111476193432781a913ee288462c8037006a28ac31689ee944307542f985e903a62884511862d083a4a3c0314a2383aa0ebc0e9806b00ca08e45774a21803a007c665819d1a5928460e881d511da074c314862713de01ac01a8c588e0318e43804a0d83aa073c47e82c51515282e0e781d1151a05b4510404f839e0744027498f839e07440e9898502da263a4ffc0fd02fe055a4cbc16b0b2e2aca4c4c1cf03a2074c4cb816b131101560e781d10f1617a41d786e30a8601544ff81cf151207440b48a1e80ab073c0e886eb0dce01524ffc1cf03a21b94027c04f151d27f62f085f300ea01e425449f5802e02ba4f9cd4518ce11546a649ed86520c5a4e4c6410af21c0a4e3c115023a3e124e2c59f2625270e2cf8372839307240e6808693830ccc2aa8166937b0a6410746e18c861b8227ec4fb09fa02524ddc63d0542098a324c481052619224dcc3f909824c624dacc69049126be22384bf089126b616f82ce934f103c60349a185c61ab24cec29d00b111ae00b846a932b0ca4168499188ca110a4c3c63f16c919561c781ef0caa07b207cc47d01f2478a2c4c4bf06fa137c2c484dc92f713c497d49658c7611221eac3bb07a925861a4830705a1) (ReplayFast.packedGroup 6 0x1fe427c8cd301b3045c5b440cd8dae18ba059c1d1009e353405981d50be617a406c84728167013c25680790c86111c07d8d4d0c8e190c4218079077e17842f980df1a6a0a64255802f019a17cc2f480b281bf17cc32188430c8e01e41df85e9075207c415980df020202ce0598a34820307540e883af1a620a0405380dc81f7190c42184ad077e19d42fe40dd8c1234f206cc709019b180c69840a189020a3c4264055819a028402a804f039e212438186fd1aa218fc32080dd1522197c06c8a5e81bb073c02780a1019a21246a883af0e06190431f805503aa0ea41aa80fb0b1a03744878101056202e4055807d00fe09fc52d41019a72073c1d78a6f051e0a2c11f8ca31a6a296c0138ad104f5037669c8d451a9a03746a840d99aa2197469c8d4503aa073c1d482b101b2240c468806f18ce27cc08040d987520ab41588d510bd20ebc35785f70d0217842f984a301b2055c20689410c5e07fc35082ca82af34e46a28d4d03aa073c2f985e91a7a11b4493844f1202319c080c07f038d03ee6a68d511a7235140e78ab501bb197c32e8a7a819b073c0278d5d01ba03340e7804f1aba03ec06ec1cf009e35742f483af0a86040204cc28303aa073c23c80988143013c0e783af0bd202842a18d5d01ba04065598a8f0dd62ae206ec1cf0142013c6ae80dd01f7319454440dd839e033637486e715690286050804f039e17840ea83af0be62124381868d1aa218fc3208a8b154a34e425184a90052033453480e3047e01bc13f8a58819b35146a681d503a20a0c06c86850896113c4f989f51a79028602781cf0be617a41d4847910921c0c3468d510c7e19045578ab70cc6351453484250562028454e409981d20262050c47300de234202ac04f039e07442f989d513be223402a89e10d1a055c0504055839e07444ef89d5009e0154050c9e50dd21bf46ae4055839e07440278d4d00aa35441d785e90a86279c381865f0cba18fc3208d4514f634e202ac1d1039e0ebc2f4805513ca21242a14099817e328a02ac1cf03a2277c4ea804f0e0a1ba43808d5c809f07540e781d100aa0284027817902e6236c06689e1058a12f407d80dd0cb61e2c1c0809881bb03740c880fb03a20284027817903aa073c0b988db019a278425e82c50e6e074c4bf80550bde0ecc1d785e90d5e27943c5858b06ae0e0408085470c1a163c4f1419181f60744050804f02f207540e7817311b603344f084bd058a1cdc44681d312fe01541d785f30bd2037435789e50b160d5c3c586fd0702384c70e864d0cba27644ed81010a8215144ee89d7079211b421885fc8203073c0e981d112fe17bc0e28775079a21e418d83270e56274c4f186b116c1037607d81d10142013c0bc81d5039e05cc46d80cd13c212f4162873703a625fc02a81c50d1e03744f2858b06ae1c5443a88210a82151c4ee89e30d4627443c5831f095d037634780fb03a20284027817903aa073c0b988db019a278425e873703a625fc0e280dd0d421a944f189dd064e151c2c389be81bb17a41d7854301f60744050804f02f207540e7817311b603344f082c50e6e074c4bf8055038a17cc1d489d106a20c7c3c58703070218fc32083a3070e081c441872d0cbe273c15880b901fa01f4239827f13b2020c06e40fb814207440e7819e819b02840e781d1033e0284027817902e6040406681cf03a222342f9868d02ae27941ab858b0e66075446d81d312fe01540e288210f0a21d43d587c70e2a03ec4eb8037080e0f0c0c889e30c5201ac37e8c5883231a3c0e781d10bde17a4349850713b903ee34781cf03a222342f9868d02ae27940ea88db03a625fc1d983af0c4e18ac4f189cb0d2a00d416080fb14fa2742080c1cf03a607444bf85450a8e275c31389e2819b013c0e780a102f205cc0e8888d0be61a340ab89e506ae1ccc32d81d511b6074c4bf8055038a172c25984bb13b6275c33886270f16273c4f1838105720c9c564404f814201540ea81cf038a07441d785f30bd2263c066889313aa23f419f810114160c9c0c885cb097a12cc25d8a8b150629fc34686710772196c3c58a5f009e0e2c15c836115910646050898f0202282c2a38327067e073c0e880cd13aa16340ea88fd00aa07142f9878b0b5e20842eb8881049e4ccc0d0868d0cb61cb41cf870f032229fc01a862b14910686050898f0202282c2a381c5039e074406689d50b1a0cfc3c585af1042210442c832703aa23f454586d50bfe1d9a0c8d333049e06a20c2c63f0bf9040619f81cf019a02840e88191020206140cfc5af0f1504060e780cd03a202844c780550a8214f42a28a85150e29fc3c5819f0c4e28340e78a8b0322075447e85e1075e17cc1d481d30c5a292401a832302021db4103847b10820894113855f03e2075c32d865f0cba297c54182ad05660f8c4fe80df0946190c3238703088e0a0462c80a900c5067e0e781d511fa07444ea85f30bd201f4040880f150106460e781d511fa12f425d8a8b0c4e29fa0c2c0a1039e074406689d50b1a075447e898f038a20843bf85d710ea1eac95792e9049e4ccc0c28a8b0c52189c5248a7f05820c8c38741858142073c0e880cd13aa16340ea88fd131e01542f783b3075e17cc2f48681058a061434786af0b1e013c30684050c9a193c54080dd03222a140cf8a71063e0bcc387807d101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166428342f38a26105417944b5894a16fc2e184de89670c2416644af86160b32246c33d23b911ee01684150a320fe2233c5990b42111a22cc34d059d0d5e2bc835708a71624224444d8046105c1fc443f8a5210c601683f8884b14142f18502880f119c04a440585162ee2092c7370249054e0e681528643183c19043b980f21d8a1dbc6770d650e8e3c48444835b12fc0d6418b8cb6062a1cfc63925690e7634886b2819b1834066439b804e26f21c5c41b12f50e2603b883e870301cc4c8437f8cfa1ce21adc60d06b50d5e31f853a86a701d42ea43518c1e20721a0c6150919067e015819e867f01d44dd4327805a1f6218fc61d0ddd0bfe307881e85e7187461642d98bbe1eea162c3bb0f2d0b062a684ec8573169c21f424f8c86210a113c02b05fd08961df92be8413112c222420786ea07de2d18542838f0ef496d41b185ce07a20d6c4c107a506a6242829304a1069e1a1899c834316142ec8582833f186c18a821283230c34166415982b20bdc9aa8776831f17dc22f83d3098211120c5c1f1039e07441d480b905260acc4e741798b2e1c620b9c6710951054e16284bd0f79049625e873f0ecd04060e781d30002051a07bc073088d037e91781ea81b707540e78aa312da02ec5ab40d98a42137a059c49912c902ae3d9824881331c9c360405589f21372027c1d5075e17a40278099024a17cc0e880d903aa0154132804f1a9a02cc69c82691a620054056807300de1784055817903a2015413280d903aa013c6a680b31a7209a46988015015a01cc6a280b7089610a43fe927700de328c04c894d047e0312055c1d1009e036402a826503aa35340598d3904d234c400a80ad00de328c0398d450902036a02ac0d900fa0264059805503a2013c6a68c2303aa07141d781d3015609ec06f844b11f201cc0378d4519461134229844f1a7a040447688d712a603dc1aa837f0316063c4b68783255e16e423f8ba90efe35040d787d502a630ea080c3af013207542f481730dc6150c0804173809e074406c80b3075e02ac13d80df089623e40398d45084a3534229807d013201540ea81d31aba062c47488d302e625320c5c0b3075e02ac13d80df01b2112c47c807300de17842f98179909212a20b9c37f0b620d540c78783175204bc0d740df875e026402781d50bd2037c092c5431aba03dc080c1010dd21b944ab410192aa1bac4be40fd8be617a41df83bb08d903de0278d5d0bd20ebc2a1809903aa254c4bb86e712f1037e06f8099009e02cc69c81d50be6212438189790d1a354431f80fd12e9037e37180ab01b202cc1d7827b00fa02640e8804f1a9a34e402a81d501be239412380f70f5e0d84424870312ae209c32c8d510c7e03f60e38d4481ef07540e888e50b1a074c46785b10bde17a40c787830f3215a42698cd3024a049c49f894f05c6140206fc0d9009e07440ea80df1a8a029c41d40df81660ebc055827b013203dc06f81d503a20ebc2f4835706a223bc47182e30d5d037e02a85b100aa0dfc371804f01be1e3c3d3834081bf013c0598d3900aa037c0d840f780aa0dfc37180d900fa013c2c68355031e1e0c3e483408157036403e8099009e07440598d3900aa075405b89191246237c225837f0b6202ac2c68355031e1b8c3c18ba90f3206c42b580df8142036e4248d5081b3026402780b31a7235340ea83af0be617a4633827f04d6036423989f3123903660e8804f013202cc1d7827f1a9a34e4633826b03aa246449180ab0dc6237c1aa858d00aa16c41bf84230ad620543e58340815707541d785e90a86357437489248133013c0598d3900aa35340ea81d3013202ac6a280db0006001c039807701b2319c6518c3b04d6116405d80bd00ca34f412283fd01ee1ec45fa8d4081b7112c0ea81d1075e17a4223863f0a86357448d8d391a9a07540e883af18ce09fc040826b071227dc37289f881b301cc03b8c6701e2328a055c44b1a9a34e40ea81d10846113c4f98d3d016e005c13280af00de0f4c65180bb048a1ec43db9207241e01bc6518017081a2d546a0409983a2013c6a680b31a7201540ea809904ca09a41358d3118ce0054056806f00e6328c6a280bb017a07ac21487fd23ca08b410a81f91a69026602781cf016634e402a8d4d03aa17cc2f480d901be3514239846d019e01f4651806f013230ec00e885f01b6038a04ccd39019e328c0ea81cf015610ac3fe8805240e47943a382450506026407181ab0052009c6818d411a6a0f741f08039026e07ea055cd390202033c2d885ff1aaa02ac32c858b01fa0dfc1ab86e903620b6438a40fd9a72033c65181d5039e07440e99233048e11e404c87b101d2234407291e5054e009469a8d0303f2044c01a82c103162612055c5b118460ecc0e883af075203f405587690b1a161c2ad8ba916d206c427c837f14350406414882b241e1d1c2148099048902ae0e281d103a612f407e8769176a2ea43c381ad0362054c1cd837f0156261206fc1d1009e353405981d5075e037c080827e82af08e403140df809e353406f81d503a2040605388d481f734f42f785f3105a108402140df81b2013c6a685f30bd211dc2ff86031aaa34c400c8bcc81b3013c6a685ff1aaa180469e86031a621fe466983a9075e0ecc27c80d88167013c6a683b3075e0ea405985ff0c02180c6aa8d3d1a62) (ReplayFast.packedGroup 6 0x36a4eac47d090232d24e9cc01048903f607e8ccf0232334a4e8c48507c121ae0ea81cf10d5272e321885e87df17842f983ef0c2612aa4ddc5e10be6183c4c8c60b09551b4e0ea81cf0da50fc61df899087db12641564139851207e207ec113022a340a054c27b012e0f0c49389bb01fa02a42f785e902720fc422484dd09be141c00682e307da0b3409e814312f51b1602783af07520d3a1f8c3c3124e17bc2f083af075215e41a782cf05a20b8c00685fd0976050c36283f10a6504e609c8117025126fe4e589bf199d272e4df81171a3526fe08d811319d926ee1d783a9086a18fc4dd46d395261b4c49680c111fd1b4e0ea81cf0da509ee1d7827a937b17840ea81cf0be6009c07180e5054e128a4ddc34f009d26de1ff8bf6935f26bc6f28cb5014236b24d7c3b3039e0ebc1d481d3132a36ec96b8caf1a1a12041498855135204cc5314995932a330c6558997851611f4426499588fe028442682891b391c5e0168716932300745ee498f8b4214024c4c2db059926162e1852e840b0814166497f85c61aaa42dc39310b50b06160863082c725b40b1497d8032187c0f747fb86161fec25745458c3615124bdc4df09ba15242e185328a5b14b4357856f0b4613724bcc533097525de03b80ec92eb14b43d4890f0a8525b62a7855509b525962a485a30129255e31c8ac692ab01cc2c04953872a0e4416841bd872e052c0de494f803e05124a6c94d236e159c858494d8ac6158485d493f80e60032492c38f062d248e2fb8632923b1344086491b80e209d412d483b85c620ea48cc5a50a0106661b78198921f13dc26e4461865211823e9c5f900121f4a480c28b03f1037e00080de8a770ca42cb853b25650c3e152830e862b0c540158210853f0a7c02c48fd91fa158c2b2919891fb468c2b3919291df23bc83d90710ac241ba477d1290ace159488d48e586a62b1a471c64300f20d1c14b826291ab00ac0a248ab803207b2375c6eb22c242142b3914e8dd71bac2b2856121051bae375908e8a0b119c28248938b3610bc2c0489180f2190c12f488d8b361602441c2e303d1129e2538525061a0644440c7e110fb27040a4487385f200ac43982cc90f30c2c30d86cc90eb0b444f682ce89d71ff4273c6ff0f49139683c872720e9138e271913d2286139c7c944e389ca138c7cc44e589d613948af487385f60ccc0a248698a6214bc2a583f690bf182c33f485b872e0b422dbc0e30b6e039a42cc027041516ae2d5819890931694989484380560c241054841837e03a241fc00105c60b3441dc655059d20e626d8001048520be1ca805887cf08b40f6800107ce2b42415c22d0c220f9c1064829815e1314068835e904f00b428c81670289114e2fb8453088d14162a48504904316642a485bd0129090e12192fa903f045c7c8481d88a210aa40ac329065e1aa2121d2f904861372409c5bf01291cbe97d83d30a921cba407c411166a18ba3f5c46507a51f668ba829322611f2e144828f22b91cde30091b8839b01e48344125839a04920a9c73702a50c860168320814b01d4052422b804208aa36ac60f0da90d5e31f83568f07186c3c147c987824b722ebc0290bad162630b85888b2f19042cb447b80261faa226c60f08f510fe307844c86ff186421f435386fe009c1a945e78056179a3e3c00f0206007403347bf877e00a45ee44b7877e12da3dec3bd23e11eee3009112830b0efc0c2465f805e0d4c03a865e8f5b11dc22147ab810601023d3c4cd0d191e661df8611030913b6308823309d90296320861101490eae03883aa8f2f08e400881ec8f1701d41304789800a00243424761877e380a14ac49305290d2e3b0834a8ecf18047d5434ba40e47941ee876703f102961a98299014a0e6c12f834b0462187a3c3c22d0f7d1e1687b864322391e0e18882a304251dfe31d92b48ef718048c146858c221a123bbc6d70d4d1dd631d868c8edb183411247698e4e195a3b3c215172d1d8e1448f408ec31a0433447538c0a3e2a39fc6011fa51cee2288ebe8e6b180430490e68e5b0a3c124472b8c0a472a394c6051e911c663028fe68e2b181484d466b906a19aa387c6010c0a4172380c6051f3d1bbe30290228dd7158c8ac46e9851621a2372c2eb02911b5620a86dd0c5d1ade2d2835e8457177c11543b7853618f41db46a18dae1aaa34fc28b048a208c0fc469d84ea07ba34ac6d70d8d1a4e32082628d23159c21542078d56081c354422b8e762f9c115821103da0e5407580588d13127c17f468595a208b40f687ad03d519f617881fa8cef127c153867a8cbf0a641db46598d9e1aa2327c2690489127624e848f0129175e293849d2631175626984d4879714341e545d388aa487c3b0842a8b9b0e4c0df45cb88fe48fa2e4c26b048d16de2e381be8b6744dc1378eb88b5f0a3c24286b6815b040c05645a987fe0f722cbc34d04c116462ec85e50945162e1cc81be8b130a6c10945878a160f822c2c0ad016216a498945838b7e2f7a2b5c073080e025424384448ad302b441780b48abf07440ea80ac8ab715242834545861608322a0c36d06ca191a29fc4cb08d914f6174834d132914ee1ca804888c30e3c02c440788c2101a29ac3ff07bd0dce1b980b08a0b11244d7853e8a0717642ed850689df17942f5850689db008410844bd865a058a25dc4db09be)) (q (ReplayFast.packedGroup 6 0x4ba1dac0970bce34942ff8d1e840b17bc04b85e70bc214cc26f8559040a327c2e58d16840b09ec2f780970bce178429984df0be612942ac85df076a17442e58c4d02a233aa0f3c3c1012e09ec5b982e3059e08140f385fc8ce70ebc00a827e814300bc050420d845a184410642c180160b02097c11319f5028630e88f0812f04bc04b80a10016182c95889d885830b042fe464d861a051204bc0970c1602820f0c21503c22e1c0fd41319b2236146cc86bf1b450286097813104ca02822d7c2891b75028600380a1039e074c32681470b5e14246c88d851b3a36343ee880917d919360ea81cf0bc217cc25183a9055a03a4050864d0fb6234c3398289051e3672339c007000607540e781d3048a26a44988a630f62481c1ee83e107fa00dc0998065186d19363268ddb13aa3792326c47f090a37d22d7c1cf03a605140a382eb0a1211746dd81a91b5911764308137a3ce2432050c1d5039e17842f984a307520ab40748cb5198632bc65c8cab13aa0a2c09b89d6812f09ec0978007000604c413285ef0bc207540e785f30bd20ea40e986730582128c15680e90142051416682d103c20b8c03181e709be13742848507012e2f6c1fe89d707660ebc1d4845d0b5e4b640898d088b5f21843d8920707be234a22ec74d1b75025e1d7809704fd079e37b89dc814304bc33982c1075e028426f827f075204bc00381d3039e051c0ea85e10be604c425182ad01d209ec2f489550d1a1bdc16781e10c660ff422e8cab03ce367222ec1d5039e17842f9813109460ea415680e9025e001c4eb81e71bca1174175812f000e079c23f8dbb05120dea22ec1d5039e17842f9813109460ea415680e9025e001c6fa81e719710b062f083af0bd218e413f89550d8902860ea812f000e0ea415685e10be604c4251845d0a120bac339800304f609944ee82c1058e028433a8db11bb636446fa8289090a0942160c5f30d1a0b3c0f082e3058102861d482ad05d60b1c37a81ed042a19d44688d851b3a36346cc80a113aa16bc404864d16b923460fd879f0f364a2c3d987dd10c236b233accc3195e10146554673825e002c2fe412f826217bc2f081d5039e074c468812f01fa00940d5886b0ce619d40a28147061a23e6922852a91a7344c0898ce68fb7278c68646e58506305a09bd29f026b073c0e9920723ca0f840fe85090dc904be0978cb9135e36441448265048a04bc65c89af1b220a240988ddb07520aac13d81d5039e074c3d8920723ca24340fc82eb042a04d46268137029214241ef803b0072233209bc9e11a2d04d60ea81cf03a60044035806307fa007c1ef8d17026a04dc4c6412f84f604c41d482ab0bc217cc25289af025e0d5665181e5822a326a097c26503aa0744097847f1b1a218414487b7241e0d5447087db03ca10aa3edc3af089623e413f435590c21edc907828908fe073c0e880bd139e0794215844b010223e463d41e582e23502097c265025e0a340f29233109a0a240b78d3483cb0a340e981cf0fb6099422588f9010231bc63d886105121ec490391e503c90a360e781d1140602ec4ed412f84ca07540e781d103a624c448188d311d20a241468d8d13ce112c2ca88f918de11446c4801907a60ff41ee87ed0f661ffc123842d024204bc0b483550b6204aa4f3d23302d634d24d7c1310bc217cc25283a9055609ec1d981d5039e07441d781d31b624b5c6d68caf08fe26bc48188d30b6a0054057844b1862215421483fd0a1204cc3fe8d0d23ca052417581fb042a00ec0358c42935f073c1d781d30fb609fc23f81d503a2074c00a80af089630c442a842907fa00dc3fe8c4323ca0194035801f042a343409a81fa932b007c03245b5875e09fa0f2c1f90b6a0792468c5e10be604c425188d107520ab413d826503aa073c0e883af03a609fc4938015015e0eec225800d135e02846ed8d911bea32e4242829310c226a44988a630f6204bc9038d1707ba007c01b8c4c8143265465a80a11bc926be1d482ad0bc217cc25183b303aa0ebc0e98db11b764b5c6d68caf13aa26bc1498c31003e26a44988037188507d63d891e503e904c64ee8131103227966a8811519e927762f083af0bd20ea44ee49e38226337a4f0c11319d524a65958929017a29724a1c1d5039e127c4a149d98bc217a42bd86c482630ebc4ec813113bf01bc13f49dd869e16040274131826227724ecc13113b20ea432d82ad03aa073c07189dd9936044c64f8327022e32f24ecc02d0052275e64f83b58226326a098c65b0bc217cc05c84a902620ed44df86190a420fcc98c8007075e1034493827e826317cc32d89d70d1a04c24ebc5e10be6196c05c84a907520ab413281cf03a600b4193814505d6079c167833b13ae036c40489d903fa1e6c3d982411b6236d42b18d3893b336446ca85631a69275e2f085e90af9079e175880904f609940ea81d303ce0784031874d048a1ec43db91e5241e0b1c92c804f1b22072e2ac869682630ea42f0865b101217cc05c84a9055a09ec2f783b3039e074c18b81cb1352298c5af8b2b026234a435a8b5b1552163a404c3b3075e0ea44eb474d8bc217cc32d80b909520ea415683b3075e36c462192d709020a4c3a641cb87660ea418b81d5039e12040e58dfb10122cca4ebc28f05264b5a3a6c1d503a626a44988035157d036e0ea81cf0e9a) (q (ReplayFast.packedGroup 6 0x73c2848147005a052418689cd0a1604746a04093a462157a042c3a9055607540e88db5197a313c144890d0f361ecc124811f014e02a46e5403f8752179c15585ef0bc20ecc0ea81d1075e17a40e9803f0002040413d852b012611ec008800f09fe09e404282511b6a32f45d88ced1aea0a241338ae1133e049c4f8423f994e18246594093807e17bc05b85e7076607540e883af0bd20ea404980a7002a13fc11f83b304760ea4155835f05ea09446768d7504360e141448cbc870b07440e98ac11336049c4f540938bce26fc17a809306bf313c08e8c3a85eb0ecc1d783a91b6a045c6704093807e0ea42f382ab0126094408f42d781e2099c48b411f876607540e781d1075e0ea465e8bb116d20a2407888e102d623da049c1cf03a600040a2812d076607540e883af0752024c65e8bb1051203c446688e111ee24f40908169023e16ec1c6878f035d024e175809284234b843048c788127045c09b8c9a810b202c6b0403f8bce26fc05b81d30bde17840e7808505d621fc4a781490a521e34168833b007e310c624809307c216d433940938fda1ecc943403f8bce02dc0e985ef0bc2073c04282eb10fe253c0a48529028a0ea4155800706be1e340ea83af0be600fc6d68c7b051203c4049892d0842183416b8945125e10ec13f821081270ea415582f4807f179c05b81d30bde17840e7808505d621fc4a781490a5205141d482ab0f1a00fc17a83de807f0bac0e985ef0bc2073c43f82d1067602dc1d485e705560524294894f028a001c1af86b1012600fc17ac3fd0fb60fba049c7ed0f664a1c639403f8fda1d943f48755025a07540e880f1007e010419181f30186031447085b9070a05a40d7809305e916be10d81de810b179c05b81cf03a60214186827b0e2e253c168833b0b5e32ac65785b523da330a2dac3bf0efd16be1d482ab000e0d7c2f783af0be616bc210860d128a0b5c31d843b04fe174403f8809191516be1d482ab07de0f4c2da842f0c26174440485af1b3917460ea81cf125116d61df85fd086a0f4a1f7c00706be0efc2da83ef087617f22dac3af0da604bc30682d704fe01fa16bc3bf05ad0d7e1df81d10be60d7c21a813c810b0ea42f382ab016e0efc2f785e103aa073c0e885f303a621fc0428073014e02bc006804b015210bc01681431b5236246598c450842174414486d3006e24ca042c5b50109094608b811d19a508fe6ca811725b102160e985ef0bc2073c43f83a90bce0aac05b83bf03aa074411f8cab18de0944217843d001a012c0a18c3f01e223ac490808512cd09461df85e703aa073c03f8437001a012c0a18c3f139e03c4509896a847f074c2f785e1039e21fc1d485e7055602dc1df823f001a10dc21e82510f1b32f408e8ca284a301fc05fcc83023a319a03fc1d5039e0744108878d017e2b7403f8a00817f02ec05f8a98847f0ea42f382ab016e07540e781d1005a007c0a1823f195e31cc62189cf01e2284c475892112d602142178966847f07541288cb518b630bc4e789d5124208fc133895117d2329a4eac1d313aa268c01b803507ad27560e8823f04ce01fc6538be91439273e0ea81d1140a24cc03f8ae284a307540e781d105122814532893315c602f403f825118f5273608e8d58816f17842f480b70af926fe6ca811719b502de05b89bd9a8a045467540b7816e26be69c811519bd02de19380b7132b350449ac11519cd02de48f81cf03a602dc012814505d6051c26b8509064e15640ea86e5000601bc2ef8995126a03a24cac28303fa1e7c3cd928b241e1ecc1ef842b07fa4bec097820108a2373a372c02503aa073c0d586e501c9247e2f3890399b6045469a40b7864e073c04b85e70ab207540e885f30752074c25a82ab06aa02dc6c68d3508fe172c2848101028e001c00f855f187e31bc07888e902d2240a05bc3270ab207540e88289123e2634215844b042202dc63d498d8ffa20148f2895b8e8e25664868867250d255619d82d0923f156423f842d026a1ff2478cd8d026f04dc94340a983aa07442af80a9015d234e0ea81d313292346021881983aa074421c8a2712b201fc57d41878782061a349c3a925ba256c349442788fe1f7491d84268fb70f4c21a8944879f0f3c26e474d8c224b2a3a1c74301891b160ea81d302af007c00881568ce730bc2428c52831736346f285e103aa07442f983a9196a12ac15982930316238405e8a028c9b10341ea437f881a0dfa2efc1d503a6018c032821507fa0f5a1dac1d503a6004c20e8064858320644ee428d997232bc3418cbe84f7073c0e9864c842307540e7821104f60a3404288f50182245a146c1d5039e074447080c111b509ee0e781d1010602f404089cc84230814040828c840b07540e8891f010a23a2097c3b3075e0ea46158c7b07fe31e204bc097025e186c13d822d040a0c2c1084205840a04bc004839f13b908161028097025e09ec2f085f30752128c16082b1045a1512160c09703aa073c1d7802713be0392102c097005e04bc30d827b061623c2097c097025e09ec102812f012e0ebc4ef89bc840b009c1d783bd12e609fa097c097025e187401783bd04f60ebc1d48205041e0ac413f801505820032102c097045a09ea0f3c481051e1e92097c0970bce26fc04b85e711a609ec2f780970bce178429984df0ce6079c10283b50a22) (ReplayFast.packedGroup 6 0x1fc037803f039e013c0e98007028a0bac2f3833b01020c9c07d89af01260d52040c9af026e1e3201ac03518be00d408a8c6680ff179c01a8085012e00fc027833b03a601fc186827b0e2e0004012855f18b631ec6378c7f012631ca03fc5e7006a021404b803f009e0cec2f785e1039e074c040807f0abe31ec6378c7f18e6024c62d8025028e00341e0852a80ff020404281cf007e179c01a804f0676074c0008101028a1424175807f002e249a040c03501520ef4193802d001a02fc00b83b3075e0ea404080db96d204546764081823a17c203fcc7b18de31fc63980930dca316a01ac0850bde17840ea81cf0752074c03f8025028e27742f3827b006a06ac156860b0c72250c47c4035807e013c042807f0bce00d40e781d3004a0514163827b13ba051c2f785e103aa17a4001800b11a6018c20b841d266a18b429586f505de137201ac1cf03a601fc012814505d600fc027833b006a0a0c4d78081240a30fa040c3a9006a0ab4042807f004a020413d865b02622772040c9af006a0a0c05481cf03a601fc012814505d600fc027833b0102099c10d81f5048100d6042807f0152025c01f89af03aa073c0748479076608ec01a80819a62045466b403584ce020401a80cf9876030608a8c32806b07540e881d3043617b446f803513050206027833b03aa073c0e88abd148e27a4488808102da48cc6a2407f810a02a404b803f009e0cec09683b3039e07441d481d301b601fc6178ca7195e179c13382ab047632ac123821b0f5e2af452389e913322aec3c985b102ee1634143812103be0d64095407f81b602a40428097007e04b41d981d5039e07140e883af0752074c2f382ab047601fc61292d71886359410d80f1122a237446488f3122624442c6835d02da16c415a8291025606bc0aa894a80ff02a41d980db0bce08ec1d482ab023e01fc0428097007e013c19d81d503a603046b08c3d01260a240788d6d1226233401d840d125903060ea81cf03a2099c12387b70ebe030461f8289122e293c4f88081019d030613385e103aa073c2f981d301e20b5c04588f511962444060844b040a00ec252840d1031036e06d807e823f01fc0548085012e07541d48db1197235c42f382ab1b220a2416b8c4d01b7004c20e88d280ff02a411f80850752179c15585e90be601f423780970bc201fc25282c1095102a62f381d503a6055c04280a9012e17bc2f085f30bd20ea408f80db07b210840938001004a157c15584a508de04d4097807f06a904d640c86d318b5049e05485f30bde073c042803f023e036c1ec8421009e0ea44ee80970bc207542f481d3028e051413d82c70a560f04006801508de2344418812f055a128c071807f0ce9047e0428097007e013c0e781d30006001c5f4814481b7036c01f804f075202144ee82cd05d606440548097067617840ea81cf0be617a40f780030002001400a883108de0ab407184a901f60c9c08f807f197232f414685631945047e6418c7f192631cc2ea8c8681f736b44788cb481b700fc02783a9010a02a42f785e10766073c2f985e903a60b1c1718149028a209c2838025094a376c65a8d4109ba0aac06d85631bbd02a60428097007e013c1d981cf03a60eec00c81eb03de08b43f182c7029205144138007004a157c4ee88310152062c6a080b799ce05fc63d40a98032021404b81eb045a1f8c0e781d303de00fc02782c7028a00941aa833b0152313461f8093188502a64d78085012e00640f5822d039e074c0f7803f009e1f8c1638145004a001c2af85e10be605241d98827094a0cec4de81d503a211fc0498c6f0bda03c4474409388fe0a2494381350f61021601f804f075e0ea41df80850126001c1a7863f01521122049c085077e00fc02783af07520d3c31f8093088202a64dd85fc812700fc02783a9075e024c1a781cf03a601cc0a3827b0c7e0efc2f785e10bd217f4307852b09ba261c2f985e909f211da049c03f009e0ea41df83af069e20c401f804f07520ebc0e7834f0c7e11241df81d3028e02142f085f309560fac2fe408583aa073c1d4802500ee06ac07284990bce0ab201fc1d5039e0ea42f380b7007e009403b81ab07da039201fc0b70bce0ebc1d4803f0af20d3c168891f010a001c000801f0286024a042c355007e247c2f380b7064e15e41d483af069e0b4417582ab077e02a407d800d00e610dc21e89af051224343cd87b3010a27ec03f40fb87520ebc2bc834f05a20bac1d980fb023e0a24486879b0f66080470981951a9903ee2bc81d503a226bc144890d0f361ecc04280a701f604540ca8cfe823f1d0469c40a9923e047c01f85e7016e0c9c2bc83a9075e0d3c16882eb01520aac1d986c50bbe0ed4007827904220ea41d7834f024e34e4698826708b9049e1d983af075204546708cff19ae0a2419e826715b5047e2f380b7007e073c0e985090202051c003801f0126240a054cdad1a8232d46f6833d11e1024e1d483af0af20d3c16784db09720aac4d783a9075e15e41a782d105d60d542bc81d503a20a24486879b0f66024c9438085015231646ae80f102de2382054c1d5067a30ec078893b0dce24f2042c57918ce065464b403f8bce073c0e9803f0a1205240a3830d005a02146ca8da30a163632042c1d3039e00fc2848147003e001c0a482eb0202179c05b808503a6)))) (q (q (ReplayFast.packedGroup 6 0x194a0b5c0350771055e01a861e82ab00d41ce4149806a0e8a024c0350091050e01a8324826b00d41904131806a0bb2097c035058504ae01a8284825300d40d94127806a116a08fc03503c5025601a809480b300d402c40fd88be03f4080c003088903f6204845f07a503ee01a802900ee0fd4410844881bf0c3416840b380ee02ca06ec0a30221036e0a380cf865a059a054c0350026103c29183f507f202a497d874b06fa12fc27888128187000448440bf8c1e4a9a05bc6190d8d02a61f283d2812f00a4484408980260fc2043c60f2595020653684f909ba1bdc379808105a1021623e892a81031b0c353404f80221f8a021c0770f8100fe30686cc80770a6c3b7403984ce091201ac03501f900de1a682d0806b00dc0e781d3006a0c34253894f06bd00d601a8039069a013c01d803f010a02042ac803700860ff401a85e1039e17a40e9800700f201c403a8147189a15f406b8c2b185e142419392fb189231142288426810b17842f483bf078215f2040c5e7006a4acc1d4800d004a20c4159403f806e00e401d803518760d342f38003000a04746278327139200fc349403b806a010c1fe801f11a6000c5118596807300dc02183fd007204044698c33006e010c1fe88d3010100e601b8039003e033a01cc5090072356408a8cfa807300d401c89e50c7a010c1fe803b010a234c0029262810b00dc040c115187500ee01a863d006e00ec61d811d1646313a01dc04307fa234c008801309d100e60e781d3028a0bac01d879d1096026401c8cfe8077073c0e9814505d6247c01b804307fa00d40ea81fb24b207f410a828300d630bc03a80e280731e744258099022a357201bc5e7120600e401d80330086179c01a85e103aa17cc1d481d3064e350441680851a7a328c0608d5109560acc2428293135200dc498403b810200e6019804301120c9c01c8087039e074c0168145064e0ef402183fd0bce00d42f083b303aa17cc2f4823b0c1e0fdc96e857f009e0b1c92682250bfa000c12b863d106d00e602180350bc207540e781d10bd2074c01c803b118a231c0b6816b11ae1dac4674089808600d42f081d5039e07442f481d3012e022401c821f0076087446288c702da05ac46b88cf069a15fc46c85bb071a02a46b68709016d02a63988043038a0ffc20184010152073c2538ce319fe036c3938cfa8153060c0c083cc811302242f383b3006602a411d803503aa07443848935010a045462f80f11935022649a80c30bce0ecc01980a90476010c1ff80dd006a07540e8870900860ff405f879f022a1d7c62f8ce317fe022206ec1d5039e074406188db02ee23b2061c5e7076600cc054823b006a07540e887090086073c05b83ff018605a40b889068187021405f879f031204540b48ce31936030c14980da817f00d42f081cf0bd2074c0f081fb03f20bac141814505a2001c1a6825f0c861602054c0870085025e021821b0bce0ecc01981d70476021e0e781d103a6021c01b898102d2262a043c1d5039e074446e816911e502160e781d3017d01fe93c81fa8087010c193807f010309446a4407f80860c9c08a825119d9010e4ca809700fe02042f381cf03a6010c1758145029214241ef87f324fa1fb43b287e90f261d743aa82cd05a60004003803507660ebc1d4811525b202a40428cd701e2010410a81f3018605a40f58265010d02a610d81f91812077c1418cf504ca1dba042c1d503a2317c3848cd6810301fc0e781d300860bac0a2802503c9010e2f380430152336a021c07f039e074c0218509028e00940f280430a12025c03f825101021fcc1ee8485010a045406d4085812e179c128807f0086142404087f307ba11fc23c87e703a6073c0a38025000e00cc1ec80350bde17cc1d484210da60acc31e811519da021427084da810b338c6758209078d020608085ef24fa04540fd9259042a086c67680db19ae2dcc25d4043812e00cc03f83d90bde17cc1ef87f324fa07f402180810352045404280db084102160ea81cf12be02ec54a4081810a0792021c08500fe07942f783d90bc2020429583df0fe649f40fe8283012e0f5c042803300fe00d40ea81cf03a217cc0d480dd0286045406d84210da612d425b804301e2239c0b488fe81b7036c01a40dd842a025c019807f07b200d42f785f310ba108408a80db99ea030631e8938817f009446180848153045403f409780fe025c00f80c0812f01fc08a8c33076a04a4671407f80fe30ec00f86c51a620ed406e407f84a200d46a483c107b207540e781d1075e074c019807f0a1205240a384db05d600942708ca3012e1e7c94587e507ba11e423f8d450dc21a6c225871f1aba0f1c69e80a709f2319c6a689751aaa03c43838962812f179c01a8d3524b2025a03fc1cf03a602a4175807f000e0512054c0350bce34d40428ca304a235241e081a9012f3544049c63d24c501fe01a85e71a6a021465183df0fe649f43f687650fd21e4c3aa81cf03a60bac166814505a20b4c000807f18ce03c4020821b03e634c4062847908fe121406f8d451aa2092c4e54085806a073c0e9802500ea1b9417581448103073c25383b3075e0ea412880da80ff00d40ea81d10e12157c69882650b5d00fe01a85e103aa073c2f9807510d606ac15084a2806b02144de85e707660ebc1d480351a6a045496c4035806a) (q (ReplayFast.packedGroup 6 0x16662cd826d0b0108ee0ff823a863f16643e8831e83070b3c0c182cc8637269c20786e682b30c6c0ac487d90fa0b3212fc63d04bd233e195805881f7124c07d4829800e20a218fc02f063d1e463088936898f131c3c845f3823a17ca213c59b084d02a601180a8912716fc44948cd868626b2052c027014908ae008822a8f83127c3e046998c221a62187c617061d175e30c85d691971b5c35383710d41043e290809080bf133c02f810e90fb007c01284db038621f237bc60f0ded1c5e1e98717019a177434648c99e62180c78a48c78c06429a462c54d0129230e3018f3091531b7c02c44738bfe447a218c615086111b6265847308da027497d487f8b8619fa43dc6031e5921be3018f2490d7130c254483b90763cca434c54b099e025242ec54d0a9e1b240a28868907f3eec1458fa290770a2c79448399e420a2c7954837843620be1338bb2875f0ebc13382691d2120b63019020904f04ac26f48218b820e4c0e04383872201220f9d355070607ca40cc6190a420fca409c30d0a4a00fa3aec4af0616186c3ae480b8b7a14cc2f18580901300dc100c20108b1177e18685de8fd700b44dc431186220c0402c47e785ba0b8402c47bd801e1ef21acc29306b11f8e31f857908811f6e2488487012a154c28a44e78e5a0a3c27387b08fa71f4c80f8271145a107402787970472028c3ebcbd300d51f4e30090208f971824804425f854201d412f80dd01cd1f060148bba8f5f0a2491188608f5b133c1e947a1872a07fc15646d5805e187410743398c1e103431786d50db2154c19c46f7881a1bda2c5c0e50b16039a3c9c003053d1e460298c5c89a31344305868c8f1f00ac3c6c3090ed51e2609483d28f07117c04a477f8002000c2df85c101d91de636b85f7047618d23b5c2cd0ebb03ac16847498ae617742ec84df0b861eb207ec48701f903ae10980eb08051d0e03b81ce8e83148c01680cf09b51cc628d872f89ea025238fc0af138602c238bd2fb019a13240d746f787f21b9e16183f68dcb0fe44c283f6847f132411f46d3802e1faa098c01702610f3e27c83d1079e4bea362c02b03c11b0e00c81e0829301cc0a446b3804a1dca34ac5a101291a4e2498a448d0b0b34167833b0ceb0bac09b46738ab2172a32ac0270f05194e30291d48c3f432486184d52179184e8be85ff230117ce08a81191eb517c617c898880cf08cc03345ef8b8217bc2bf81a100ee03842cd84448bdf17045be42bb80ee0aea2f6c0010bd3186429085e789be178626d9319137216fc2cc87d10129177e30c86cc8ba3148425d41f586ca07d22abc5570b1d1716009843f145a1f5417f85490b42170c0d680948b771034307852107f20fcc00080f306ae137a0f1c1e325a9043603981ce8123183434a40678c222f8401083bb083a004c1388067099631ac0648091021916e61d282aa8b6b0d342c6c2cf0b1a0b4228ac4dd09b615b428a80948b6328dc242877907b916be22884288b1b0ca4323879100910b1e16386fa85930c141a382c88b07187463e457da0b217fc82b456b831203122b1c079039d157e01683f68a7f0df429f44a7894e415429191b0894f148429290428423137c10884dc8633070c25342f786121aca023c4cf008e043a0f9c31903e60bda29dc3490e05141e0038001016914161d282b089fb00b42068a45121211342e18487035e025423183d089d716fc25444e989ea137225cc603217d12d630190ce893b3dd423dc5ff1ee111be221800325f10ce6079925d1282000419c8871121111862a58094806b00d4554417986c205e21c2c3851d3641a4135907288b7059c04a832d0b86053206ec4cb01b9114e229843722f609bc7624453a2263ac413590f0886f09a41338ece884f12fc97f44079e461f2c89a440386ca10061c880588497184401583090302092c2fe43fb85f24bf21f8c49b07f50fbe278809487db17dc45443eb90f618ca0a4c63b08ca05221f2c47d05164a02104c4f904110f362628110877312141498742876f130404a43b58b8a14aa1d9c51b012906f60de81c0875f3e1c1358e86875704747b443a984ce3afa1d1c6091f250e361c690f6873b21bc873438d8c0243ba1c2c38504de099c84b43859d4e09a474f435f8c1223f21aec60923290c7e30e831f137216fc04a435992e2067495c43578b7e166427881d1012a047c50a40cf828e05342aa80ce86ab0b1c440432782263e6a192c60f0e46148c09a82c0864317042e284de85eb1204275842c85df1c9c19e828b0cad0bb619e8656845f08bc02c42c38b860f4c25f823e8583136c2c184de856b18245e8429f89f2090a148c023077a003c027823917320a32098c3d308d204c2146c4170046019a143c60320d50a16300912484f743d4304917084f3180486742778ab21362121c24309b5095e97c92fb089631520fcd27b03f100d601a883a84a300d441f424b806a1f4a121c0350485090601a829e847f00d4397421f806a259210ec035105d084601a8504841300d441c4205806a114a100c0350a7507d601a846083cb00d44be41e3806a1e220f0c0350d09075601a83b683a700d41d541d1806a12720e7c03506ad071601a8406836700d42b541af806a13f20d3c035034d06ae01a8276832b00d43d0418b806a26720c1c0350ca9060601a87d682ff00d43a44171806a) (ReplayFast.packedGroup 6 0x1f2614388c713f61f2225ac607096927ee30189f9822e3dc23e4c7c913d7180c86147c9897227ac3e449f789f2424c84c89f589ba136c4f9c5590a1249023e4c3bb25621f244f7c6070c0642cc86790cd212e13e423e828b145a396c536821b0a1207e24f6c999025d27ae09a86031ee2044c80148c7850e41e425c83bb25ba231a4f4c28b13c211f44aac2eb0f4a2554941883493171c9c4c546a38d4618c24f3c4dd1016136a4f0c28b13c127967fb81131ec9278e86185ff218d277e4ef909493c307f423e881190221e6a401c2d10f66200a4efc5e11ff50fe6100800b25b9074601481d107f1231e18a90688ee318244634527822e3d92143c2870c1225c218ac17d20e50c460a28771029506060158180833f186c18a819f032223dc06f41af8dae186c017850f101e149c18881af1195032697280c88623186c18886c893bb0c2c3b549d9877a185c48385fc8ef31f9c16745df8c1a0eec36b813d0ef218d419586c8861b06441868351900e183436486d706a114a629485de93af00b437b49d5803200d248ec485052607e21a8c6db05d10a461de801100460034008823905fe0a441a8828d019624724e7c0110069273611682e3006a094444182cf002a120c56849cb8be20e0e10683830e1912e625c90c10bfe42fa25cc4b920de00d400c90a30c0242fa379c77709ba1674379858083a307441fb45e18a4600b42f0874a9393140c5ef49c38ade243a42cc0751e0508be0138773045e004c635805910b20ccc0344695897e1a52462c5bd118911862de8460935f181483141d18a2607424cec267122506f60de8146819f06f4067498384ce1eba397d0f520161d2c87845c192da0582204c02d0a460fd43a584090b821cbc26d45ab82ce058419692748187030c583437786ee16aa41cc409090e20e41e945158a2a15cc26e471f802e1c7a24ac391055912261ca867a888318ec2208489092907de1b581f691c313e4536812907a11eb600b80b48f1301cc3c483710f5a1c7a3c4c4f509be1e241c044eb88320f42245c48b11c10536275814c9073000400184450bee0fda0dbc51f004a06dc067419780ee01e40cb8838930315442a584da8a0317642ed850089d315b4274482789ea1b9c04a898309bd0fce398882705820fca275c4f108160f420a6c14d01fa26bc37384911301053623784db029a10241b884de829b17dc4ce83f881b7036c0a64431886213ac3a543ef8b420fba4ddc6ab13761a9a4dfc0950a9a0e92028c4cb013a014408849bd81ce03a4012854390b606fa1b8c4f10dcd0ae615c854306e21fd24ddc3710a851f6e1b6827e8d8f18643ed86c693731524397446f88de146c2898783090e0f8c39883d088df146c2898783135e17dc2378409133a2982237c51b0a261e0c39886e708dd26be07e86e708810fa60398017001a0fa4369495192a23b54133912492a309ac4a88eb4935b005c47649a98c562b1c5c549a7882201dc373809506fa110a0b5c01511d9055e2c688f306860d1c0ab816a933f1674353499d80020f4a235c09509ea11aa4ccc40925f60f44000899893370cd44384999897e29824cac60f081a20ea1dbc78309ea1f8c1db83d2932710341e7498b85161b024c4c7b70ebe48724c2c1110b151e0e2318782930716f42e18440930313a404a410187a24be426081008a7b1f342cd82ba82570254095851f09bd0b1e29e803706e20b1a18fc61d09b60c7c26f44158c1e26e420a83f892fb186c06c8521063e136a4add27d12b525c63009072850f0a1c853496f8c7601b24b5d0ab12cf17fc853496589a624824b1c60123b1257e08a8ff492a309bc1348ec68e571804395494b8c02456a13cc60504f11b9e2b986e6928704547db493f8c760efc960493b822a429249bce59022a390a360c2f10d8225c249ac2f10cfa1b065e786c09267466c08b8fb8926304547ed492f823a2f42496c1171f4524a630085ff0c06442a1d5c1170755249e04a84770b7a1102490c1170be6046c7a6491fa2e218048be49178c0e401a48ac60121ed105620a809492270a2c8f4925a922308a402c490d881a1f020c0c30903010ee607883b88d430b8c4bf8aa9059e1a8436f8924920f00bc0c082f9060601643f382cf06d61ab226acfe109aa3f6a481d2fb131e0f4a47cc34700b11e2e03b8043016612642cd88f9036e15fa2e6c29d0092100c3c542818642173212ec28104b9154e1a18058874b154c26d431f805e0c7a194c2cf05a221d419483a505d123fe2b9856d07de136a428c0790421157628d84f7012903263f388e880d3001c001806900c603242ae452d8a5a0dc4428458986164aec00485888e5b1214459872c91fb11fc12a467394da015428486728b3f003c47641938326167c48740eb804e03aa47cc02501d923de198840280b7016c4a748f58146264a1bac3750501014e02984cf022123ce1958331059908ee195823a91e317dc36d86c88edf01e4059804309320cfc150850d0ede037407448ed877e24fa475c481051e4a0209fc485027d23a642882cd11cf0be402c446788ce1544470c4970129237e300901491bb18047c348db867a139a46cc40b0a260fe224ac4950129235e4b780c491a70a2c37f866887270e4c07148d195aa18ba41dc68d0c5d1f663ec883b1e3d1f663ec8289051e4502373c56d0129))) (q (ReplayFast.packedGroup 6 0x14c3b883fb09690bd64b8906b063607e602980810bee09540fc42d394da27cc02a41f980a602043b881f884ab202422c8793058d089e30190b283f317dc0fc82c708b107e64b8906b0f262022040c0530c1e182c306861109720204169831503420c340fc908d211242048428255211d07e6305860f0c1a07e484e90dd21ae42e4864856108fa0a2c21689d314221ff20fcc60b0c1e0bd41a881f9218a045c11341f988fa0a2c0fc850b06f6432a1a8d099212a095484f42f58c16183c84990bb129a42c485a872705160bd4784860f212642ec30590b50516195c19d811b1ffe1acc16882cf1d460bec182826700922c7a18ac2d300a6184450580530c1a0b4c44684b900a6183430582d3062a0d441cd84ed218a045c7b944ed8972180c0fc850b218507e6145847d03f10e6e84a836d822e3da21a8c05305a6183c858834b822e3db2169c08100a6183c305860d0c2212e41a8836d05a6181c1fd90d885a712e402986110c1a182c307808106a20db416983fb13f50b4e25c80530c221834305860f01020d441b684b90c16183c169834b07360fec30390d487f713e43ca805514da1064310899f08c10e6e23e828b13ea13e430390db06f725544f042d3a16a424c16984f9053e28b400b8e57106e3a8a1b6d06720d241ec83c906d13d241d21a8c6110c1a0c54500860d0c16183c4f78314869727dc3ef4315a0d20c5483c430da0f641e4838906d04aa41d2040c4b900a6182c307860d0c220204186860920fe42b485490a12122429423e828b0a1607e68f181f90fda076c374430d810206062939070810312e40298081061a1824305860f0c2241fc85490a121220604783430d8c16183c308906720d241b483a8f030303256c48b87f30ab22bdc8f140818ee2014c2fc808112ba183c3058611097241ac833906920da41d474d8451070a265a040c4b900a6182c30786110ee241ac833906920da41d4728828b08fa0ffc1bd85a880a7020402986db0301096e009800c844f3de43d58f6c8427434c86690c304aa42ca029c081141a06041a8805304b602041a8818109720db41cd834b0426181c18690c6842700ac113830904260a5c2a982d08697092c301834b21850e6e83d907920da3c0c47e907086db28340408351118e12d43e142998b1e2d8419a82cc84b702040c081d587361894118807505320c0c02c834304b60db41674053805e1bdc00181d5148a143c2e1805307f612a42768993154d014e0178a4511ca014c4c98a0287f700bc501850f0dee291426180030b8607542544351941a06041dd92dc83030604040830b06a10d4e27c89e683030d4c1fd818109f6197c25c8081120e0c34015830904260b4c30390db11fa095478882a721a9241e25c808120da41ec47e82551e0641d439c8309141d13ee0c084d3141a0eec04084fb0bf906060408181140a1e3c303900702263dd20c0c3fb06a628341dd80810bfa060446386f31edd231e27c89068cbf4364303907889f7060449043fb87f613ec25a852689f70d4c50683fb09a602040e38645038e0604017840d13b213ec37243fb86a628341fd84b514090fee4c989eb20e10d4e46380810f1e12e41fd811306a50fee7b4817d1ee10d4e801817d1ff5026e01789dc80a700bc1de83530cbe0a6403a839b0c4a0fec17b800d13520c0c02c8bd90b6e0d0c372825b0136014a33bc7c10cee18ac3e244ed805e089c226830905ee13b40b383108db70c2c3fd82d10d920d1c36d805894371a2c2524a15861600da483c78f13cd1576017834110da0bcc18f855d120d284e0898f72941b1dc450247818c8214b43c04a0581021e3c4f246878d0e10b24c6c09508220742040c0811409245e23f8857931a10b23eecaf90fb90c3608d891683bf00a437b408183be0204269830d124120ce30190028697046c80142878b8a10342ef408183be0a1c040834b09691f7e303909a86970eec2fe8081069627aa379c11320010d2e27c805514da16f4379408181020c6c8384081877612e496e839f06961f7c419808109690d461a882cc81030eec040813c9067425486290c3141a42c23efc5c50b76396484a90c52186086c328c26917650d2e1dd92dd073e41c4834907520e616ec145906d069611f43d887fd0fbe10a492d8e9b0896194400b83d310ae20ca508d1e503b62402507c11b1fed0d2e145847d0695200e4b8906a86f70dec3f682eb10050fe61fc8036941b0a2c23e864f0f620d2e37f834a94174214503c1171ecd077e0ef8a05a0ce2806301908693f7181c84548c7918e41e2446d0c9022e3dda3f4c1171ee91f26225827083bf28044fd81de8f5709547b941df94021f240ef82868f2b13e41e78a6d07a216f444641df83be12d23aac6810c5d0b4e30390b683bf28144f584f900aa29b4516880b03be180c72d41df89f229b402a85bd0b02167435682d306fa0f441fe85090ab20a7c00b84b90436180c8598ea707be053c3f487950ffa1d540ef87ab0855281625a89eb1327103410484f91326291444983d09403149c5004a039282497419c8af284ab11f412a4a01a0e21f2418d828693ff17fc83b431b86361f0e83b85ff20e50c6e25c84f9053e29b402a80170a1215642de85811d360df41e883fd081a41b41ef87ed0ffe1f0c83940238026008c18d49fd8c0e4362463c60321a1) (q (ReplayFast.packedGroup 6 0xf640c4864110120d3400580711062047c08a80d50df60ddc0b486491fb905a60ba81691431062623f8363018f0a242768189241e031c0bb842c842304547e8416d811a0474108816c8427180c22042118426084408a828d06c5119e30190568883181c8e5428d877a20c4146840b9fb619447ee428d842a086c721800f05fe10fc14685c3021212a21bac6030c0e3d22109c0711011077630488c2839b180c30391c682db04740b6821107761714307883125ba180c76a8e73239220dc8be41a38c063cea0b6c609023a119a09bc607234d047e2ac8702819f0474109408d819e1d0c08f808d1e06023409b906d011a033c0e781cd0af2137c284842f164e41d209bc08d019e073c0e685790c7e07c43a580d91fee41e417881370a760cec43a411f819e07740d1811f011a15e426f84dd0a1213c427a816d088204547c4842f1dc907760d1811f019e15e404684df0a12077478a842f164e44220eec0cf164e02340ee8227822a3b920eec0cf0af202340d184df0a12047c21786012255068e248808d022a3e0208fc0cf011a158c07ec1151ef903de20d86d2819f023406784fb20e1023607e874301fa0234067863f0c1242942da9095023e03dc752411f8c7e047c49c90c4823f20bc10d80891cb103f607e810d019e023407e86090c7e047c85240fd8c12023406780fd0c7e07742bc81a31e0e015420541a38af218fc0d18ea109be13740e7816d0a92000c26c41a38af218fc133822709be13740e785090a92000c0d1837502da13663f181ad104d0dd61df82b5906242a2113c579056a089c0a6846f02da136215ac491214107767528f0b214a099c1448087128a24e485890c9218a26740d184850d72256c33540fd8c12023406782b503ba03f41ba81131ed107762bc84df09ba073c2d0851703b912463078184856b0dd484a41538c12054a067c5970a4e033c31f82b5002e0934965444d91be4032067c597019e149a224c6032089111e301917a84bf1dbc012825e819f165c067836d822e3a12067c0cf056a02241b685970c7e045c71b821b105e24e47b9436d8b6a165c1b640cf819e045c2cb8e84885f12143dc84ec819f045c2cb80cf047a167a067c1170b2e3b8c2cb80cf056a18fc4a2893906da099c08b8f771ee6142c0d1440b8c0e3c42067c0cf12c90d2e31f808681fb0dd47fd40cf856a165c1a580cf0006275a067c63f019e11242238491089a1e0a067c02d0c7e03f42b88577012a146420583f5085e0f443ea8555019d0ad62cb82b48b4316d4848459f8b6a3da212fc49904be010a2cbc4d309f5164e5508f1a8097004c02545398c023c6a27dc08d138d13b63cf87b712b1114e3048466811b023403981cf011a114c08e863f022a182407b8fb688cf180c8cd4453811a0474304863f023e04344a143fb8c12180c81c41c1874e070207bc07308ca315c07b877301a21c7a046c5b501190ede30483b6811b02341fd811d0e86045474743fb811a0fec08e84530e8618fc49c81151fba20bc10d80891c85114e3a1836288671edc3cf828b23ba219c0fe43fb811a04743a18609128502361ba808c876f181c8cf437580f218fc1a6859706ea1bea1b1c60322f905b62d083fa811b182431f811d011a05b41b188c312720e6c7408e31106e3d021b1c609023a02341378271145a168408a83fb1de109be08a8eea82db0454774408d823a02340b6828904de0d8c1db821b027204543cd87b30c9e3a421dbce2d073715e402a8197876213d40cb4363834a045408c8e43039e1a6c1d884f103ba38d2137c609022a3a2c71e81a58436260a0d1c4851166496a0b6c08d023a18240b6863f022a04640d18939034a073c34d83b109e23d4c0eec0030a3e0eda0d2ce6704360e6a0d1c3bf1cca3b0c10d83b9106245d20a9c60322e5023608e826f022a02341388a2d0b420fec092c6031fb502360b68609022a3a2c133811505120efc3018983048a1174418821903ba1ec43db87b505d63eec90392770dfe1d7c16884850b620f8406380c50cd20cec29c81a5034605a40928153011a164c1b143fb8af201544c3426f823a18240b681f10c7e045408c8fa312720abc13e8fab07f609bc7d6848505262b7a137c26f1d110fee20e827100260efc16184330d36012c815439b9d8e0ee48bf437b8c12181c79a411f802e119462b80f7023e0f4a1b4c6070c0646ea1a8c6031d9d05b608e816c849b0d44126801708ca315c08f80f686a301cc126926b18ae06b4233431b8c0646e218ac60904ad0c363018f3684af180c8c5416d830a183c0b64213822a3f120b6c16d0423180c8d941978af2261a0b6c1850c1e06140b685790c7e08440018197053e182c39b918c832f05b43058607237d05b62bc84dd0c7e08440868743038621440f8865b055e183c0cb870306d209f422989f115ca05b452741f9803e167a0d4c013053d020602984b90c221834305860f010207e41868a0100a618340fc808109721844305860f061a06a410980530c1a07e444642138c161844306860f061a180c10942018fce0b320d4c60f0c16183411386070c061dc486690d1069a17dc01b82cf05d6080437d800300ea095c8638f110a1606a212bc4b90d4a095c786430da0ce41e4838906d20ea0c3428591e30fe649f401b82eb0402496442c42f585261e920fcc2f503f2) (ReplayFast.packedGroup 6 0x178c2ed8513082903ce08c80808187117c07980c30d16169a061c45f0d16030a09bc929081204dc88344098c0a182489643f3919a016212ec459006e0d3440482e305c221d4038839504b90d5e147864a84ef0d5c278840901b508c6270827682cb05943dc81650c1e178421180a104622ce41c5c60f081a0064326878904120e2c1f985d10d16117a179c2f31ea204547fc42f3822604647b342318c1e05942f080a10c020c9a0f0c1132041028630783bd045a0bcc01780a1041e07842f689cd0be217f4118859d0c620f9c16f821c8767183c12886a109ee13cc2f383410765174630785d08f7316ec05b45d1881a00645ed878904120e2c14c88d0816f17b429080350ba21b6405b47ab802a00d23c4c0190ded1e0e22886908edf183c08c80528e6f44dc30091308e63180478f471f8c1e2cfa218c523086108fe237823e8137187404d46db8c221b6a38bc0170f110c0611e8950850f0c04478421f8bb2087a0d7c1af050d117e3078a028203117c0804297852e154a2d3c4f10e610ae62d382b88df74b944744173898605ca374c0011051093600b824c87d30ef41f446af8782003234bc64310a119be22f88388073075c01c466b8bb6217222dc45b02c10dde2898376847f16ec30784a91406146c11f44a98c1e0824254423f847e00044358a44847f103411f8b068abb183c5638a028937157481240c3921202fc061800109360fbc079463782321f2a2cec60f101d143e8bb85ff22e505960b28423064a02042878119105915760898fa088eb18241f1c603227d0596211832512fa059423a83e30102046422643f7823240320b2c60f005e1dac179897d02ca0c7a1f1c42301020464211832507f50c9e1939020843f167410f84dc82cb157414c816507c60fdc338863687ef0f8c30e83f70cda071a1fbc3ed0cf10596017861d07ee059431581c70cde083a0b2c61d02ca19ea32bc6450bf916c60898eea8b0720347dd4555a036149e0898f8c8a1f04648044475805e187423a42318b1e2d84118858283cf079c5c88a368953242452284f90a36266425444758a1e291428d87cf08ea12a426188e11405047e92c811f0aa9123e2478a60807b054401e440b88260fd21bec6071f790d76301835c86ef183c28d898c825f0bfc20b812e86ab415c0898fda86a3045c08d8f5c851b045c7e9417b822e050e3018fb88097045c08d8f528073012c2cf8039028605ec593808d01020d4414681d1022a05ba146c351164e04547d689f509f20a321a8c1150c063f4a01cc14302f62c9c04684d90b6202040258119022a3d5c7e485270d6600e474688371c7d00e6138844b00260a7c1dd895d09b20a2c1aa835104ce262401c435589b2181c7e5417b828616c4046808106aa04541dd88311fa20ddc7d48fdd022a11f4219920f085a05ec912821b1c850dde1dd883104e23ea42258fdd06ee2c221aac1430b620234040811506fa0eec418835486fb171406743559f52390c10d840a8287012c2cf86090cae050c0468081022a0d541be81d11f450df63018b272349074623e84332516483c590414380960df432b8143026a0234040860903a1197e08c81151ea9074608c82c68287183c4e1814303a1195e2d8845286fb02341be80808ca304547d9412f891e183c0e88521025e15bc48785a30df2255c1f646498c0246ea12dc3bb003a096a312c6030c124692310c41d00261c5a2d8c08d0b430474040459f80ea20222cbc6031eb914ee7a185ff1e7d149e7d28fa9064a3d4a28cc1171de5142e301860723a911a630186072305110630181171f55012e046804b010105be3018fe482db1204214404b809605b408a846882db1824220816f009605b41e08831022a3bd41698eea88d3181c77b44418096023408a8eee83973cf42ff8f3a82df05b4046804b02de13640ee416f822a3bb20b4c6011dfd012e0b68b2702da11040b4811508fe031c025821b0c1205bc7d682551f7505be604891d0f3e142490781cb09bd012e025844102d2045423f80c702de38ea146c6071f5d05a60b68b27011a05b4220811507b20a347ea848502d111060b6808d088211a426c8119022a18247aa44d98c1e021c2dd840d0c7227b427c84f114060fcc2648ac7160e000452244698882046408a8f56888302340b684d9064a0df4593816d022a095429d437d822a1462163c607207904ae2848a6c809705b4285804b025605be0b6847f07b20f04046883102d32024038834d08b2070c32080d5058e064c0b489db02de2a0a095c4591012000c320808d0c120d5414f82c68097142c0b6808d0b2e2c9c0258527022a0a32025c27106fa004c1c583c1009604ac234807a851b0a34220452788fe031c08a85268b2f142c046860906aa11fc0638577822a3e8a1aac1151f690a367d3828903860f640f880d5055e3f541468485080a142453184db02ea0d5459b4571a4b2155696186968a1705b4046850b0aaa095632082548aab2c9c2e284d9022a14ee7d28fc90902031a26cc11509b1142e08a850b0c8221b428c450b811a05b42858519064a0bfc23c80c70a4f04647a945198c123eca285c609230e0c9427dc119206913667e18325088304647ac4377a41e10ca1b1c6790cfe21fc50d428d885e3f520c4c6fb0b3a1aba0b6c11d02da0454778416d82da023408e821108fe))))) (q (q (q (ReplayFast.packedGroup 6 0x407480b84510e4e0a2c3be8428843b4424886898b201907068778eaf21e6402c87c90ff08a20bc42148b930131028621f800d05fe11e40978509082e1a243de860901a602840e08267043a40d481d904105163294040421d85e2242c089883e83833a64766898b1d950286307860922ea45e4813872705e224d404c8215108e18cc15f86810cc9015e00687bd01a61a2421f82ff082e1424097847900ae070459c80a10c12438a050c60f08a210a43fe86ff108a182487690e90d761c9c36787550cc9015e20b82ff087e183c00680290ed608cc34c80570141070675686091d750556006807502aa00a424986430f9a0aec29e857308ee041c2c541bd802a1a7206cc4d901b106ce1e680e282ab096c00640d993260034014855d1489034e00680290812183c24982951716146c4d340bf8c02398a054c029091d0286069806a810f054c1c6400d828e02a400680bf010e0c941ac80bf010e0c940aa400d81b202843e5800c82ab044c7ba86051ed502fe0a380be826b04547af40d981b2021a05fc087064a046408a87cf0e3d02de28786050ef502a6043893f001a187401781550ed617c45688505043902862488087814216ec0068019053e021c05f40a1826a0034050860f015206cc2f080b7206a1f2c38741b3826a003405080a9025a02dc3e5814d829a181430091c6826b02a409a84310152046425c414da32a17fc8cb400d801a06cc0e0893f029a02340de41c185260034054860f03820c7a149c1b3001a00e4149893f029a06f2149c1b3007200342dd8292863f40440898f828367003419280a907b206cc2dd9157063e03cc25343258cde11bc47f84de83671ac400681b3052702fc4c98086817f12a405f41c18382116a0a6c46f029a118c33786c710320f2428a41bd932602fa0d9c4d9001b003424381338a723c52006c1bd090e104400684130266070c149901b03660c9487e429381b206f20d9d01b081641e2099c0d90a4d00362098411090e06f40e1893f0266003480b81478c1e1782006c1bd127e070c2438411082604cc0f883bd05261c9c2268523005a1d2c19281b3028e0abc006896d14de10f43738b5f07ea02f4267893c826704cc08c90748827121c0de8411011a070c83d8119203a148c016874b064a06cc0a384db0d5e43fc4b6843d0d0a1b9c1fa8413138104ce178812d03e20a4c39392590d821e6c284886309be136c2ac86f106760b3c2c68bd3055e26ac0998a6e8823121c1ce81bd063e144c28d8411026e0254373890e896f046484844878c1e17842e840d98c1e148406c84db0ada1b1c40c8ad30f71104624384110b59102e93a833d0ce90c960de802d036612da0aac02f0c3a1dac17c858d052e05520dec325015202040de8119202106f605480810c1213ea0d9c0030bc217dc10285730ada000429181bd12da1b9c0d9801b090e102a3dcc4110dcd155e2ab86308e83440c244c601223910c681a8601209d0fc6168848910e90ece1c5838f062e0eb41a7438b859a201c17483a7069d09762ff913e82d3137c4e484da82cb17fc84b410f9cd617fc73640c79f1617fc7c340a9821e1ee41d9810f0846031c0548431006a0b8c0088741059d031e063810f02ca05a43f18efc83831854291802d07e207020b2c423021e1f7c3ea8a31025a05940f8825d071600d455482e3002a0b3c1a488cf04fe220a3efc10f0f721f7a1c5c0c70846043c3dc838a8fc7006414f80be8fbf059406381f1021e04b421187cb07170e2c2a847cb95520b8c167838f0f951ede77b87298bfe3bca34fc79f0f6e1a7a2a8c5511e6217fc79a45518c021ca2063c423021e154406387d589b202da1acd0070c0a3ff2063c55106b20ecc063816487f33d4c08a8ffa818f108c269860f064a13641fc87d509021c7c3ef80c70c023ff23efc9df022a3d4a3eacf5f022a40121acc1650aa20ecc1ac425d8c8209743c043598c1e0fe41ac811302323dda1acc2f10faa1204089925906b23da43cd88531ee11f5608c8a128f9f18047aa45718e1e15c22a8c10f0f72043c0b28551006a0b8c00882cf0f9e1d063a588210e811f3e55482e3059e0e3c0f887cb862e0eb43e1c975102915461d980bf084610c4277c66d0e5d10c6291802d09b612ec277855108620fd238cc60502263fca1d9c10f0f7218542f0810f02ca07c41d9810f0e3218542f0842307161cba3c4d02d0bfe40c2397c5710226194a391c1131f551c7e7ae811520051c6630a85e10cdb1814300870f04ef044c7f340a9805a148c00c80a909be09dc121445b815200b429187eb0e46070446c87cf0b8e116c0a346539f7217fc7de459d8c021c622b8d03d0bfe40e208fc6010ca5043e0b2810f0072047c2f681351df5047e2ce8165021e17b433685ed021e070c2118165010200e426983d90902031c08f900b0e5e49d42ac82eb0ae1047e3208037069a0bac08f466d807204d480b45ed884603ca2cec71f021f16742dd810f026d16762f6859c8aab1554304864ba07e044c7df45ed88460c944c985d10bb6044c22645db91ba3dfa2e8c6090b57180c2d3cfb9022640e22cec59d017e04da2cec087026d030e30091d6810f117c0618087081a00043368b8a882b0454040423f847e1824163423fa032181480641c1805a148c05488d9037a16ac0e08166817f08fc2ae80be8813) (q (ReplayFast.packedGroup 6 0x433408a8fe482a3155c31940d387ca180c109905722fa3f6c8e68e7307921444069815102c2268a1a5c60306a1014630b807709320a9c0288042820f17ac20f8107097a01aa18fc6070c064172177c7750c650b9e1738b471692197438942e785061c4c331866117a9083e17386ac80a3009c0738051041d0bb62bf80770bba125c5e541819092137207dc65b030203ec0e3c00d038e3e02158c7bb2201071e08a906c81f7102432d84a71182102432d80fb011a0ac40e3839c8563196c253834b01f5071e32d84a701f618fc0e342a3850a441207dc37701f60ac417682a306fa158450b81171dca120442b42ed85da0f34253802d148503ee07e82b1094e03ec879848721de18043c2886c81f7046c07d82ed823a200a07dc4a700520bb430c85d7015214a4808849300ee03ec4d6898485db129c18f82ed06fe3fdc80d856505dd0dfe253811d00520dfc04042ed8052438c1bf9008856303f417684a714860bdc4a982b085db129c017875d0712448c8799121010223bc39382ed02360a0c17b9010871300bc3ae861d0f7e0a5424980770b5a1dac2a5830908ae14bc1c485bd098e110a254c33b1365129e1f28a532221103e8798eb304d64472016c02d06fd03ee207802314d619bc07d437f948a13f41bf855c81f717dc07d448780521a4a1f2c18116a509561d384868303060440183e5030306040558255094d06ee259830905a2201c0dd86d110e6235428b82e90352059a253c4a903020b4c25380c68717044c1c544a7822a129a256c4f900aa232c3d487768953129c0c080ab022a3e0c10e80c6894f0604055808120e608744ff449f8226031a24ac6410e99123e1ff83d988a22fea10ec3d90c8608721ecc643091e0f62248c41908c10b5600b82d487b30f6427c805514da13a42b985330a9a26ea247c4f900aa29b427481010ae6145c04a448785f60802237c1171dc9118e308822488b7256c42b87f30fb911363f985a882ef05dc0ba88ea87eb1c9c2b383f4887f009c3ae440b823225c2192c0772425074618486d105a214240e8417d864a419a055c17d0156102a216c02b0612070c3688873028a104628b8166881725c41f2c1150bb508be24284e682fb02ac7bf811520d50086010875c81fb108c2d040ab815605f407e41fd800600043bf854301d903f65a28080815705f405580fd010105560d483bb09660c2440382e9074e1b2c11782b0815702ac205817d0352055403383e509be15640fe814687cb142420841d186761cb20aac1a9223e17fc88e40ab881605f404083e503a20c9404089f505a60554259802b06122704168880702960cec174850911e6478c42187ed050602aa1f2c081022a3e0a0fec47d085a1ff48f283e510ce07f221ec75d095e1fec30d830b086308243648429866a0ba220dc95b08271fcc4028b548337066c28486d088231f2456b440b82fa10264e3808087ef044c7c243f5867a1a1a1f8c6110f1d031696280c4863b1214147831c879b045c7c143c98bd6106c36e883a876717fc87341fd851607f21c6c38521ed0e2e5969014870b17fc87d417d82fa06021bec1171f1d0dde4e390708303271c0c043598c1a004c20e82710c42234436c8902858f14444c54205822e3e320bec23f02fa0b1c308806707361e3c2e0815504090a4e24288da840b09f47b2907b09ca39447fb838502a226920becb5305260e6c194835906ee0c943588405022a3e3c772833d05de01dc2ac84df00aa08144cd817c86ef121446d81151f1d0d66358839b047e419c83d84e5051609f41c2891315d60bac24a82d086533df408a906885eb121417a42938526204c0aa89e4864b04547bd4227844e3c0a18fcf8f022a41ea178c4850b0d0b1e3ae82c7000e073a163c75d0616082415dc38b05a10a8e08b8f7c85273e3408a9078847f119438b926a843b13e4080851482ab046408a8f4e828f23ec87340d98c1244f2069c26906021dcc79f400d828e003202bcbd70e75003600680290bd2015c192800d121a036202bc155001a00a402b860f0bce0ddc2f2840910da034c10e864b0e3226ba0aac55500af08fc0f88155001a00a402b860f0bce0ddc10e866c84b704647ba423f82aa003401483bd00ae183c20485e70bfa0ddc2f280d3043a1bbc0898700843b13dc350417d8e4e0a2c9128249042a1ec431886ff0d02199a0aac293022604647b5412f822a41fa069c5f1045a2b444e6858f0c620a8c02c82df07cd02862f8830307e501d62b3833d0d05015e02b807501020284304860102324052050c05700ea02041fb8603023240e203ac00d005201d435784930dc212b42b9858b013a132c0aa811080af015c06986090ede10547a74057801a00a430785e706ee034c09781f102fa028409780d302fa015c00680290c1e179c2848087043a08fc10d825b05273d5408a8ffc82fb00e4883910302fa43ba12dc2f10cfa160c3ce884b022602647e0423f9c9e044c71e40a1893e1f042f2821f014213dc0e086a70c4e0fc41a782a90cf504be097823f01a618dc040423f967204be00680290c1e179c1bb85e5043e1dac181812f0382096c3028609047e044c7c5425b97360b1c089837c838313dc17086ac825f183c01488e70ed502861d9832880af00343de805701a61a2421f82ff0a1204bc23c80a1038208743b790111d2e) (ReplayFast.packedGroup 6 0x13ec0bb8175079a23f41be41778a2a05520bac03714a5058617b8155806e0fd401b84d881330f942734037806e077410980990eba00dc10483748133026401b81550c120dec1258efc82ab00dc04c86090b6102660b0821302aa185c3c78037013214540aa4161842602a40aac155006e084c0b081a30c060dd40b8c2d31e8d0586006830c82ab00dc10983750c221d341e4805509f2029204cc0f306e900de0aa8099061600dc30b86c90dae04da0aac213013212bc18580370c2e04fe3fd84310eb904d62f58981141103e6303860304ed026601b809901f2185c3c783fa81f3026410980370c2e1e3c28a80a9063e03ce0068352813303cc28a8037813200dc109813506320c2c43c82d10a120cec07c872d037503e6109813510f2142418584af0c361d743fd8319013200dc09f808102aa1b2418880f90db640ba07cc609206a03e48204155942a0fe209ac2130386026401b815502c2020409a817107e24144303860320be1824339903882e30744304800d02e2181c1a990650526418a09ac03702c202040aa8213013205d41f8813482eb066c304860702ee05d481a812b20a505860aa8213013200dc0b0818707e206ee301905a830f070c0e88609106605d428481bb02e34104149903e82ab084c0e18099006e05c40408155030e0fc483090510ace172c284860707f629b482f4187842600dc04c81c302e202040aa83f107f6061c28481bb94da0c7a0c3c9d10fda04543ff8f630a0a3d620aac60902aa061c817834122e90556304818707f21e3c18486d110e6235428b85f702aa45bc4fa84b309ae1be20aac15502cd05c63048099006e084c0e181710a121b4423181bb204d05c610981610c12026401b8213052e0b0c81d817122e90b0e1618429205d0b0e0b8821d20be17fc82d4297813200dc10989d10fda218c0dd829707e2409a14bc1710d2e163481f90410ab212a20ddc2130c0e180c0dd8429205906ee0b8821d20b905862bc83b10c7e1a6c1cd86f9096606ea04cc03702c2026443c850906160b4419d872d0616186c36486d70a1505860798609013200dc10981610a12144408c90ad14da27f20b0c161052e046430190cc852f121414789d10fda1d943d98c0f0c9e434418e90d282c304b40dd409981e6026409fc61b06161b2414b86d708d1026604c86030232434204cc6090c0603cc01b82130586026423191728133144418d8161027e1fb43f7860710c6212c04c82eb05a20cec4d985590d2e01548c1431b8232434a161c5b5073612da0ddc00d0af20ec4086863f0d360e6c3a2897b0a9217642ee8926806f084c01b86170f1e00341618448833b0c0c47340378c12084c0ce8037037610f400683f1209506ee006842c806f0674109800d006e0fc48234037833a084c006845f0822108c1098081090200dc358819d001a03540dd904d0e4e159c5fc880b0c0e29b4824419d8bda104201bc213082200340e1819d006e0c6c8c68341208d0c6e20882130846070c0ce8037063602040bbc17706ad0c6e0069029068245b201bc00d006e0c2424a9032833b108c040819d001a0fac18d835789020a3c1ab89b50ab20cec26e82cf0dfa1a9429643eb830e0faa208c609082112ce2d184b30d4a156a216d191063240ca208c2c30426003420883f120851046109800d082210b422fc3f1206510b6109800d089210a60aa842c8823003432181710e9a40ca1a0c15506121b44439841111a90c4610484288587084c006811902263db2105c601238105c6321802b0612163425982c302e20cc4105417180f2238c1618170852f0c2c30d807911c6190c36482cd05a20cd414b817083370a3c242881b067626d40cd872c8427117c4f581190c06084c125905685870c24015829706660c42143c30b128a0a1c1a08001059a0b44201854510f2476c3168629058619ea22fc11b022e180c22f824b1eb9117e30186071fcd0d0630b89dc85ef00bc30b840d148a0d0437282f7049619c422f43418dee10341a0893f0bc61f445bd40ff88aa03fa289c6d70d4e232c4ba43e18c0e144a0bac28f090a1cb41f08175258d146e242828f11ae28da10ec563043914561df8617009909362fb824c8a27180c73e450f8c063f9a282c47f12550b561dd82d489fb3d6c08c8f6e89d7005c14f444781f63e221f5c00d088d0cf62ac89b2819f0f0496a40a98c2e2cfa052c43509d61b9a04bc097067a032409b4097814a026c19e80a50cee18740548027081a025c5228995158e03241f540a5867a029406744fb8c2e26c2273c0fb22290fd607d9126871303ec897405180a21d821adc655004e0d6c4658058867b0cf40eac61103a90cf601380cf0cee139c3ae838907ea3f8c7d48fdd1fc23f4404081a106790fd6067838908290cf62b3833d0e4e0fd43b484790cc20a0c2d68c130c561b52273c0cf07121682272c11b1eb1136607d8a408997045c7d244bd822e046c7ab40cf819e12f40408377022a0492263c47d07e912f606785a0892f047402944879f52044c815446788ce044c0924457822e046c7b1441f8206003c031435188f2039a067c0270eba033a069c2670e9d033e0698351019e42c21a8c35112c90dfe08a90b281a70d4429880d30ec201441f2896508a5034e3b080510c22009c05c8beb0112259413e80d286a31844013878c82c3))) (q (ReplayFast.packedGroup 6 0x11c0c182df05b6060401e827500e230a416a8709008a01642b48347053a246a01ec047007a00540c182db05be090c0988058807b005401e80350f121c8c2ff81131f5d011e0f88061008e06f42c682751122150416d83470316090415940c387f2044c08c8f6880d70c141a482d080c3005402381bd04ea01c416f86af0b0a060429f8506808f00f400a8035016d00f60a6803d03f20f044ae806100e6005401a800d0f2e08e402782db02c6011c087857307f617ac4c0806b11ea02d42fe8991088902d62fb82ee808f1e5c16f840b030208e41e0895d00c201cc00a88ed006a183409e83070d921b6425d851d038a02bc084804705dd018600a8060807b053400a803d00c305dc121403d802a060c16f840b030207c40a6806111da01cc006810d006a030c16882eb060a0e54018810f0ae60fec2f5898101ba085438881fb0b0a02d43cd80ef01a210d43d9885f007a047c186848d04f100f60fd879f0eb200f42b840c3802a060c16f840b030207c40a6806100e623b401a800d071e030c018887d0a3e145c0e286e9015e1114258804707d9030e00a818305be102c1c8814d021a06040f8806111da01cc006803502aa043c2b983fb0bd6260406e87110b0a02d4068843510be1cbc2b88277023e0c3416380c281bb15cc039801511da04340f5825b01ba224c4de425b80e6010c374868d12461112030c073002a23b4006860d03060b7c4098181081600c418386c90db200fc28e81c50dd202bc03081050dcd05360a68a3104b6102e00a8183050f0b6c02c425b829a005401a825b06920b441678b630c720c144b0810f0aea0fec2f589810bee15bc4df883a829b096c00a8035029a204c2774181938a06020a6c015001a096c01a840b050e1544010814c881700541e0825b006a01bc9098409821e00344058168821f1374281819e807b043c01e865287f700344bc43f78552128433d425b802a060c16d82df048600d402c813107ee17fc1fd825b1ec10fee2ff8113022a401a1fbc0150486060c16f82db00b204c41fb83fb0816044c204413190b613c418288810a3e11ac20c813088173bfc010904e87f700541e0806f24260fec7ae840982323dc21fdc113002a01bc1e092130e3d0fde00a8035001a0df400a8035001a0454102800d216d0fce18282d087d701bc909431d8472013c3cb841d04e228b447a87d68023004411c831d009d0f7e34f84850ad5065e14f8196879b17fc7ed437d86fa3f2a1cec1390e510df62ff8fc686f717fc7d543778c762c8a1abc019053d073e00181ce812314940484353964e3972118c451103a08c41e343418c023a42192cac715aa1b8218ec72504fd0c6e264867a863303c428d4311878204f2187c47f09024632186c60512c50bde34f928b241e2e2204dc48501350b0e0d581ea85631c1432c418983121c0a151c2a9036a038a13bc2770c91030e30280c2852f181485b429396ee466a143c2770c92463a13bc6050bfe462a113c28b0ec5087e8da85ff236506ee2ff90cc8273104c93e8747037604e2109d1c30bfe4702102c5ff2165077678881d18bfe3c320e3c2cd124a0b3a0e0c69f08fa4a2c90787f08377208c43040578786015a0d1c3750b25067e006874483371c740e041878be20fca0bbc4650e2d05d6006897a82c3007420f4155877e0c920a3c5e5043d03f68728097812e001a017c227005e051c07e83f5222224fc204414781fa294c26c893f0b4103f601780fd06ed040631d926281fb03f40808741027f0f94099c60b12dd01b6305863d00d904061e683e5009b182c1dd804c81e711fc062c56110ad026e2d480f1018900be01781c6811713e402a810109d226ec4628a6c805f0f94045863b127200ba045c02f011603041f2408b800e00bc04590f321ee19cc1c2408b8136008488e84ed25161d7c2ff911f09f229b40d484eb0a1239842078eb307be022c1fe8c148137438c3398146805f003401782b0806f18f4591402f87ca00bc30583c1257a021a017c02f07ca0034273402f800e003415883c10c1600bc0268740805f0e74010c47f08b5001e0108007006e00bc0b0809b1e2e0a1c1f2402f8042001c01b800d1e2e0f940998021006e003478b83e50152008401b800d1e2e0f9428a8021006e003478b800707ca3c6c30b878f01e62a82010c007006e00840b0809b094e001c010828702c1008601b800d0132185c3c78007006e008480a802f0a2a4042017c4d3005e19cc5964021800e0084099c617061604fc2574021800e185c01b80211362145430b878f223a03cc2394021800e00dc05484230c2e1e3c079849e800f00dc099803702aa0a8c0038037001a0ac2003c037000e0f9430b878f1735001e01b800707ca185c3c788de800f00dc003802102263e342888855089e3e1a010c3e50a2a1222003c037000e3c5401b8538800f055401b8007004244140069100805f404c006900e8043001c01b875d005e1eea003c30b033e00dc1f2858902ea4034805875d00420b4428a80070002393419d901107fe11fc226875b0e8e0924123828304ca151410a804101de03c474b80b1089630c20bac037172a00dc205415589a6055401b894914860c3c1848201022e1d4a0b0c03702c23c6401b846e82c3055430b803702c205d43c7901282eb00dc1fb4161806e08140b08155006e) (q (ReplayFast.packedGroup 6 0x6ec0b2808380820064030808302260994135871f011e013c72d8155042a0ee4786409180c2010400c803d097201c40dd81c101de115484b407f80c2010400c818305b60b7c01e804d00b2011c0b280410032018425c803500420772023c04d0032060c16f82430552011a022c04d002200640068813008a013400c818305b60b7c121807f05a20c1c02c40718bfe3a9a030c041003200d40308781008201840388019006a065c0488947022a3ebc0e08fec80e30104030811506f600640cb809b0bfe01c204dc115128e00640e080211fca3bd408c8f5f1026009435f8fee80c3010400c824300c2026c06dc0790d2e08940c783708137010400c803501b6257c06d8041003200d403081151f5e026c0268fec81b70104030803d01b604547d88e951fd609ac041804d1fe1020e0208019030600f40418bb281b701042ff8061022a3eac04d804d1fc9026e0208019030600f424687b123ca2404041c2150fb6023a030c041003200d401e80610106257c048809b022a03047f640838082018400c803d01b6020c08a8e951fd6115407780c11fe103be5fd8ad707fa14241e9859909bd036e2ff811500e217fc04d80c11fc9026e2b3847d2482021428487fd09be481c2cc8904812304547eb4083822a3f62030c03d0082006401a806112be04547d78e931fce01d47eb40478032011a03fc019069e0e44023c04704fe023a030c03d008200640c182db05be090c2ff807100c20b4408a8fab03820e747f287db011e01641ca804680c300f40208019030617fc03882df069e0e4413f8061011d01c608a8fd280c3006412181151f560e7402381c11fc9011e27884f5008e0f4c13683ef0d2a0c6a023c4190c560fdc04a4041801a01040238061214201c422c82e3052d01c6030800d008e42840208605216e2aa417182cf119a0d1c3e1805880c3010403f804100e201840238041010612e42c68157119a0d1c07782788107020c1e080410126018401e80470122036c3cf928b0fca483c04d83ff0b5214d423e850904623aa204dce5d1c5611f42d74091a1aa397c2478eaa81071814030c047215e01041e080932152259c85582e301b60b3c3cf879b06764a2c9078863171212e434b876d0ab226cc8564047808201fc02380410106018401e800d0782024c08a8e8d1f960b8c16788cd06760d1c0488fc302ae026a048c00d1f9e3f242b387831002219408c89b31eae02447e640478082011c03fc45905c61e02023c041008e01c64e7807e808f0104023811502120434087858d02ae23341a380ef00e1043e1e08093021e036c3cf920f0e7e11443488b091fe1043e7f68e49091e3f5a086c03d068104261e080931f7a3f047dd82e301b60b3c3cf879b0676483c43180850cbe3ed40488697067a3efa077c2e30135036e55482e305d60b3c46681fb068e085404dc8831152081a03fc00d0f2e1e0416f82db00b20d1c168858d060a0c1c0b4880b021d0106020803d0021010601e800d0782010403f809b1d3e424c8488e5507fe181484d8035039e12e41ec88312131026e03f800d023e01fc020803d0782026c418857701b60ffc07781151f5e3eb401a83d9039e3e9a077c1151d11026e084807f808200341e0807f013603bc85b8aa905c60bac167833b106247b485a40ef801a1814850409b80fe0104077810d14620f04418813107fe04f404d803505c6073c16784b906920f647b9811300b20954802409b87fe435414583d9013612e43a18f10827b00f47558b9d1d5104c672f8b9d06a50436020807f0c0a03be1e0896721562e7415a407f808200341e0807f01de04547e582e3080a20c47e440ef810601fe020804700fe03bc08a813102320432098c3ff007a075c2198405173a4a2c951853507b2142434d8fd6821b0f044188a311fda3d7c035825500b103be1e081151c920b8c20288311c8d01fe0238041078204547de82e3080a20c47dd40478c0a011a020c03d001a01040868e9f2126424472a871507fe00f455482e303260bac167838f069e0d9c1b581b1041e1aa410a84e10c5a07ec03f879f01de1f9421c83c6823f04547d2410d808215dc08a876681b7045471d4041801a010406d90a10c0242ca06dc0410106036c0068115080a0b8c7e540db801a036c08a8fce81b700f400683c1022a3a347e481011f8601d47e340838c0a018600686508083018402080830c0a07c406d8131023e3dd206dc001021a0ffc001827915520b8c1758305059e0cec1a7836706d606c4107821509e607ec0a783d700fe1e7c3d8850901de4a2c12480db0b520a0c1a881c2826307c408f8113200d04363008e5a8107010401e8ea1010642ac55482e305d60b3c19d838f069e0d9c0d8821503f61e6c3d985c9214d020e4b3804180c20004001810d0c0a04540f88119026200f40388aa905c60bac18282cf0d0a0cec1a7836706d606c44d0821509c207ec3cf879b25161d643f287b30492091c141813d07fe16a402083c708f203bc300808301ce3a0a09ece290b923912098cf61023f2aa417182cf071e0d3c1d6836b031a0c5a086c03d008e04547e08fbd1d160b8c202882506ee3ed403a8fb8808f1a3c02341098c0a15da06ec1151f950186030803504f2018401a81150b3901c63008fe680c300d44b58035008f04543294045806201ec357403d802a) (ReplayFast.packedGroup 6 0xbac11f84b501a60f82068c001010203443038603022a3f9a069c21b03f6181c3cd81150f663a4c0698ff481a3000406380ad80021052053c00102020262048c09100720f04000839f0131026e05591008123026c4098090813712b4409809b01f20c7a04dc0010716031a048c5ab00022e6a03dc001026d017e03984650da6017c05840758c023cba023c2e5008d013e11a8a76807b107411c804f04e2007c47a896880230f040128972800b01bc0564001802200042da8011000a0b8c01e8035000900c63958292800b001403a8117000b00c44f18115012100060088001069a2e8400880010c8223341a68188800300c400080050756247a002c9d5000901ae00a82c2800b001400083aa800b01ec000c011000201ac002801104a2045c08e8f71097217547bb406b800201ac00c809a80d7004402580a700d628c402c40a792ca0006008800105c600d401ecaa9059e28c400a83490079011608a90c4800b0b8c0c6860d000a011438d85fd0dea0bf402c40018022034401880a70002187c109811509a9029e0088a310096029c0358058814f00c405340d1806200445188961014e0a1c0c840a789fa17cc379404586920c1c1654005800a060a008c045002201fe1718aa9059e0d1c1a18059102a1b7c0fb897e808f08dc0f44045808a00c406d872a808b011c0228019125d01160238045125d018646688f9049d011600888cd009601644b280450591011e01882930032012c00880470fea09cc02c8347059d011616f801900960112023c2df0032012c008807f008b01641a383f280230184128804502d600440538047022e1d9a023c01100c2011c49680a780c2011c0088031123d011e171804680c30044969811700f6004603080a700220b8c0228aa9059e0bac19d813301a22aa417182cf06760bac30091ed1fc903468f68fba814f275400840838c7602cc021878b0b3617bc1764047808e0b3a008c01100c201d608e849c80c3045c008c01105c60114018806115520b3c175833b23da04cc7ee4061806203bc0304071822a430a030c01105c6011401880611f6e1fd44558265042a2ecc0268fdc80c300440188035003224ea008c01100621caa008c04500220184148803100e224ec7db407180e60054935866f07d2093423286d3260e0a5435b4061802201140188293002a0efc018926b02921b4c28093070bca1c842d28381014e12ac068897280230044022806100620a4c018893f003219bc3268b07132a0b144c74061806202440308031043d0186018807100ea044c022803100c2020c8cf91cb20b209ac0aa804d1e860c648e840838062011408980610bfe15f48cd81551e7e0a24078804d07be472203ac019052501c60418e76808b011403880dd0ecd011603880451f4600c408b917080e3011403880750e7e01140388075022e00c410540759f6a00c408b919280e301d402280dd021201c40878883023e04747bc411f95520bac10a80350ac2047408f881d107a1ff208fc0151d09043e55482e3059e0e3c086c367069d01c60188fe30f5600c474780711edd04267e087ab00623edc2b082e31d160b3c19d86831f71037608b80dd006203be08a86012185037608b8045006224ea03ac04500ea026e04d80db822e167204dc1170ca501d6022803100ea467c30091ca80eb181401885ff2335012e16d823703d9011600c803500ea026c022801913ae012a03ac09b008a01d42654045803200d402280db00ea00644eb811706f9011606d8045022e1392022c0dd01b6115c00c80310ac2046c0ef860f081a193458381171ec23d7477089030a020ae4383828915a60ce4022817316dd037603a84bd01b7006401a809b80ea01fc018801913ae087a03fc0310136024203ac019006a01d49698117003200d403a807b8062184a03ac019006a01fc03a807b00320eec09c811701b60fac3db40db82363d742ff8f6080ff006401a80750062084c018807f01230f347ef407f80fe00c4048809b822600c42be40918d6614ea041c5ff1ce501d600c803500ea4b4c08b803100ea184a03fc019027101d6018807509720474108407580fe01d4041811d13f1020e2ff811d0fd101fe030807f0bfe0474755407f823a3a9a03dc28d0bfe045c7eb407593c601c48e985ff239d01c603a893080c33b5c2ff8ed4808f205c3fa40458e4215ea020c29910e20e9201ec8cf04fe07a2018c0310082006401a800d007a037485b403d806200341028031001a010400c8035022a0df2018c041003200d4018878100c2010400c8031008e12e401a803d008a3aac867845501de030486a404781b6090a022c24300e213c427a84b9018206ec23e80ef089611541e990d31ee20ff41ee87ed02261c7c15f8813008e09c420c82f5012a06dc0e8403180c2010400c80350062065c25c807b128e011203dc07b00c2059402080190062065c03084b905ee008478790cd1ee6044c8028813004a1afc86b407b8082251c01840478bfe4342022c019008900c60308041003200d401e8031009a011c84d8f751d56020c86a404780c201fc23d403180c2010400c8035007a07c425c80310122011684d81c121a900c6008801903060b6c16f824309e200d4006860b008a0a6402c885b008e01ec3578031060a049c28f89b90d161064317407f80c200f403f809100e2)))) (q (q (ReplayFast.packedGroup 6 0x1824303860301e603ec049800d1e8e3cdc798821d05a63cea085c4f914da015420c86a7028e1182050c0070be20284308822d03c6054402085f5099a0f9c415810985be0672050c00701f6028455440fb81f2008c009800110f600ba07cc9cd000d03de1848aa881e73bdc08a8f1081df07d40f440dd86920d1448840239e4a1cc4792886f005e0d5c0114045808a003477681151e11036e1ab800680eb0b64003404581de036c00380dd0032011403a829f1e9501d607780450bfe3d1a022c0db000e03bc03a80dd003203cc2ff80f701f22bf43db86c5008903e61fe844b17f503de003801907a62b543c840f381b6001c06e80191de6001c36281131dfd037606d8007139a154203ac0dd01b6001c79d80f306ae01d2079c0dd039503c62f8830b095e0e0c16840ef8152036a06ec79901b70344069cee7022a3c12068c001007200ba066c051000d031630b878e81631b0c00340ad822a3e42053c11d022a3e6204dc333066e07b201dc0790075007e1d3801f05f605740a5873d028900ee048803b053605fc131409183aa001a044c0fb21d101ce115809680bf1824017404d8906023c47b87f4803b0a8419f804d04be1264059878b003a0f2a026c07904be12641508185003a19ec26880e6805b11f44db40299662458a011c5ff1e4d008600080868027008430480210026008c014802d002e046c08b860313ae3d72014c0230042004c01485c5005b180c0068932805300a45e3821b005a01344178b66809b0474750402d927e020a014c04d005a086c014805f105e260c08b8ef480bf04741b64029809a00a2016c04d007200a4307840d0236045c71a8e2f1c9600b42af8e4108f20312014c039077a08f4014860f148a124c32b404d8c06013410d890d00be260c28c405f8c0600340008e8301361eba026c1171c89008e00980210046003422980210c0601340094023804600e4006807300be099c2e291a3233a0edc145925b05fe105c3d884790dfe19a43d28681019a4682039c023001a01cc8ce8e69106e3b22039c603001a08f400081f100e60abc11380890cde042c76a8e7304fa0b5c79f4089801a181c01c80010112086c0ed8e7b1cea39dc7378e31035e079c73c4089801a000420a809080e700a43018607001a01cc10a821b03b6250473a925b148a1a043d8847911a501ce014803900e620bc145800d00023b6c76b8a45035e240423c88111db101ce00691c880470034011860308a60136006801713ae0d52011c615001a013430180232335017e00685c51d910136026800d0c06017c10d807313063cfa039c00d1da9017e0068e72809b0034486845280430134010800109b1009600083888043013401080010c020092010c013009a00040108948809b0004009800d07ea004c0068001009a44140068284809b004c010c001121a00ba009c0130c12008400980010f7500860098609000204fc00986090042004a012c1171f0d00863008001082a3e1a009c0250042004c0008257005d004e01280130042000401780ad0c0624cc01c86032356256c41a81330c4a169c17a8813235100860098001004a00bc0108089014e0004017804d0c06034413281db01364a6c00b824d08ca01cc15e80f724d61eb4058833b00be246425886a3059d034643087af0f62086c90380d11c8a3f947ed835905e23fa2068c115022e430a04dc3af022e0c02044c001005e022411f84370c061ebc1b48fc7043606a408a8e56811313a41448001005e00e411e81f109da1a143af86030c0e013411f82af04fa066404482671306072422e89f10432085c17582d1100e25d4574817906c221dc04d8733070d026e1bc834e81133b7476f812b085d0086044809b000200bc026823f1e8e3a0c417821b06ea06a47194013804a004c010800106ba00ba010c001005e02b412b8603004224ca056c0011191026e0008603005d004e01280130135029e05386031f8d029e30181172365026e000802f0c0602b47e3407b8002181c0174013804a01ec000802f0026029c301809b0072034408e81171ef103461448039238a3b6c23f8267034a21343e48e7a814f000401780391e8a045c77c4013800200bc04486030026026e00b895b08260a348e040138c0602b400980f31fa5004e7478fd1034a106c0098e428113000401786031de600040178603022e3cfa03dc001005e01ec04484eb00420732044c4eb0002068a03dc001005e01ec01086031da607340d281a91ce101ee000802f06ea180c79d8ef3022a05c43058052808b044c780402580f60094022817b08a50116000802500f644140008948804b01ec053809b01a6011404480db022e00940b7882f0436180c72240258072009406840db822e180c7484045824a022406d80dd0072119c012804481bb20bc10d893681b7180c76a40d38106180c0568fda814f0eec03d80a70119020e00085a0804b009404140d18236165a04dc6b30696119a048cfdd105e3a3a046c001010200044e3407b80f60244046809b0ee204540a1409b878208f4000809b0202000420a8f7e811b015427c80d10072023404585f70c760f24052408d807229b402a85bd041206a404640d1800206a453680550b7a08241e080a70132251c046c5811016178c0cd825502ce173c02c407b80f603441e080a700020234044823d0576) (q (ReplayFast.packedGroup 6 0x26e00785ff2295022e08e8a0680fb009c003407380020ba202acf9b008b002c02940258bfe3e6a00bc70b0c61002e00b84f909b6082428b81a904aa059c2e7800b09f2136c26e841908c2051c0cd811e8017002c37184f909ba01143ca401789f2137426d85bd00161b8c104800d002e1d7406786110a6617ac4c0854d0f2a1dd4317401789f2137426d85bd053e00341dd80250a66178c2f58981002e0f440808202804b0d5c0d485df0dae042a00bc4f909ba005c27c84dd09b616f4275800b0dc6003428985330bc604d200bc00b0dc6022c02285f70791002e27c800d0016005c012807300aa136c1ab880b06b6001a039c00b011613a401280170f2613e4104805509b60d5c21a85730876001c1e888690b15009612580178016009427c8fa1002e015426d84eb06ae156428b8ec121da0114004908f0ba6459a022c4f9014a022a00bc0250936002e012809b09f200340058045002e0ff41ea83cf0102001c2ac84eb001219cc0394017802e112c03e40178016011404d84f9001a2bf453680550ff2005c28485590102001c004807308fe094a03ec00b008a01f4618800d0016027c06d8b27229901f6005809b00f9027e005809b00fa002c022809b09f200340b687fd240e015426d84eb06ae15642848081000e0f6c039409b89f20ec203ec20901620022005c4eb09f2015426d89c30922002a039d14b1d7a3e542e990e080170a7c00c87930e8613e41e889c308da082402a842701ce0324141844b0ab20204039859f0012002c21588050e8e09140564073801a0264153817c804b0034000802500722c9c04c4025801a009400091190c0646f2012c0730026000401280c121fd01ce0098603230a000410e8081022a3faa032c0a72109018e2ff915a80bb003c02dc60504b9014e2ff800e809f03ac00340338c0e003e84581151f3d002e2d98269075100260058009001e44ea004c00922a1002e005914e801f18048a8400b822e3e5a004c60321c600642ff829f22a900164ae800f00fa00cc1dd8009078201cc00281d70002002c11a809b0eae013c3a88063013e028c21284e3066a223c44588b1113622fc2ca854702420282005c3bb078201cc002800100161f4c08d894b2279007e300914a80170014098800b0bf600140e98001078201cc1de83bf0bf200cc1bc801f01a6014c0dc8399072e016c057867f01a203cc45088bd114e22dc40f86b9051e45aa02dc0d3025a0f041de85fb077e17e43fb813b076a19fc29b854d01a222ec45e88a711121ad40ac4053817601940028001078201cc005801f01a617ec0e9800907760ef41df85f9001e0c143f0805b129e19ac0f5805d0a56028c2ec84ff05a203d433f805301a222b445783c5116902ee005801f0fee0c143f04065800a00041e080730016007c06983bd0bf60efc2fc80650fc20e541c780bd01aa19e426184a50b7e036445188970176221a05ec3bd0bf60efc2fc867f01bd01960058009001e02f40af854b00c902f63fb800500020f0403980d3077a17ec1df85f90a5616f405e80d901ea21fc06fc0d11142221405d889481b31c0c37540bd9172225c05e8886803f040c0da810f0fc2007c2a7894e8017002400580df020603641518005001e06ac02c812b03dd036606f80d901c60efc1de80df01b2164408185fb000a074c1e0807301c2049c08787e1025208e43e341278bf600140e983c100e60ab206cc5fb000a074c06c40df877a0efc06f80d5078201cc2fd800503a60abc00080d301a22284358812d03ae00cc11c806b11320c4c15b8223114e07cc3d140df800a037c0938131847201aa093c3bd0bf60efc2fc831306c61b3206fc0df01eb17ec00281d3078201cc2dc8400815f0ef400583bf001e12942f284c5097e0dcc05740e18732038415540e3877a0efc06a81030b22002400580e30b8e128c25f825881b30f0403980090016040c91580e507320ab2068c0d1229212048a640d1890a11fc8a94053855e0ef41df80d501a60eec89d87d9061e2282024c3e521c1007e1e08009077a002c07287e10b8614aa002c3c10012002c1df85f900a60364009801f000a01240688103021e16dc07a8119023a40aa07ac5fb0b9a069c16740d1805e18241df85f900a60f041dd8119023a40da024c00501b2004c1df85f900a60124068802f0c120f041dd811d22e1034607a82d080930b4440388f8800b001416e83bb026d001606c83bf0bf2014c1e083bb059a0b3c195832f000a00bc06881a100920d7c452889d03b2227a024c0d10776081c09b401f8092007c17d81310599012600585fb024e0b441678305027201241304139877e17e4029811d01b2004c1e083bb04f5049e06c801307820eec09c812704f504e61a3855281eb04e41668005800a0cb41958160800b0e3c00780f500b20d9c00241398206002400583650262100c1c9805882630ccc198816081b30f0409380d901f904ae1b7800481b30f0403983bb01b1043e004800b021d049e1df85f9092d043e1ca839701c503ee5d5913c81e70f041de83bf01aa101c45040738bf201ca050c323109e056c1d0822080f717ac2c785f48047011405080f100460004017807b01e603ec3b6851309f2043a03dc0a100f603c6078800680f701ec011411f80b22054100410f8102182413740a1878202840118001005e) (ReplayFast.packedGroup 6 0xdc2344005800a458c0298005001600a2002c00d000a029400182d100ca0cec020822f0e5a142401a803f014e003a020c0d300ee019401b83c1006a003c02d85ff0c0e3e6c05580190226484c810403580060b34032800b05c60102006c037226e011403d400580060b4419d80650e861a6c01185090e5a0e6c03d4003800a00d40018065001a010623a83e4806b00dc00180ad001b019400183e5006e002c006802d802611a2006c06500060f9400580050065000e00180190096060c16f8059000a000400180550016003c18285ff03c1000e00280030036000403280090f560b8c4e7802900f60b3c23e833b001a44fc07f8eba801b00a40328057005a02fa001c001000a019401b800d00821eac128803505c6273c00181cf059e029419d838f009a011c0f481c70f420d3c1b586a90c4618b431492450052019c26f843b05ce01ec05083ff009101ee01b873680cf00dc284814100f6008c39680b120f9013617182cf071e00d40e7803702190106002801b80020172006c001000a18341838813030a003400785ff064d003601b82e3059e02441a74005806e00341f8807506060be404c800700fa016403382cf0df60204020800b019e00140cd804d0c8a1d8403b848b003603944bb810503fe108405a404180ea0264020406786060be403a809900b20b84020c13700ea0be40208099000e01f418183f10c220034033809a80cb019404280698c22022a032c08500ea021404c800700ca019c09b800584661a64033800506060be402c83f1006e033c3f3819b0192058c083804d0c8a01a43a4809480cb021418182f90132001c02c807d07e200dc032800b019e1f9c0cd80c9013e0134322876100ee122c00d80e5020a0274373844280cb021417c8099000e01f418183f10c220034020806501371dcc04d823b017a044404f85b700de01dc0ba85bf094502f62ee8419033e234431783d3158e07f2032c08505f20c0c04c800707e21844032406f81d203b4037811080cb010404d823b017a019441d40bd801a260421084c1099e1774420409b82a21e9c31a4099939a005a045c2d1059a013e4e5804e810b003404c80850002022a042c00b001a021204cc09b00020034045c08b0131026e006809a817700dc84b8013210d028e05182c08163030c08a83091f2101ce005807281030c84286819e80ff003c099801e80f706cc076402788d20e3200fc02700f6273c07b8001001201fc17182cf001600dc3d58aa9060a0f04418847103260d3c024836703620dac354862d00ae003400f83ff0c02289c5c181231f3501fe000800b01ee01fa03dc027018a0204058800b006e01ea058c00b015f00dc056c013010d020604080370c122452040c0270026031439a407b87c602ba013c07b015a00040408027001641fc3009086810302b403d8081004f009c1538ad0815b01ec00080f905e5020603d8001016101ee040807b000e02b400980b1823204547a840ad806e030a03dc00b006e01ec05680af010e004c1f140afa1be004c87740ad80f6002c01b80870c12180400990e6814700344058174813f0c840df4091875a0d941b5818d038d01ee1e088310016003403e8739087e1f14153830313ce08cc3f3877909ee07dc14086a90c5201ec00d86af012203a40ba80d705810246065867a80f701bc2db80ed020a12844df4037812200dc03d40918076000404884230829024601b8071012200ec00083c1013e024c1f2409f86ba002c0e64091807600040488643164601c2048c00d221e181c30491af0016461a045c00d06d2002c18a4071918201c401d808900020264301837e80e301c401d800107ca022408a877080e301c4044803b00020f9408a84b480e3022c01d800107ca0224005860300e1022e08b80898076000422380890c0604747b8408980f600ec0008125088d01ee01d8001088e182403d803b0002050c223407b8016028c01d40658bba17ac1fd403b80ca00ec0c38303068e0b42032c0910075005e00b822d0c2205443d3807b0d19005e00b870b0f4e17d201dc08b0075012672981151c71009608b802480770194006803b0092002c04d4085803e44e2024c00d007644e4006801f007700dc044800f001600ec0048049013e021483f89cf0f56394c2478e9c810b002c056803b001211f417189cf08b2029404287fd022a481c2d48e38813f422408a8f9c80930034024803b01020224007800b022a0e8a044c05b0bfe015408a9086807b00f418e403b88c600ec843846300c100ee231803b0bfe1804007800b00ff04bc7c9403b8076118c032404d89e61aac2a684da807700ec02640178452184400b403b89a600ec04b404d809a022403cc603210e018608a8f9a809b01e4404804d0c0a01fa026c0791012027c32181d30032012c030804d0b190226269802f003a0222056c1151f25029605780ad014a451a03ac43f01e100160028074815f02bc8b040a58016029400740af822e3e82056c60122cd029e2ff9164814b17fc8b34039800200e41f240a38002028c30380c6814700042878f8a814344fc050826b1d761eac02940a1a28a01743938aa905c60bac167833b048e1ec43da884510ca1af415886ec813f44fc301805b21be01fe03f800e807701e4321822d00760c9404f870d01de191a04fc611045a18c40bf870b0329))) (q (ReplayFast.packedGroup 5 0xc4e6811b00610046008800d0006000407d4011801a18040008f9b0006000408b915a801b001c00180fd012e285a003c013000d002611e8007802200ec00080070776003404984150111001e0038017002201c40368010800f000c003801100760004229802e800f004400483bb012600ec0008089000e1052004c009000e0042004c003002200ec00a80010012005e00880830075005600880150c12000c046803a802b00ec000800700bd004600a80110651005600a83c3002e273405b40178002207c001801121ea000489a800b090d00560018011075643d48b88001003244d43628486800b000c04b822d00321c94047800504fd00460018603088245f2002c015045a1c944ea85f100ea005c002806a801700ac005400d80da01c2005c3090f0d00262299104800f000c00e8070800b0c0c0018097041a0a9402c40038006180c0018037000e0024005815300260012004c005006e004c8c140078c0e000a002c0050006003423a400380060014003802f000201fc0028007005e000402d8007005e006412184f109ea060c16d82df000600f44e0801100b2173c18282d110fa100c28f8095035a0022008c005000e00bc00080550016008c0074007803600440038001003e00dc30090ef00160e1200fc007006e000400d801321ed006e01b80110036002c234401b806e004401080068023004c003c007001b002c002800d1f36045405d400d800a014a004c68b0cf5001e0018005001a00240218007016615b423b84c9093218ec6e48002801b00140018423003e0172003c00d0006007c00380110d6604da003c00d0006007c0028007003600040078055004717fc00281e080370034001801f000a006c00786070765006e0068003003e00dc0098026800f0034001801f026e00340038002801b0ddc0014007803e006c002c0690606000c30b878f00ea027c00680cd000e01f415380230146001434c806e804702a4001400d80d20be418180030c2e1e3c03a800d059e0794014802300a21f1400f80dd081100a605c80f9001a000c30b878f00d20c0c17c82cf03ca01d437d8515081100360848068800b17942ee8581033d000e00182d1059a0014308804e800b001400680ba800b0194002803900c2003603280050072014c0328005007200d2002c005006e19141888003059a003400582e3015e00d4006c029001a0172014c003059a019401b802905b60f94016806500060b3401482db00660f92014c0050006201c1668065006e01cc00480a5001e17fc89b916322ca131c05d400d806e00040564005806e00140008013001a002c043400d80ca001400083e50026) (q (ReplayFast.packedGroup 1 0x2001c0050006025a002c1d70003002c0068001000a275400780250006000400289d500c6003a002c0090009002e00680110026273400585708027) (ReplayFast.packedGroup 0 0x3800300f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40454 : (runProg 6 (evenMask 217) (s40454,get4 s40454 0) p40454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h74 h77 h88 h89 h116 h118 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40454 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7300 u77 77),(R u65 Z19 65)⟩,⟨Z968,Z5106,Z968,Z968⟩,⟨Z1825,(R Z5837 u127 127),Z1825,Z1825⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6634 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z262,Z3885,(R Z7414 u77 77),Z262⟩,⟨(R (R Z1147 u88 88) u118 118),Z5259,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1993,Z6072,Z1993,Z1993⟩,⟨Z2840,Z6894,Z2840,Z2840⟩⟩,⟨⟨Z379,Z4775,Z7522,Z379⟩,⟨Z1395,Z5477,Z1395,Z1395⟩,⟨(R Z2185 u74 74),(R Z6232 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3156 u121 121),Z7065,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z677,Z4905,Z7670,Z677⟩,⟨(R u32 Z1576 32),Z5603,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u77 77),Z6398,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3439,(R Z7206 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7327 u118 118),(R u65 Z117 65)⟩,⟨Z1010,Z5145,Z1010,Z1010⟩,⟨Z1866,(R Z5887 u74 74),Z1866,Z1866⟩,⟨(R u116 Z2662 116),Z6704,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z288,Z4392,(R Z7444 u77 77),Z288⟩,⟨Z1190,Z5286,Z1190,Z1190⟩,⟨Z2023,Z6108,Z2023,Z2023⟩,⟨Z2985,(R Z6936 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R u9 Z460 9),Z4807,Z7544,(R u9 Z460 9)⟩,⟨(R u32 Z1426 32),(R Z5505 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,(R Z6276 u118 118),Z2229,Z2229⟩,⟨Z3207,Z7098,Z3207,Z3207⟩⟩,⟨⟨Z737,Z4957,Z7752,Z737⟩,⟨(R u32 Z1633 32),Z5695,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z6440,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3506,(R Z7226 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,Z7361,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1063 u5 5) u17 17),(R Z5186 u127 127),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨(R u113 Z2725 113),(R Z6756 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,(R Z4720 u127 127),(R Z7465 u77 77),Z320⟩,⟨(R u32 Z1218 32),Z5333,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6152 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6970,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z557,Z4828,Z7593,Z557⟩,⟨(R Z1489 u25 25),Z5540,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2255 48),(R Z6314 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3320,Z7154,Z3320,Z3320⟩⟩,⟨⟨(R Z774 u77 77),Z5030,(R Z7798 u118 118),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),Z6488,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R Z7256 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z187,Z3868,Z7394,Z187⟩,⟨(R Z1093 u81 81),Z5225,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1954,(R Z6036 u74 74),Z1954,Z1954⟩,⟨Z2797,Z6798,Z2797,Z2797⟩⟩,⟨⟨Z346,Z4754,Z7492,Z346⟩,⟨(R u89 Z1340 89),Z5424,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2136,(R Z6188 u74 74),Z2136,Z2136⟩,⟨Z3101,(R Z7037 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z613 u74 74),Z4863,Z7617,(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),(R Z5571 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z6350,Z2312,Z2312⟩,⟨Z3380,(R Z7185 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z920,Z5069,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5809,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6576,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3632,(R Z7276 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7307,(R u65 Z27 65)⟩,⟨Z980,Z5111,Z980,Z980⟩,⟨Z1845,Z5857,Z1845,Z1845⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6648,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4092,(R Z7419 u77 77),(R (R Z269 u2 2) u5 5)⟩,⟨Z1160,Z5263,Z1160,Z1160⟩,⟨Z2006,(R Z6084 u118 118),Z2006,Z2006⟩,⟨(R Z2866 u52 52),(R Z6905 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z392,Z4780,Z7527,Z392⟩,⟨(R u89 Z1400 89),Z5482,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨Z3165,(R Z7073 u77 77),Z3165,Z3165⟩⟩,⟨⟨Z689,Z4916,Z7734,Z689⟩,⟨(R u32 Z1580 32),(R Z5649 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z6410,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,(R Z7211 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z7334,(R u65 Z127 65)⟩,⟨Z1017,Z5150,Z1017,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5938,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z6714 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z292,(R Z4512 u127 127),(R Z7449 u77 77),Z292⟩,⟨Z1194,(R Z5291 u127 127),Z1194,Z1194⟩,⟨Z2027,Z6116,Z2027,Z2027⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6942 u77 77),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z475,Z4814,Z7551,Z475⟩,⟨(R u96 Z1440 96),Z5519,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6286,Z2235,Z2235⟩,⟨Z3228,Z7108,Z3228,Z3228⟩⟩,⟨⟨Z741,Z4971,(R Z7761 u118 118),Z741⟩,⟨(R u96 Z1646 96),(R Z5706 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6454,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3512,(R Z7231 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z175,Z3854,Z7367,Z175⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5197,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1923,Z5994,Z1923,Z1923⟩,⟨(R u50 Z2746 50),(R Z6761 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z329,Z4735,(R Z7472 u77 77),Z329⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z5362 u127 127),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6164,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3047 u121 121) u127 127),Z6994,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R Z561 u73 73),(R Z4848 u127 127),Z7597,(R Z561 u73 73)⟩,⟨(R u89 Z1505 89),(R Z5550 u127 127),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2269 112),(R Z6322 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3331,(R Z7164 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5056 u127 127),(R Z7823 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6540,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3589,(R Z7261 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z191,Z3872,(R Z7399 u77 77),Z191⟩,⟨Z1102,Z5231,Z1102,Z1102⟩,⟨Z1963,(R Z6044 u77 77),Z1963,Z1963⟩,⟨(R (R Z2810 u51 51) u53 53),Z6841,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z350,Z4760,Z7497,Z350⟩,⟨(R Z1359 u74 74),Z5429,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2155,(R Z6200 u74 74),Z2155,Z2155⟩,⟨Z3115,(R Z7041 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u9 Z619 9),(R Z4875 u127 127),Z7627,(R u9 Z619 9)⟩,⟨(R u96 Z1548 96),(R Z5576 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6362,Z2318,Z2318⟩,⟨Z3392,(R (R Z7190 u74 74) u77 77),Z3392,Z3392⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5073,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1800,Z5823,Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z6592,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3642,(R (R Z7285 u74 74) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3710,Z7312,(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z5128,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1850 116),Z5864,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6684 u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z277,Z4172,(R Z7424 u77 77),Z277⟩,⟨Z1165,(R Z5267 u127 127),Z1165,Z1165⟩,⟨Z2014,Z6092,Z2014,Z2014⟩,⟨(R u50 Z2957 50),(R (R Z6912 u74 74) u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z405 u88 88),Z4784,Z7532,(R Z405 u88 88)⟩,⟨Z1404,(R Z5487 u127 127),Z1404,Z1404⟩,⟨Z2209,Z6254,Z2209,Z2209⟩,⟨Z3177,(R Z7079 u77 77),Z3177,Z3177⟩⟩,⟨⟨Z697,Z4927,Z7739,Z697⟩,⟨(R u96 Z1600 96),Z5674,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6418,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R Z7215 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z7340,Z139⟩,⟨(R u116 Z1024 116),(R Z5164 u127 127),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1900,Z5960,Z1900,Z1900⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6741,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z296,Z4596,(R Z7454 u77 77),Z296⟩,⟨(R Z1198 u88 88),Z5304,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u48 Z2038 48),Z6124,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z6950,Z2999,Z2999⟩⟩,⟨⟨Z518,Z4818,Z7568,Z518⟩,⟨(R u96 Z1450 96),Z5529,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R Z6294 u77 77),Z2239,Z2239⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7132 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z748,Z4996,Z7774,Z748⟩,⟨(R u96 Z1651 96),Z5721,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z6462,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3519,(R Z7237 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z179,Z3859,Z7373,Z179⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z1931,(R Z6012 u118 118),Z1931,Z1931⟩,⟨Z2750,(R Z6779 u77 77),Z2750,Z2750⟩⟩,⟨⟨Z333,Z4741,(R (R Z7481 u77 77) u118 118),Z333⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z5389 u127 127),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),(R Z6172 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3074 u52 52),Z7006,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z567,Z4853,(R Z7607 u118 118),Z567⟩,⟨(R u32 Z1520 32),(R Z5558 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6334 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,(R Z7175 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5060,Z7827,(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u114 114),Z5764,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2465 48),(R Z6552 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3613,(R Z7265 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R Z7404 u77 77),(R u65 Z226 65)⟩,⟨Z1121,Z5236,Z1121,Z1121⟩,⟨(R Z1973 u118 118),Z6052,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2823,(R Z6858 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z354,(R Z4767 u127 127),Z7503,Z354⟩,⟨Z1380,Z5455,Z1380,Z1380⟩,⟨Z2164,(R (R Z6214 u74 74) u118 118),Z2164,Z2164⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7046 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u9 Z625 9),Z4880,Z7645,(R u9 Z625 9)⟩,⟨(R u96 Z1558 96),(R Z5580 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,Z6370,Z2329,Z2329⟩,⟨Z3397,(R (R (R Z7197 u74 74) u77 77) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z936,Z5088,Z936,Z936⟩,⟨Z1811,(R Z5827 u127 127),Z1811,Z1811⟩,⟨(R u112 Z2484 112),Z6604,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3649,(R Z7289 u74 74),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3758,Z7317,(R u65 Z71 65)⟩,⟨Z991,Z5140,Z991,Z991⟩,⟨(R u116 Z1856 116),(R Z5870 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2615 113),Z6692,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z284,Z4284,(R Z7430 u77 77),Z284⟩,⟨Z1186,Z5277,Z1186,Z1186⟩,⟨Z2019,Z6100,Z2019,Z2019⟩,⟨(R u50 Z2961 50),Z6922,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4802,Z7538,(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1418 32),(R Z5498 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2224,Z6264,Z2224,Z2224⟩,⟨Z3184,Z7088,Z3184,Z3184⟩⟩,⟨⟨(R Z723 u74 74),Z4937,Z7747,(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),(R Z5686 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6430 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3500,(R Z7220 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z160,Z3827,(R Z7357 u118 118),Z160⟩,⟨(R u116 Z1031 116),Z5173,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1907,Z5968,Z1907,Z1907⟩,⟨(R u113 Z2718 113),(R Z6751 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z4632,(R Z7459 u77 77),Z300⟩,⟨(R u32 Z1209 32),(R Z5312 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6138,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,Z6959,Z3018,Z3018⟩⟩,⟨⟨Z544,Z4823,Z7588,Z544⟩,⟨(R u96 Z1457 96),Z5536,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z6302 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7142,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z769,Z5014,(R Z7787 u118 118),Z769⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5728,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u48 Z2410 48),(R Z6476 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3525,(R (R Z7252 u74 74) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z183,Z3863,Z7380,Z183⟩,⟨Z1088,Z5218,Z1088,Z1088⟩,⟨Z1943,Z6026,Z1943,Z1943⟩,⟨(R Z2758 u53 53),(R Z6786 u77 77),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z342,(R Z4750 u127 127),(R Z7486 u77 77),Z342⟩,⟨Z1333,(R Z5417 u127 127),Z1333,Z1333⟩,⟨(R Z2130 u121 121),(R Z6180 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u116 Z3086 116),Z7020,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z590,Z4859,Z7611,Z590⟩,⟨(R u32 Z1531 32),Z5562,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z6342 u77 77),Z2295,Z2295⟩,⟨Z3357,(R Z7180 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z894,Z5064,(R Z7847 u118 118),Z894⟩,⟨Z1765,Z5791,Z1765,Z1765⟩,⟨(R u112 Z2472 112),Z6564,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3617,(R Z7271 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3880,(R Z7409 u77 77),(R u65 Z239 65)⟩,⟨(R Z1142 u88 88),Z5253,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1977,Z6064,Z1977,Z1977⟩,⟨(R Z2835 u127 127),Z6867,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z366,Z4771,Z7508,Z366⟩,⟨(R u89 Z1388 89),(R Z5463 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2170,(R Z6224 u74 74),Z2170,Z2170⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z7052 u74 74),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z634,(R Z4897 u127 127),Z7651,Z634⟩,⟨Z1572,Z5584,Z1572,Z1572⟩,⟨Z2338,(R Z6384 u118 118),Z2338,Z2338⟩,⟨Z3433,(R (R Z7201 u74 74) u77 77),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5100,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1815,(R Z5831 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2513 113),Z6620,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3658,(R Z7294 u77 77),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7302 u77 77) u118 118),(R u65 Z20 65)⟩,⟨Z970,Z5107,Z970,Z970⟩,⟨Z1827,(R Z5849 u127 127),Z1827,Z1827⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6636 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z263,Z3886,(R Z7415 u77 77),Z263⟩,⟨Z1148,Z5260,Z1148,Z1148⟩,⟨Z1994,Z6074,Z1994,Z1994⟩,⟨(R Z2862 u52 52),(R Z6896 u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z380,Z4776,Z7523,Z380⟩,⟨(R u89 Z1397 89),Z5478,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2186 u74 74),(R Z6234 u77 77),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7068 u77 77),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z678,Z4906,(R Z7679 u118 118),Z678⟩,⟨(R u32 Z1577 32),Z5608,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u77 77),Z6400,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3451,(R Z7207 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7329,(R u65 Z118 65)⟩,⟨(R Z1012 u52 52),Z5146,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1871,(R Z5895 u77 77),Z1871,Z1871⟩,⟨(R u116 Z2663 116),Z6708,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z289,Z4404,(R Z7445 u77 77),Z289⟩,⟨Z1191,Z5287,Z1191,Z1191⟩,⟨Z2024,(R Z6110 u77 77),Z2024,Z2024⟩,⟨Z2988,(R Z6937 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z465 9),Z4808,Z7545,(R u9 Z465 9)⟩,⟨(R u32 Z1430 32),(R Z5508 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z6280,Z2230,Z2230⟩,⟨(R Z3208 u118 118),Z7100,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z738,Z4960,Z7753,Z738⟩,⟨(R u32 Z1642 32),Z5696,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6442,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3508,(R Z7228 u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,Z7362,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1064 u17 17) u53 53),(R Z5189 u127 127),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨(R u113 Z2726 113),(R Z6757 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z4732 u127 127),(R (R Z7469 u77 77) u118 118),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5342,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6154,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3035,Z6972,Z3035,Z3035⟩⟩,⟨⟨Z558,Z4839,Z7594,Z558⟩,⟨(R u89 Z1497 89),(R Z5541 u127 127),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2259 48),(R Z6316 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,Z7155,Z3322,Z3322⟩⟩,⟨⟨Z775,(R Z5035 u127 127),Z7800,Z775⟩,⟨Z1712,Z5744,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6492,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R Z7257 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z188,Z3869,Z7395,Z188⟩,⟨(R Z1094 u81 81),Z5227,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1955,Z6038,Z1955,Z1955⟩,⟨Z2807,(R Z6813 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z347,Z4755,Z7493,Z347⟩,⟨(R u89 Z1342 89),Z5425,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2144,(R Z6194 u74 74),Z2144,Z2144⟩,⟨Z3105,(R (R Z7038 u74 74) u77 77),Z3105,Z3105⟩⟩,⟨⟨(R Z614 u74 74),Z4866,(R Z7623 u118 118),(R Z614 u74 74)⟩,⟨Z1544,Z5573,Z1544,Z1544⟩,⟨Z2313,Z6352,Z2313,Z2313⟩,⟨Z3384,(R Z7187 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z921,Z5070,Z921,Z921⟩,⟨Z1796,(R Z5813 u127 127),Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6584 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3633,(R Z7277 u74 74),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,Z7308,(R u65 Z30 65)⟩,⟨(R Z983 u81 81),(R Z5114 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1846,Z5858,Z1846,Z1846⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6652,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4096,(R Z7420 u77 77),(R (R Z270 u2 2) u5 5)⟩,⟨Z1161,Z5264,Z1161,Z1161⟩,⟨Z2007,Z6086,Z2007,Z2007⟩,⟨(R u116 Z2872 116),(R Z6907 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z401,Z4781,Z7528,Z401⟩,⟨(R u89 Z1401 89),Z5483,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2203,Z6244,Z2203,Z2203⟩,⟨Z3167,(R Z7075 u77 77),Z3167,Z3167⟩⟩,⟨⟨Z692,Z4921,(R Z7736 u118 118),Z692⟩,⟨(R u32 Z1581 32),(R Z5652 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z6412,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,(R Z7212 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7336,(R u65 Z128 65)⟩,⟨Z1018,Z5152,Z1018,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5954,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z6716 u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z293,Z4536,(R Z7450 u77 77),Z293⟩,⟨(R Z1195 u88 88),Z5293,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2028,Z6118,Z2028,Z2028⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6943 u77 77),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z478,Z4815,(R Z7557 u118 118),Z478⟩,⟨(R u96 Z1444 96),Z5524,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6288,Z2236,Z2236⟩,⟨Z3234,Z7109,Z3234,Z3234⟩⟩,⟨⟨Z742,(R Z4978 u127 127),(R Z7762 u118 118),Z742⟩,⟨(R u96 Z1647 96),(R Z5707 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6456,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3514,(R (R Z7233 u74 74) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z176,Z3855,Z7368,Z176⟩,⟨Z1070,Z5198,Z1070,Z1070⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u50 Z2747 50),(R Z6763 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z330,Z4736,(R Z7473 u77 77),Z330⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5363,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z6166,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3048 u121 121) u127 127),Z6997,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R Z562 u73 73),Z4850,(R Z7600 u118 118),(R Z562 u73 73)⟩,⟨Z1507,Z5551,Z1507,Z1507⟩,⟨(R u112 Z2273 112),(R Z6324 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,Z7167,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5057,(R Z7824 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1751,(R Z5749 u127 127),Z1751,Z1751⟩,⟨(R u48 Z2458 48),Z6542,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3591,(R Z7262 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z192,Z3873,(R Z7401 u77 77),Z192⟩,⟨Z1105,Z5232,Z1105,Z1105⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6843 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z351,Z4762,Z7498,Z351⟩,⟨Z1360,(R Z5430 u127 127),Z1360,Z1360⟩,⟨Z2156,(R Z6202 u74 74),Z2156,Z2156⟩,⟨Z3121,(R Z7043 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z621,Z4877,Z7628,Z621⟩,⟨(R u96 Z1549 96),Z5577,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6364,Z2319,Z2319⟩,⟨Z3393,(R (R Z7192 u74 74) u77 77),Z3393,Z3393⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5074,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1808,Z5824,Z1808,Z1808⟩,⟨(R u112 Z2481 112),Z6596,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3644,(R (R Z7286 u74 74) u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3733,Z7313,(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z5132,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1851,(R Z5865 u127 127),Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R Z6686 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z4212,(R Z7425 u77 77),Z281⟩,⟨Z1167,Z5269,Z1167,Z1167⟩,⟨Z2016,Z6094,Z2016,Z2016⟩,⟨Z2958,(R Z6914 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4785,(R Z7534 u118 118),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1405,Z5495,Z1405,Z1405⟩,⟨Z2217,Z6258,Z2217,Z2217⟩,⟨Z3179,Z7082,Z3179,Z3179⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4929,Z7741,(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1601 96),(R Z5679 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6420,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3488,(R Z7217 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z7353,Z141⟩,⟨(R u116 Z1025 116),Z5167,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1901,(R Z5962 u74 74),Z1901,Z1901⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6743 u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z297,(R Z4620 u127 127),(R (R Z7456 u77 77) u118 118),Z297⟩,⟨(R Z1199 u88 88),Z5305,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u48 Z2039 48),Z6130,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,Z6951,Z3005,Z3005⟩⟩,⟨⟨Z519,Z4820,Z7569,Z519⟩,⟨(R u96 Z1451 96),(R Z5531 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R Z6296 u77 77),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7133,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z749,(R Z5001 u127 127),(R Z7777 u118 118),Z749⟩,⟨(R u96 Z1653 96),Z5723,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),Z6464,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3521,(R Z7248 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z180,Z3860,Z7374,Z180⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨Z1932,Z6014,Z1932,Z1932⟩,⟨(R u50 Z2752 50),(R Z6780 u77 77),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z336,Z4743,(R (R Z7482 u77 77) u118 118),Z336⟩,⟨Z1307,Z5391,Z1307,Z1307⟩,⟨Z2083,(R (R Z6174 u74 74) u77 77),Z2083,Z2083⟩,⟨(R Z3077 u52 52),(R Z7011 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z574,Z4854,Z7608,Z574⟩,⟨(R u32 Z1521 32),Z5559,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z6336 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,(R Z7176 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5061,Z7831,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1761 u114 114),(R Z5767 u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2466 48),Z6554,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3614,(R (R Z7267 u74 74) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,(R (R Z7406 u77 77) u118 118),(R u65 Z227 65)⟩,⟨Z1126,Z5237,Z1126,Z1126⟩,⟨(R Z1974 u118 118),Z6054,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2829,(R Z6864 u118 118),Z2829,Z2829⟩⟩,⟨⟨Z356,Z4768,Z7504,Z356⟩,⟨(R Z1381 u25 25),Z5456,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2165,(R (R Z6216 u74 74) u118 118),Z2165,Z2165⟩,⟨Z3139,(R (R Z7048 u74 74) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z628,(R Z4882 u127 127),(R Z7647 u118 118),Z628⟩,⟨(R u96 Z1559 96),Z5581,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z6372,Z2332,Z2332⟩,⟨Z3399,(R (R Z7198 u74 74) u77 77),Z3399,Z3399⟩⟩,⟨⟨Z941,Z5091,Z941,Z941⟩,⟨Z1812,Z5828,Z1812,Z1812⟩,⟨(R u112 Z2485 112),(R Z6612 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3651,(R Z7290 u74 74),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3759,Z7318,(R Z87 u74 74)⟩,⟨Z992,Z5141,Z992,Z992⟩,⟨(R u116 Z1858 116),(R Z5871 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2616 113),Z6696,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z4288,(R Z7431 u77 77),Z285⟩,⟨Z1187,Z5280,Z1187,Z1187⟩,⟨Z2020,(R Z6102 u74 74),Z2020,Z2020⟩,⟨Z2962,(R Z6932 u77 77),Z2962,Z2962⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4803,Z7539,(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1419 32),Z5499,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z6266,Z2226,Z2226⟩,⟨Z3191,(R Z7090 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z724,Z4938,(R Z7749 u118 118),Z724⟩,⟨(R u32 Z1627 32),(R Z5692 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),(R Z6432 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3501,(R (R Z7222 u74 74) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z7358,Z161⟩,⟨(R Z1036 u88 88),Z5183,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1911,(R Z5970 u77 77),Z1911,Z1911⟩,⟨(R u113 Z2719 113),(R Z6752 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z4640,(R Z7460 u77 77),Z308⟩,⟨(R u32 Z1210 32),Z5313,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6140,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6961,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4824,Z7589,Z545⟩,⟨Z1466,Z5537,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z6304 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7147 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z5015,(R Z7788 u118 118),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5730,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),Z6478,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,(R Z7253 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z184,Z3864,(R Z7388 u118 118),Z184⟩,⟨(R Z1089 u81 81),(R Z5221 u127 127),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1946,Z6030,Z1946,Z1946⟩,⟨Z2787,(R (R Z6788 u77 77) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z343,Z4751,(R Z7487 u77 77),Z343⟩,⟨(R u89 Z1335 89),Z5420,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6182 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u116 Z3087 116),Z7021,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z591,Z4860,(R Z7613 u118 118),Z591⟩,⟨(R u32 Z1532 32),Z5563,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,(R Z6344 u77 77),Z2300,Z2300⟩,⟨Z3359,(R Z7181 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u50 Z896 50),Z5065,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5792,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6570,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3618,(R (R Z7273 u74 74) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3881,(R Z7410 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1143 u88 88) u118 118),Z5255,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1984,Z6066,Z1984,Z1984⟩,⟨(R Z2837 u127 127),Z6868,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z374,Z4772,Z7509,Z374⟩,⟨(R u89 Z1389 89),Z5464,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2176,(R Z6226 u74 74),Z2176,Z2176⟩,⟨(R (R Z3153 u121 121) u127 127),Z7054,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨(R u9 Z637 9),(R Z4900 u127 127),(R Z7655 u118 118),(R u9 Z637 9)⟩,⟨(R u32 Z1573 32),(R Z5585 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z6388,Z2342,Z2342⟩,⟨Z3434,(R Z7202 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5101 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨(R u113 Z2516 113),Z6622,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3660,(R Z7295 u77 77),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7303 u77 77),(R u65 Z23 65)⟩,⟨Z971,Z5109,Z971,Z971⟩,⟨(R Z1843 u52 52),(R Z5852 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6638,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z267,Z4020,(R Z7416 u77 77),Z267⟩,⟨Z1154,Z5261,Z1154,Z1154⟩,⟨Z1996,Z6076,Z1996,Z1996⟩,⟨Z2864,(R (R Z6902 u74 74) u77 77),Z2864,Z2864⟩⟩,⟨⟨Z383,Z4778,Z7524,Z383⟩,⟨(R u89 Z1398 89),Z5479,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2187 u74 74),Z6238,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3158,(R Z7069 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z679,Z4910,(R Z7681 u118 118),Z679⟩,⟨(R u32 Z1578 32),Z5610,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2347 u77 77),Z6402,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3452,(R Z7208 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7331,(R u65 Z125 65)⟩,⟨(R Z1014 u52 52),(R Z5147 u127 127),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1873,Z5907,Z1873,Z1873⟩,⟨(R u116 Z2664 116),Z6710,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z290,Z4452,(R Z7446 u77 77),Z290⟩,⟨Z1192,Z5288,Z1192,Z1192⟩,⟨Z2025,(R Z6112 u77 77),Z2025,Z2025⟩,⟨Z2991,(R Z6939 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z471,Z4811,(R Z7547 u118 118),Z471⟩,⟨(R u32 Z1431 32),Z5511,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z6282,Z2231,Z2231⟩,⟨(R Z3210 u118 118),(R Z7102 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z739,(R Z4965 u127 127),(R Z7759 u118 118),Z739⟩,⟨(R u96 Z1643 96),(R Z5697 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6444,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3509,(R Z7229 u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z173,Z3852,(R Z7365 u118 118),Z173⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5192 u127 127),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1920,Z5990,Z1920,Z1920⟩,⟨(R Z2731 u118 118),(R (R Z6759 u74 74) u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4733,(R Z7470 u77 77),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5353,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6156,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3045,Z6973,Z3045,Z3045⟩⟩,⟨⟨(R Z559 u73 73),Z4843,Z7595,(R Z559 u73 73)⟩,⟨(R u89 Z1499 89),Z5543,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2260 48),(R Z6318 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩,⟨⟨Z777,Z5042,Z7802,Z777⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6534,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3578,(R Z7258 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z189,Z3870,Z7396,Z189⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z1957,Z6040,Z1957,Z1957⟩,⟨(R (R Z2808 u51 51) u53 53),Z6819,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z348,Z4757,Z7494,Z348⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2145,(R Z6196 u74 74),Z2145,Z2145⟩,⟨Z3108,(R Z7039 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z616,Z4868,(R Z7625 u118 118),Z616⟩,⟨(R u96 Z1546 96),Z5574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z6354,Z2314,Z2314⟩,⟨Z3385,(R (R Z7188 u74 74) u77 77),Z3385,Z3385⟩⟩,⟨⟨Z923,Z5071,Z923,Z923⟩,⟨Z1797,(R Z5815 u127 127),Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z6586,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3639,(R (R Z7283 u74 74) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3704,Z7310,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z984 u81 81),Z5117,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 Z1847 116),(R Z5859 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6676 u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4124,(R Z7421 u77 77),(R (R Z272 u2 2) u5 5)⟩,⟨Z1162,Z5265,Z1162,Z1162⟩,⟨Z2009,Z6088,Z2009,Z2009⟩,⟨(R (R Z2890 u88 88) u118 118),(R Z6908 u74 74),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z4782,Z7530,(R Z403 u88 88)⟩,⟨(R u89 Z1402 89),Z5484,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2204,Z6246,Z2204,Z2204⟩,⟨Z3168,(R (R Z7077 u77 77) u118 118),Z3168,Z3168⟩⟩,⟨⟨Z694,Z4923,Z7737,Z694⟩,⟨(R u32 Z1582 32),(R Z5671 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z6414,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,(R Z7213 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R Z7338 u118 118),(R u65 Z129 65)⟩,⟨(R u116 Z1019 116),Z5157,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5956,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z6724,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z294,Z4560,(R Z7451 u77 77),Z294⟩,⟨(R Z1196 u88 88),Z5298,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨(R (R Z2997 u114 114) u121 121),Z6946,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z512,Z4816,(R Z7558 u118 118),Z512⟩,⟨(R u96 Z1445 96),Z5526,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,Z6290,Z2237,Z2237⟩,⟨Z3235,(R Z7113 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z746,Z4981,Z7763,Z746⟩,⟨(R u96 Z1648 96),Z5712,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6458,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3515,(R Z7234 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z177,Z3856,Z7369,Z177⟩,⟨Z1071,Z5203,Z1071,Z1071⟩,⟨Z1927,Z5998,Z1927,Z1927⟩,⟨Z2748,Z6765,Z2748,Z2748⟩⟩,⟨⟨Z331,Z4737,(R (R Z7479 u77 77) u118 118),Z331⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5368,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6168,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3051 u121 121) u127 127),Z7000,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨(R Z564 u73 73),Z4851,Z7601,(R Z564 u73 73)⟩,⟨(R u89 Z1510 89),Z5553,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2274 112),(R (R Z6330 u77 77) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,(R (R Z7173 u74 74) u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5058,(R Z7825 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1753,(R Z5752 u127 127),Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z6544,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3596,(R Z7263 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z193,Z3874,(R Z7402 u77 77),Z193⟩,⟨Z1112,Z5233,Z1112,Z1112⟩,⟨(R Z1971 u118 118),Z6048,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2816,Z6845,Z2816,Z2816⟩⟩,⟨⟨Z352,Z4763,Z7500,Z352⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨Z2159,(R Z6206 u74 74),Z2159,Z2159⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7044 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z622,Z4878,Z7643,Z622⟩,⟨(R u96 Z1556 96),Z5578,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6366,Z2326,Z2326⟩,⟨Z3394,(R (R Z7193 u74 74) u77 77),Z3394,Z3394⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5078,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1809,Z5825,Z1809,Z1809⟩,⟨(R u112 Z2482 112),Z6598,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3645,(R Z7287 u74 74),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7315 u118 118),(R u65 Z67 65)⟩,⟨Z989,(R Z5137 u127 127),Z989,Z989⟩,⟨(R u116 Z1852 116),(R Z5867 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2613 113),(R Z6688 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z4224,(R Z7427 u77 77),Z282⟩,⟨Z1168,Z5271,Z1168,Z1168⟩,⟨Z2017,Z6096,Z2017,Z2017⟩,⟨Z2959,(R Z6916 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4794,Z7535,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1406,Z5496,Z1406,Z1406⟩,⟨Z2218,Z6260,Z2218,Z2218⟩,⟨Z3181,Z7085,Z3181,Z3181⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4931,(R Z7743 u118 118),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1603 96),Z5681,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z6422,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3489,(R Z7218 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3825,Z7354,Z158⟩,⟨Z1029,Z5168,Z1029,Z1029⟩,⟨Z1905,(R Z5964 u74 74),Z1905,Z1905⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6748 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z298,Z4624,(R Z7457 u77 77),Z298⟩,⟨(R u32 Z1203 32),(R Z5306 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z6134,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,Z6952,Z3006,Z3006⟩⟩,⟨⟨Z522,Z4821,Z7571,Z522⟩,⟨(R u96 Z1452 96),Z5533,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R Z6298 u77 77),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7134,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z5002,Z7779,Z767⟩,⟨(R u96 Z1654 96),(R Z5724 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),Z6466,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3522,(R Z7249 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z181,Z3861,Z7375,Z181⟩,⟨Z1082,Z5216,Z1082,Z1082⟩,⟨Z1934,Z6016,Z1934,Z1934⟩,⟨(R u50 Z2753 50),(R Z6781 u77 77),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z340,Z4745,(R Z7483 u77 77),Z340⟩,⟨Z1327,(R Z5407 u127 127),Z1327,Z1327⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6176 u74 74) u77 77),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3078 u52 52),(R Z7017 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z579,Z4857,Z7609,Z579⟩,⟨(R u32 Z1522 32),Z5560,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6338 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3351,(R Z7178 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5062,(R Z7843 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1762 u114 114),(R Z5785 u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2467 48),Z6556,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3615,(R Z7268 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3878,(R Z7407 u77 77),(R u65 Z232 65)⟩,⟨Z1127,Z5242,Z1127,Z1127⟩,⟨(R Z1975 u118 118),Z6056,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2832,Z6865,Z2832,Z2832⟩⟩,⟨⟨Z359,Z4769,Z7505,Z359⟩,⟨(R Z1383 u25 25),Z5459,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2167,(R Z6218 u74 74),Z2167,Z2167⟩,⟨Z3140,(R Z7049 u74 74),Z3140,Z3140⟩⟩,⟨⟨(R u9 Z630 9),Z4894,Z7648,(R u9 Z630 9)⟩,⟨(R u96 Z1560 96),Z5582,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z6374,Z2333,Z2333⟩,⟨Z3403,(R (R Z7199 u74 74) u77 77),Z3403,Z3403⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5092,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1813,Z5829,Z1813,Z1813⟩,⟨(R u112 Z2487 112),Z6614,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3654,(R Z7291 u74 74),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3760,Z7319,(R u65 Z115 65)⟩,⟨Z995,Z5142,Z995,Z995⟩,⟨(R u116 Z1860 116),(R Z5872 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2617 113),Z6698,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z4296,(R Z7432 u77 77),Z286⟩,⟨Z1188,Z5281,Z1188,Z1188⟩,⟨Z2021,(R Z6104 u74 74),Z2021,Z2021⟩,⟨Z2965,(R Z6933 u77 77),Z2965,Z2965⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4804,(R Z7541 u118 118),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1420 32),Z5501,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,Z6268,Z2227,Z2227⟩,⟨Z3203,Z7092,Z3203,Z3203⟩⟩,⟨⟨Z735,Z4942,Z7750,Z735⟩,⟨(R u32 Z1628 32),Z5693,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6434,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3503,(R Z7223 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3829,Z7359,(R (R Z162 u2 2) u3 3)⟩,⟨Z1042,Z5184,Z1042,Z1042⟩,⟨Z1912,Z5974,Z1912,Z1912⟩,⟨(R u113 Z2720 113),(R Z6754 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,(R Z4648 u127 127),(R Z7461 u77 77),Z309⟩,⟨(R u32 Z1215 32),Z5322,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6142,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6962,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z547,(R Z4825 u127 127),Z7590,Z547⟩,⟨Z1486,Z5538,Z1486,Z1486⟩,⟨(R u48 Z2249 48),(R Z6310 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7149,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z5016,(R Z7790 u118 118),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5731 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),Z6480,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,(R Z7254 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z185,Z3866,(R Z7389 u118 118),Z185⟩,⟨(R Z1090 u81 81),Z5223,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1950,Z6032,Z1950,Z1950⟩,⟨Z2795,(R Z6789 u77 77),Z2795,Z2795⟩⟩,⟨⟨Z344,Z4752,(R Z7488 u77 77),Z344⟩,⟨(R u89 Z1337 89),Z5422,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6184 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u116 Z3092 116),(R Z7027 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z599,Z4861,Z7614,Z599⟩,⟨(R u32 Z1533 32),Z5564,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R Z6346 u77 77),Z2306,Z2306⟩,⟨Z3372,(R (R Z7183 u74 74) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u50 Z898 50),Z5066,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5794,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6572,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3619,(R Z7274 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z247,Z3883,(R Z7411 u77 77),Z247⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z5257 u127 127),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1989,Z6068,Z1989,Z1989⟩,⟨(R Z2838 u127 127),(R Z6875 u118 118),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z377,Z4773,Z7510,Z377⟩,⟨(R u89 Z1390 89),Z5473,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2179,(R Z6228 u74 74),Z2179,Z2179⟩,⟨(R (R Z3154 u121 121) u127 127),Z7058,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z671,(R Z4903 u127 127),(R Z7668 u118 118),Z671⟩,⟨(R u32 Z1574 32),(R Z5586 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u77 77),Z6392,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3436,(R Z7203 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5104,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z5834 u127 127),Z1818,Z1818⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6624,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3663,(R Z7297 u77 77),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7304 u77 77),(R u65 Z24 65)⟩,⟨Z979,Z5110,Z979,Z979⟩,⟨(R Z1844 u52 52),(R Z5856 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6640,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4032,(R (R Z7418 u77 77) u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,Z5262,Z1159,Z1159⟩,⟨Z2004,(R Z6082 u118 118),Z2004,Z2004⟩,⟨(R Z2865 u52 52),(R Z6903 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z386,Z4779,(R Z7526 u118 118),Z386⟩,⟨(R u89 Z1399 89),(R Z5480 u127 127),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2188 u74 74),Z6240,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3163,(R Z7072 u77 77),Z3163,Z3163⟩⟩,⟨⟨Z680,Z4911,Z7733,Z680⟩,⟨(R u32 Z1579 32),(R Z5624 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6404,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,(R (R Z7210 u74 74) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z7333,(R u65 Z126 65)⟩,⟨(R Z1015 u52 52),Z5148,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5934 u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2671 116),Z6712,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z291,Z4484,(R (R Z7448 u77 77) u118 118),Z291⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨Z2026,Z6114,Z2026,Z2026⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6941 u77 77) u118 118),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z472,(R Z4812 u127 127),Z7548,Z472⟩,⟨(R u32 Z1432 32),Z5513,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z6284,Z2232,Z2232⟩,⟨Z3222,Z7104,Z3222,Z3222⟩⟩,⟨⟨Z740,Z4969,(R Z7760 u118 118),Z740⟩,⟨(R u96 Z1644 96),(R Z5704 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6448,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3510,(R Z7230 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z174,Z3853,Z7366,Z174⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5193,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1922,Z5992,Z1922,Z1922⟩,⟨(R u50 Z2745 50),(R Z6760 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4734,(R Z7471 u77 77),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z5357,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),Z6160,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3046 u121 121) u127 127),Z6975,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨(R Z560 u73 73),Z4846,Z7596,(R Z560 u73 73)⟩,⟨(R u89 Z1503 89),Z5547,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2261 48),(R Z6320 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3328,(R Z7163 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5053 u127 127),(R Z7809 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5746 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2436 112),Z6536,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3579,(R (R Z7260 u74 74) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z190,Z3871,(R Z7398 u77 77),Z190⟩,⟨Z1101,Z5230,Z1101,Z1101⟩,⟨Z1959,(R Z6042 u77 77),Z1959,Z1959⟩,⟨(R (R Z2809 u51 51) u53 53),Z6822,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z349,Z4758,(R Z7496 u118 118),Z349⟩,⟨Z1351,Z5427,Z1351,Z1351⟩,⟨Z2146,(R Z6198 u74 74),Z2146,Z2146⟩,⟨Z3109,(R Z7040 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R Z617 u74 74),Z4870,(R Z7626 u118 118),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z5575,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z6356,Z2315,Z2315⟩,⟨Z3388,(R (R Z7189 u74 74) u77 77),Z3388,Z3388⟩⟩,⟨⟨Z926,(R Z5072 u127 127),Z926,Z926⟩,⟨Z1798,(R Z5816 u127 127),Z1798,Z1798⟩,⟨(R u112 Z2479 112),Z6588,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3641,(R (R Z7284 u74 74) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3708,Z7311,(R u65 Z62 65)⟩,⟨(R Z985 u81 81),Z5122,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1848,(R Z5862 u127 127),Z1848,Z1848⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6680 u118 118),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z276,Z4164,(R Z7422 u77 77),Z276⟩,⟨Z1164,Z5266,Z1164,Z1164⟩,⟨Z2010,Z6090,Z2010,Z2010⟩,⟨Z2946,(R Z6910 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z404 u88 88),(R Z4783 u127 127),Z7531,(R Z404 u88 88)⟩,⟨Z1403,Z5486,Z1403,Z1403⟩,⟨Z2205,Z6248,Z2205,Z2205⟩,⟨Z3175,(R Z7078 u77 77),Z3175,Z3175⟩⟩,⟨⟨Z695,Z4926,Z7738,Z695⟩,⟨(R u96 Z1599 96),Z5673,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6416,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,(R Z7214 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,Z7339,(R u65 Z130 65)⟩,⟨Z1023,Z5160,Z1023,Z1023⟩,⟨Z1899,Z5958,Z1899,Z1899⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6731 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z295,Z4592,(R Z7452 u77 77),Z295⟩,⟨(R Z1197 u88 88),Z5303,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u48 Z2035 48),Z6122,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),Z6947,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u9 Z513 9),Z4817,Z7563,(R u9 Z513 9)⟩,⟨(R u96 Z1446 96),Z5528,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z6292,Z2238,Z2238⟩,⟨Z3264,Z7129,Z3264,Z3264⟩⟩,⟨⟨Z747,Z4992,Z7773,Z747⟩,⟨(R u96 Z1650 96),Z5720,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),Z6460,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3517,(R Z7235 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z178,Z3858,(R Z7372 u118 118),Z178⟩,⟨Z1072,Z5208,Z1072,Z1072⟩,⟨Z1930,Z6002,Z1930,Z1930⟩,⟨Z2749,Z6769,Z2749,Z2749⟩⟩,⟨⟨Z332,Z4740,(R (R Z7480 u77 77) u118 118),Z332⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5375,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),(R Z6170 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,(R Z7004 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z565,Z4852,Z7605,Z565⟩,⟨(R Z1516 u77 77),Z5557,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2275 112),(R (R Z6332 u77 77) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,(R Z7174 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5059,(R Z7826 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1756,(R Z5760 u127 127),Z1756,Z1756⟩,⟨(R u48 Z2462 48),(R Z6550 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3602,(R Z7264 u74 74),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R Z7403 u77 77),(R u65 Z221 65)⟩,⟨Z1114,(R Z5234 u127 127),Z1114,Z1114⟩,⟨Z1972,Z6050,Z1972,Z1972⟩,⟨Z2817,Z6856,Z2817,Z2817⟩⟩,⟨⟨Z353,Z4766,Z7502,Z353⟩,⟨Z1378,(R Z5453 u127 127),Z1378,Z1378⟩,⟨Z2162,(R Z6208 u74 74),Z2162,Z2162⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7045 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u9 Z624 9),Z4879,Z7644,(R u9 Z624 9)⟩,⟨(R u96 Z1557 96),Z5579,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6368,Z2327,Z2327⟩,⟨Z3395,(R (R Z7195 u74 74) u77 77),Z3395,Z3395⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5083,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1810,Z5826,Z1810,Z1810⟩,⟨(R u112 Z2483 112),Z6600,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3647,(R Z7288 u74 74),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3756,Z7316,(R u65 Z68 65)⟩,⟨Z990,Z5139,Z990,Z990⟩,⟨(R u116 Z1854 116),(R Z5868 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z4236,(R (R Z7429 u77 77) u118 118),Z283⟩,⟨Z1185,Z5272,Z1185,Z1185⟩,⟨Z2018,Z6098,Z2018,Z2018⟩,⟨(R u50 Z2960 50),Z6918,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4799,Z7536,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1411,Z5497,Z1411,Z1411⟩,⟨Z2219,Z6262,Z2219,Z2219⟩,⟨Z3182,Z7086,Z3182,Z3182⟩⟩,⟨⟨(R Z721 u77 77),Z4932,Z7745,(R Z721 u77 77)⟩,⟨(R u96 Z1604 96),Z5684,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6424,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3498,(R Z7219 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z7355,Z159⟩,⟨(R u116 Z1030 116),(R Z5171 u127 127),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1906,Z5966,Z1906,Z1906⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6749 u74 74) u77 77),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z299,Z4628,(R Z7458 u77 77),Z299⟩,⟨(R u32 Z1206 32),(R Z5309 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z6136,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,Z6956,Z3009,Z3009⟩⟩,⟨⟨Z531,Z4822,(R Z7573 u118 118),Z531⟩,⟨(R u96 Z1456 96),Z5534,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,(R Z6300 u77 77),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7140 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z768,Z5007,Z7781,Z768⟩,⟨(R u96 Z1657 96),Z5727,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z6468,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3524,(R Z7250 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z182,Z3862,(R Z7378 u118 118),Z182⟩,⟨Z1083,Z5217,Z1083,Z1083⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨Z2754,(R Z6784 u77 77),Z2754,Z2754⟩⟩,⟨⟨Z341,Z4746,(R Z7484 u77 77),Z341⟩,⟨(R Z1329 u25 25),(R Z5414 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2110,(R Z6178 u74 74),Z2110,Z2110⟩,⟨(R u116 Z3080 116),Z7019,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z588,(R Z4858 u127 127),Z7610,Z588⟩,⟨(R u32 Z1523 32),Z5561,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6340 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3352,(R Z7179 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z883,Z5063,(R Z7846 u118 118),Z883⟩,⟨(R Z1763 u114 114),(R Z5788 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2471 48),Z6560,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3616,(R Z7269 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R Z7408 u77 77),(R u65 Z233 65)⟩,⟨Z1138,Z5252,Z1138,Z1138⟩,⟨(R Z1976 u118 118),Z6062,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2834 u127 127),Z6866,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z365,Z4770,(R Z7507 u118 118),Z365⟩,⟨Z1385,Z5462,Z1385,Z1385⟩,⟨Z2168,(R Z6220 u74 74),Z2168,Z2168⟩,⟨Z3151,(R Z7050 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R u9 Z631 9),Z4896,Z7649,(R u9 Z631 9)⟩,⟨(R u96 Z1561 96),(R Z5583 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,Z6376,Z2335,Z2335⟩,⟨Z3432,(R (R Z7200 u74 74) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5097,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1814,Z5830,Z1814,Z1814⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3656,(R Z7293 u77 77),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3761,Z7322,(R u65 Z116 65)⟩,⟨Z997,Z5143,Z997,Z997⟩,⟨(R u116 Z1863 116),Z5874,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2660 116),Z6700,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z287,Z4352,(R Z7433 u77 77),Z287⟩,⟨Z1189,(R Z5284 u127 127),Z1189,Z1189⟩,⟨Z2022,Z6106,Z2022,Z2022⟩,⟨Z2984,(R Z6934 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z4805,Z7543,(R (R u9 Z429 9) u25 25)⟩,⟨(R u32 Z1425 32),(R Z5502 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R Z6274 u118 118),Z2228,Z2228⟩,⟨(R Z3206 u118 118),Z7097,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z736,Z4952,Z7751,Z736⟩,⟨(R u32 Z1629 32),Z5694,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6436,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3505,(R Z7224 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3830,Z7360,(R (R Z163 u2 2) u3 3)⟩,⟨Z1044,Z5185,Z1044,Z1044⟩,⟨Z1913,Z5978,Z1913,Z1913⟩,⟨(R u113 Z2724 113),(R Z6755 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z310,Z4664,(R (R Z7463 u77 77) u118 118),Z310⟩,⟨(R u32 Z1216 32),Z5332,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z6150 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6966 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z548,Z4827,(R Z7592 u118 118),Z548⟩,⟨(R Z1488 u25 25),Z5539,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2254 48),(R Z6312 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3318,(R Z7153 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z773 u77 77),(R Z5028 u127 127),Z7791,(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),Z6484,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3564,(R Z7255 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z186,Z3867,Z7392,Z186⟩,⟨(R Z1091 u81 81),Z5224,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1951,(R Z6034 u74 74),Z1951,Z1951⟩,⟨Z2796,(R Z6790 u77 77),Z2796,Z2796⟩⟩,⟨⟨Z345,Z4753,Z7491,Z345⟩,⟨(R u89 Z1338 89),Z5423,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6186 u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u116 Z3093 116),(R Z7028 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z600,Z4862,Z7615,Z600⟩,⟨(R u32 Z1534 32),(R Z5565 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R Z6348 u77 77),Z2310,Z2310⟩,⟨Z3378,(R Z7184 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5068,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5807,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6574,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3620,(R Z7275 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z261,Z3884,(R Z7413 u77 77),Z261⟩,⟨(R (R Z1145 u88 88) u118 118),Z5258,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1990,Z6070,Z1990,Z1990⟩,⟨(R Z2839 u127 127),Z6887,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z378,Z4774,Z7511,Z378⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨(R Z2184 u74 74),(R Z6230 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3155 u127 127),(R Z7063 u118 118),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z676,Z4904,Z7669,Z676⟩,⟨(R u32 Z1575 32),(R Z5597 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u77 77),Z6396,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3437,(R Z7205 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z967,Z5105,Z967,Z967⟩,⟨Z1822,(R Z5836 u127 127),Z1822,Z1822⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6628,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3665,(R Z7298 u77 77),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40454 ok40454)
