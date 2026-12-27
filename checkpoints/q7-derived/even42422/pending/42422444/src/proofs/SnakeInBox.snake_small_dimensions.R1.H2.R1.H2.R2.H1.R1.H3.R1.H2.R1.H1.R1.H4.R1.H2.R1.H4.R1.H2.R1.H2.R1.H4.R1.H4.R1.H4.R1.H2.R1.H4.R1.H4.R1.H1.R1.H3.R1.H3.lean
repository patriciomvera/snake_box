import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s25970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600770206279531741200) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 945844441829752844) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806735) (lf 1107996570014367818) (lf 61028331806735) (lf 61028331806735)) (lf 1990867)) (node (node (lf 110512261243017) (lf 9150368772665060474908) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 16375906465) (lf 11879702697) (lf 11879702697)) (lf 65426781003799) (lf 9445872513900345000124)) (node (node (lf 7600770206283894702214) (lf 7527172396562072010796) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 67624059232283) (lf 738667313829609480) (lf 67624059232283) (lf 67624059232283)) (lf 14832853197) (lf 3490079)) (node (node (lf 963870386017198214) (lf 9372026955618059157562) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 5704884297) (lf 134149948391438) (lf 5704884297) (lf 5704884297)) (lf 16712081577) (lf 3375473))) (node (node (node (lf 73733) (lf 9371765723749927010320) (lf 73733) (lf 73733)) (node (lf 11879653543) (lf 891801246435426318) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297862) (lf 1098993768940060710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1684415537855774774)) (node (node (lf 5033385995) (lf 9150566931048665137180) (lf 5033385995) (lf 5033385995)) (node (lf 169328817668149) (lf 141303620091942) (lf 169328817668149) (lf 169328817668149)) (lf 9076770979996205891734) (lf 2105597)) (node (node (lf 97316510998665) (lf 9298059828740921819182) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107381) (lf 1125990075923906568) (lf 12685107381) (lf 12685107381)) (lf 17114587355) (lf 3391789)) (node (node (lf 50029859659795) (lf 9372062995410194464846) (lf 50029859659795) (lf 50029859659795)) (node (lf 118210990497927) (lf 1107975678353915926) (lf 118210990497927) (lf 118210990497927)) (lf 15772262573) (lf 3473785))) (node (node (node (lf 2617434119) (lf 6862891440528599253016) (lf 2617434119) (lf 2617434119)) (node (lf 1351112876781576204) (lf 1157555956185153558) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 16174948559) (lf 1108019662308687946) (lf 16174948559) (lf 16174948559)) (lf 13872528070710259286072)) (node (node (lf 95118293049483) (lf 9371729702649489375262) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 141304022384682) (lf 1499191) (lf 1499191)) (lf 16711884953) (lf 3482023)) (node (node (lf 14295670937) (lf 9371927869829187059758) (lf 14295670937) (lf 14295670937)) (node (lf 12819325087) (lf 747687707492532236) (lf 12819325087) (lf 12819325087)) (lf 1827025) (lf 3211591)) (node (node (lf 17044242358287) (lf 1157502079175065608) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027399305) (lf 135250937036826) (lf 14027399305) (lf 14027399305)) (lf 1648386740367253550) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 8043492070646436053020) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 16375881754) (lf 131403384938639) (lf 131403384938639)) (lf 1089990970954113218) (lf 140204578791611)) (node (node (lf 25840603766799) (lf 8043744273325080887326) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 1157560357721391178) (lf 8120639543) (lf 8120639543)) (lf 9224371956933029675210) (lf 3227927)) (node (node (lf 47832447049751) (lf 9372062982216054931510) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564833) (lf 1126034056657453068) (lf 1564833) (lf 1564833)) (lf 1990891) (lf 3293523)) (node (node (lf 270365) (lf 1157555955245629448) (lf 270365) (lf 270365)) (node (lf 8634004080183119200394) (lf 108862657577002) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974385) (lf 1144046259834699888)))) (node (node (node (node (lf 155655) (lf 6420241635954756255760) (lf 155655) (lf 155655)) (node (lf 819750800968704134) (lf 134151224262668) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 61028197523471) (lf 1108000968060878930) (lf 61028197523471) (lf 61028197523471)) (lf 139104664330421)) (node (node (lf 7379454317793297612932) (lf 7527109337371195686940) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653521) (lf 137449960325153) (lf 11879653521) (lf 11879653521)) (lf 119311441748119) (lf 115457138711704186097745982)) (node (node (lf 7600842271574514024582) (lf 9372080991117006307372) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16845873339) (lf 639585916695986184) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3309863)) (node (node (lf 84628054252200188107210760) (lf 9372062992111659581512) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 696397) (lf 1108019658282156046) (lf 696397) (lf 696397)) (lf 136355549855912) (lf 3482023))) (node (node (node (lf 11074084997) (lf 9371783738148436525072) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 945844441963970574) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125265038) (lf 134153706717226) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775308983)) (node (node (lf 13624270987) (lf 9372062967922403770396) (lf 13624270987) (lf 13624270987)) (node (lf 1515701) (lf 1157562554328760358) (lf 1515701) (lf 1515701)) (lf 8120901717) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 9371864819434403758126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 1098969577670623240) (lf 12685058221) (lf 12685058221)) (lf 14967038111) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 8855419057754612645974) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466157489772093634) (lf 1098987170796453910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16980222125) (lf 3219847))) (node (node (node (lf 10134560903) (lf 8043492068447412797464) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 11007172634) (lf 11611185293) (lf 11611185293)) (node (lf 16174948553) (lf 1126035163148402806) (lf 16174948553) (lf 16174948553)) (lf 9445854497302812229816)) (node (node (lf 112709673787525) (lf 7896044219945569435678) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639127) (lf 1071965573770756166) (lf 12416639127) (lf 12416639127)) (lf 67626341195803) (lf 3211529)) (node (node (lf 116558702772356) (lf 9372062977818008420398) (lf 116558702772356) (lf 116558702772356)) (node (lf 17114325175) (lf 945846091097194508) (lf 17114325175) (lf 17114325175)) (lf 1810641) (lf 3342663)) (node (node (lf 34636696838159) (lf 88519813054472) (lf 34636696838159) (lf 34636696838159)) (node (lf 1486230763086635018) (lf 16374906906) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 132507192090831) (lf 878304192388087836))) (node (node (node (lf 79791760605864921497911300) (lf 9371657643955939688476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071953480082833550) (lf 137449758998554) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1531274456747122770) (lf 9372081034555501134010)) (node (node (lf 43433863667727) (lf 9371927861033094037534) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 141303620452434) (lf 8120639529) (lf 8120639529)) (lf 1126020867820241098) (lf 3424537)) (node (node (lf 84023517546408279781031942) (lf 9298077849736501100602) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548449) (lf 78068144357390) (lf 1548449) (lf 1548449)) (lf 1958119) (lf 3408225)) (node (node (lf 1319069) (lf 1157560353292206088) (lf 1319069) (lf 1319069)) (node (lf 5167996941) (lf 16375906346) (lf 5167996941) (lf 5167996941)) (lf 1974511) (lf 5829873768000938803216)))) (node (node (node (node (lf 1138821) (lf 6862972500923845558288) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 88520215707662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858267791) (lf 1126030759733182574) (lf 114912858267791) (lf 114912858267791)) (lf 1135041812513849524)) (node (node (lf 1006739467) (lf 9150422815860589019164) (lf 1006739467) (lf 1006739467)) (node (lf 16308953269) (lf 141298384584742) (lf 16308953269) (lf 16308953269)) (lf 135804116164807) (lf 9445881521099197104318)) (node (node (lf 44531361898509) (lf 9297978763947629002798) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094124077) (lf 747687707224096776) (lf 4094124077) (lf 4094124077)) (lf 16980353181) (lf 3457321)) (node (node (lf 14563877015) (lf 9371927886321861476428) (lf 14563877015) (lf 14563877015)) (node (lf 1459212463857270788) (lf 134150485131286) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 1958123) (lf 3228023))) (node (node (node (lf 1105927) (lf 7600977371862391160848) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 141303619895310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 135256305745962) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968363734)) (node (node (lf 24740957921293) (lf 7527046288075924013086) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443220149) (lf 141300800765994) (lf 16443220149) (lf 16443220149)) (lf 8120901657) (lf 3260675)) (node (node (lf 5570224147) (lf 9298086850338686091310) (lf 5570224147) (lf 5570224147)) (node (lf 4228341791) (lf 1126034056389017608) (lf 4228341791) (lf 4228341791)) (lf 778329) (lf 3506497)) (node (node (lf 10478164998020239958042) (lf 9372026973210245202010) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486466157489704943750) (lf 1126034057328541718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 138554170245292) (lf 3342715))) (node (node (node (lf 11208351879) (lf 9372026936926361485336) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 17247322138) (lf 25841409253391) (lf 25841409253391)) (lf 1522266157846528083) (lf 68727731871803)) (node (node (lf 112711552835717) (lf 9297996769550045495326) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577454263) (lf 1107994370789785670) (lf 16577454263) (lf 16577454263)) (lf 67626072629275) (lf 3244303)) (node (node (lf 1237015) (lf 9371909858729212428340) (lf 1237015) (lf 1237015)) (node (lf 516153) (lf 1125990076192342028) (lf 516153) (lf 516153)) (lf 2105561) (lf 3244363)) (node (node (lf 86441664369572614550765582) (lf 747686057956655112) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113813212455051) (lf 91270471303206) (lf 113813212455051) (lf 113813212455051)) (lf 131407411798191) (lf 927848736225869854))) (node (node (node (lf 92919001325703) (lf 7379472334386467536924) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719377) (lf 11007172650) (lf 3288719377) (lf 3288719377)) (lf 14832804051) (lf 1711438235534573660)) (node (node (lf 87420906365067) (lf 9371765736944066543656) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639129) (lf 1157560360137310318) (lf 12416639129) (lf 12416639129)) (lf 6241869853) (lf 3277083)) (node (node (lf 100615582834823) (lf 9371873833230728282170) (lf 100615582834823) (lf 100615582834823)) (node (lf 2105529) (lf 891802895702867982) (lf 2105529) (lf 2105529)) (lf 16577847527) (lf 3514795)) (node (node (lf 94569275629700) (lf 88520081489932) (lf 94569275629700) (lf 94569275629700)) (node (lf 114912724082829) (lf 945864784405479494) (lf 114912724082829) (lf 114912724082829)) (lf 16846332147) (lf 7600761199080276983824)))) (node (node (node (node (lf 1597579) (lf 7895990169053459496976) (lf 1597579) (lf 1597579)) (node (lf 1333096279248805896) (lf 747686058359308302) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 131405532717199) (lf 945847186716180518) (lf 131405532717199) (lf 131405532717199)) (lf 69827109511223)) (node (node (lf 1812062219) (lf 8043699236229295472668) (lf 1812062219) (lf 1812062219)) (node (lf 133053390700724) (lf 1157536166049300518) (lf 133053390700724) (lf 133053390700724)) (lf 135804116066455) (lf 1056893)) (node (node (lf 82209907429036952849072140) (lf 8855274920576303972398) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 945846090828759048) (lf 8389107765) (lf 8389107765)) (lf 6375989279) (lf 3244331)) (node (node (lf 50029859676187) (lf 9298140911126400680014) (lf 50029859676187) (lf 50029859676187)) (node (lf 1468220762757849094) (lf 909817294749253654) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16040943819) (lf 3342711))) (node (node (node (lf 4764803079) (lf 9372026932528314974224) (lf 4764803079) (lf 4764803079)) (node (lf 1342104577880973322) (lf 141297310711830) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5436416017) (lf 1108019662040252486) (lf 5436416017) (lf 5436416017)) (lf 9372063017957162926262)) (node (node (lf 81000833945388945089052676) (lf 7600842271570151194654) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416622757) (lf 16375881770) (lf 12416622757) (lf 12416622757)) (lf 14564384921) (lf 3326211)) (node (node (lf 12147990681) (lf 9371909855430677545006) (lf 12147990681) (lf 12147990681)) (node (lf 4228243487) (lf 1098960781845905420) (lf 4228243487) (lf 4228243487)) (lf 663585) (lf 3195205)) (node (node (lf 14832345229) (lf 9372081032898448162936) (lf 14832345229) (lf 14832345229)) (node (lf 14027399367) (lf 111061680865306) (lf 14027399367) (lf 14027399367)) (lf 69826572574767) (lf 3441021))) (node (node (node (lf 13356032135) (lf 6346391615862070296604) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 141300800765978) (lf 97318524477583) (lf 97318524477583)) (lf 120410953392339) (lf 1702429936633724986)) (node (node (lf 7527046280383705464964) (lf 8043699237328807100446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642742935) (lf 1071967772794011722) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066955) (lf 3457297)) (node (node (lf 47832447000599) (lf 9371846809433940754486) (lf 47832447000599) (lf 47832447000599)) (node (lf 96718788214909369626001440) (lf 1098989369148653580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9445732885817342951584) (lf 3391821)) (node (node (lf 999903581619609742) (lf 891801246032773128) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 120410416439435) (lf 1071947981786038310) (lf 120410416439435) (lf 120410416439435)) (lf 8855513644349823500462) (lf 981891933633462330))) (node (node (node (lf 110510650499205) (lf 7527055294175667142684) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288670225) (lf 111061681578058) (lf 3288670225) (lf 3288670225)) (lf 1098999269854716114) (lf 1711438235534327868)) (node (node (lf 96217938911371) (lf 9372080988917983051816) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622837) (lf 141303754948726) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 3473693)) (node (node (lf 118209782145159) (lf 9150566947541339553850) (lf 118209782145159) (lf 118209782145159)) (node (lf 9445588753034933305504) (lf 134151425605646) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16577781927) (lf 3260783)) (node (node (lf 1324087980348211239) (lf 88520081621004) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 990906280989769868) (lf 1126008769500627014) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577880275) (lf 6420178585559972954128))))) (node (node (node (node (node (lf 90117) (lf 7822131135164449013776) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 1157540562351046668) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 1126010968523882570) (lf 61028197556295) (lf 61028197556295)) (lf 139104933028053)) (node (node (lf 6198790635083801870468) (lf 9371729701549977747484) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702673) (lf 17248977060) (lf 11879702673) (lf 11879702673)) (lf 65426780905495) (lf 2089087)) (node (node (lf 7600842263877932630150) (lf 9298140892434703007788) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638576050203) (lf 630578717441228808) (lf 34638576050203) (lf 34638576050203)) (lf 16980353243) (lf 3211559)) (node (node (lf 963870386419851398) (lf 9371873840927309676616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 630857) (lf 1098987170259582990) (lf 630857) (lf 630857)) (lf 16174882985) (lf 3408241))) (node (node (node (lf 106501) (lf 7896044212248988041232) (lf 106501) (lf 106501)) (node (lf 101716168335497) (lf 1157533965415399438) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 1099009162103078950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672243)) (node (node (lf 5033517067) (lf 9298140883638609985564) (lf 5033517067) (lf 5033517067)) (node (lf 169328817668149) (lf 1107976778603741222) (lf 169328817668149) (lf 169328817668149)) (lf 9076798002144061472918) (lf 2105593)) (node (node (lf 114908697043081) (lf 9371846805035894243374) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107373) (lf 747672307753074696) (lf 12685107373) (lf 12685107373)) (lf 14967070879) (lf 3457325)) (node (node (lf 50031738740763) (lf 9372081009808703979598) (lf 50031738740763) (lf 50031738740763)) (node (lf 127008023109831) (lf 1125990076863430678) (lf 127008023109831) (lf 127008023109831)) (lf 16980517069) (lf 3506553))) (node (node (node (lf 4764917767) (lf 8043483061248158040088) (lf 4764917767) (lf 4764917767)) (node (lf 11879686309) (lf 134151224344598) (lf 11879686309) (lf 11879686309)) (node (lf 14027448465) (lf 1126034060818202698) (lf 14027448465) (lf 14027448465)) (lf 1693423836756377656)) (node (node (lf 112710479093899) (lf 6862999530218191224862) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 909835987185123398) (lf 65424767508503) (lf 65424767508503)) (lf 1794139) (lf 3514795)) (node (node (lf 14295670941) (lf 9150666020136072118318) (lf 14295670941) (lf 14295670941)) (node (lf 17114325179) (lf 90169349062668) (lf 17114325179) (lf 17114325179)) (lf 2105567) (lf 3227975)) (node (node (lf 34636696870935) (lf 725157614459142152) (lf 34636696870935) (lf 34636696870935)) (node (lf 972891882211819656) (lf 137449960325146) (lf 972891882211819656) (lf 972891882211819656)) (lf 1648379043718479918) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 8855148809891132719132) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458745999) (lf 17248976922) (lf 131404458745999) (lf 131404458745999)) (lf 1744981) (lf 140204578660539)) (node (node (lf 43432789811215) (lf 8855419026968287068190) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 1157562556744679498) (lf 3825639449) (lf 3825639449)) (lf 999920078253867210) (lf 3277079)) (node (node (lf 47832446984199) (lf 9372080996614564446262) (lf 47832446984199) (lf 47832446984199)) (node (lf 2105535) (lf 738672811790483470) (lf 2105535) (lf 2105535)) (lf 1925315) (lf 3342675)) (node (node (lf 270361) (lf 134151224229896) (lf 270361) (lf 270361)) (node (lf 8634058123378647646346) (lf 111061680865322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1657395039200723024) (lf 1144050657881211000)))) (node (node (node (node (lf 155659) (lf 7379472327789397770256) (lf 155659) (lf 155659)) (node (lf 1035927981531660455) (lf 141303619878924) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912858300615) (lf 1126015366570393682) (lf 114912858300615) (lf 114912858300615)) (lf 1135043461982863572)) (node (node (lf 7379454317793767399558) (lf 7896044218846057807900) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686377) (lf 137449960644730) (lf 16174686377) (lf 16174686377)) (lf 135804250415255) (lf 140204578889967)) (node (node (lf 1187857) (lf 9371756733043346669614) (lf 1187857) (lf 1187857)) (node (lf 16845889723) (lf 1098956383530893320) (lf 16845889723) (lf 16845889723)) (lf 14832803997) (lf 3326247)) (node (node (lf 10330573028833030774792) (lf 9372081006510169096264) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5704884229) (lf 1126034056791670798) (lf 5704884229) (lf 5704884229)) (lf 131956832010408) (lf 3506545))) (node (node (node (lf 1155205) (lf 7527172381168909221904) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 1071945231530573838) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 134153975185450) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204310421719)) (node (node (lf 111060205011083) (lf 9372080982320913285148) (lf 111060205011083) (lf 111060205011083)) (node (lf 16443187381) (lf 108862456250410) (lf 16443187381) (lf 16443187381)) (lf 5973385241) (lf 3219847)) (node (node (lf 7674638256168252850312) (lf 7896134300734210031662) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 134149545738248) (lf 16980091061) (lf 16980091061)) (lf 17114587343) (lf 3408193)) (node (node (lf 1286173) (lf 9372026971011221946454) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 1098989369819742230) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 138554573144268) (lf 3244411))) (node (node (node (lf 11208302727) (lf 7895981166252251250712) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 91270269943834) (lf 12684992653) (lf 12684992653)) (lf 14027399313) (lf 2056315)) (node (node (lf 95118293082253) (lf 8043618172535514284062) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 1157555959406379078) (lf 16577405111) (lf 16577405111)) (lf 67626072694859) (lf 3326217)) (node (node (lf 116560313417880) (lf 9372080992216517935150) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819226783) (lf 1071946880663797772) (lf 12819226783) (lf 12819226783)) (lf 2105565) (lf 3490121)) (node (node (lf 52231030431759) (lf 141296371187720) (lf 52231030431759) (lf 52231030431759)) (node (lf 1486237360156401674) (lf 134153975185434) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 132507192090799) (lf 927848736091652124))) (node (node (node (lf 79791760605869319544422404) (lf 6862945485923151052828) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176731410574) (lf 141304022384666) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 134704738771155) (lf 9298289549712696230074)) (node (node (lf 81604190059559036492267526) (lf 9372026940224896368670) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8120639513) (lf 1108000967859552338) (lf 8120639513) (lf 8120639513)) (lf 1126021967331868874) (lf 3473689)) (node (node (lf 87421443301511) (lf 9371864826031473524794) (lf 87421443301511) (lf 87421443301511)) (node (lf 2105533) (lf 134149948260366) (lf 2105533) (lf 2105533)) (lf 2023655) (lf 3440993)) (node (node (lf 1319065) (lf 1125988426656464904) (lf 1319065) (lf 1319065)) (node (lf 5436448781) (lf 135250937036842) (lf 5436448781) (lf 5436448781)) (lf 16175194289) (lf 6420169578360718196752)))) (node (node (node (node (lf 1597573) (lf 7379481334988652527632) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 141296773840910) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 135256306122870) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982617780)) (node (node (lf 1812045835) (lf 9297996768450533867548) (lf 1812045835) (lf 1812045835)) (node (lf 16308986037) (lf 891803996489564198) (lf 16308986037) (lf 16308986037)) (lf 118211661586583) (lf 9445881518900173848766)) (node (node (lf 26939175854089) (lf 7600896323561772761134) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124061) (lf 90169080627208) (lf 4094124061) (lf 4094124061)) (lf 8523604059) (lf 3506473)) (node (node (lf 7969822190145161576584) (lf 9372026965513663807564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630279) (lf 747687708163620886) (lf 1630279) (lf 1630279)) (lf 2056427) (lf 3252619))) (node (node (node (lf 1006706695) (lf 7896125277042280857616) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 1107974028549603342) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965261) (lf 137455329034282) (lf 7583965261) (lf 7583965261)) (lf 9372063017957968363702)) (node (node (lf 42333143965709) (lf 8043555122140730982430) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482917) (lf 115459526115370) (lf 1482917) (lf 1482917)) (lf 14564384981) (lf 3285391)) (node (node (lf 5570256915) (lf 9371873826633658515502) (lf 5570256915) (lf 5570256915)) (node (lf 8523341883) (lf 738668413609689100) (lf 8523341883) (lf 8523341883)) (lf 761945) (lf 3522881)) (node (node (lf 85837127663781805736280076) (lf 9372063002007264231514) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 91270471270426) (lf 1646665) (lf 1646665)) (lf 138554572898476) (lf 3375485))) (node (node (node (lf 13355835527) (lf 9372062965723380514840) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 108862456250394) (lf 61026049810471) (lf 61026049810471)) (lf 1522263958689046546) (lf 69827243499579)) (node (node (lf 112711552966797) (lf 9371783745845017919518) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282290327) (lf 1157560357452955718) (lf 12282290327) (lf 12282290327)) (lf 121510733439179) (lf 3293455)) (node (node (lf 30238650343447) (lf 9372026952319524274228) (lf 30238650343447) (lf 30238650343447)) (node (lf 516145) (lf 1098969577939058700) (lf 516145) (lf 516145)) (lf 1777825) (lf 3260747)) (node (node (lf 855771900802154638) (lf 1157516372826439688) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 129207314784459) (lf 891803996690890790) (lf 129207314784459) (lf 129207314784459)) (lf 131407143362735) (lf 963877533244899358))) (node (node (node (lf 110511187370119) (lf 8043555121041219354652) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 17248321578) (lf 3288703017) (lf 3288703017)) (lf 16443416787) (lf 1711438235534573628)) (node (node (lf 113809185431691) (lf 8043618178033072422952) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622839) (lf 1126030759531855982) (lf 16711622839) (lf 16711622839)) (lf 6241820749) (lf 3293467)) (node (node (lf 118207768879239) (lf 8043735281518988918842) (lf 118207768879239) (lf 118207768879239)) (node (lf 1450145) (lf 909817294212382734) (lf 1450145) (lf 1450145)) (lf 16040911047) (lf 3539297)) (node (node (lf 98967322140804) (lf 90170759151628) (lf 98967322140804) (lf 98967322140804)) (node (lf 14832738507) (lf 1071965573972082758) (lf 14832738507) (lf 14832738507)) (lf 16443662547) (lf 7895909104260166680592)))) (node (node (node (node (lf 106661890015364) (lf 9150368766067990708240) (lf 106661890015364) (lf 106661890015364)) (node (lf 92919941079177) (lf 1157516373229092878) (lf 92919941079177) (lf 92919941079177)) (node (lf 131406606491847) (lf 134151559004198) (lf 131406606491847) (lf 131406606491847)) (lf 66528440148023)) (node (node (lf 2885804043) (lf 9371864809538799108124) (lf 2885804043) (lf 2885804043)) (node (lf 16241836212) (lf 945847192018108454) (lf 16241836212) (lf 16241836212)) (lf 9076798002144061571270) (lf 1056889)) (node (node (lf 82209907429036952849072136) (lf 9297996778346138517550) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 1071946880395362312) (lf 4094009373) (lf 4094009373)) (lf 8523603999) (lf 3260715)) (node (node (lf 32437539397651) (lf 9371927887421373104206) (lf 32437539397651) (lf 32437539397651)) (node (lf 118211393167559) (lf 945846091768283158) (lf 118211393167559) (lf 118211393167559)) (lf 16846250187) (lf 3408249))) (node (node (node (lf 1543626759) (lf 9372062961325334003728) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 90170759233558) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1126034060549767238) (lf 7583965201) (lf 7583965201)) (lf 9372058511608756486326)) (node (node (lf 81000834017446539126980612) (lf 7822203200455068467230) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058213) (lf 17248976938) (lf 12685058213) (lf 12685058213)) (lf 14564368585) (lf 3350935)) (node (node (lf 14295474329) (lf 8855419035764380090414) (lf 14295474329) (lf 14295474329)) (node (lf 8523341855) (lf 90169348931596) (lf 8523341855) (lf 8523341855)) (lf 106390194915959185433296928) (lf 3293509)) (node (node (lf 14832607389) (lf 17248976929) (lf 14832607389) (lf 14832607389)) (node (lf 114912455614601) (lf 115459727441946) (lf 114912455614601) (lf 114912455614601)) (lf 62129856700463) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 6862900449926877265948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 115459526115354) (lf 131403519221927) (lf 131403519221927)) (lf 133605092925651) (lf 140204713140467)) (node (node (lf 7527046286980976582794) (lf 8855364983772758523934) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135801968320663) (lf 1157555959674814538) (lf 135801968320663) (lf 135801968320663)) (lf 138003676356819) (lf 3490065)) (node (node (lf 47830836371475) (lf 9371900852629469298742) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 1098993767195230220) (lf 1564861) (lf 1564861)) (lf 1925351) (lf 3195219)) (node (node (lf 8191210140627843072142) (lf 909815644542287880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 129207314768011) (lf 134151560003622) (lf 129207314768011) (lf 129207314768011)) (lf 9372026984762365821102) (lf 981897981551394894))) (node (node (node (lf 92919001391241) (lf 7600842270470639566876) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 141300801503306) (lf 7583703081) (lf 7583703081)) (lf 1761367) (lf 16980599029)) (node (node (lf 113810124955787) (lf 7527055302971760164908) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416524441) (lf 137455329353850) (lf 12416524441) (lf 12416524441)) (lf 6241755165) (lf 3490077)) (node (node (lf 819742003801809030) (lf 9298140900131284402234) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1630403) (lf 1107975677817045006) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 3285391)) (node (node (lf 1324083581899038726) (lf 141296639754252) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1695823) (lf 945866983428735050) (lf 1695823) (lf 1695823)) (lf 2023667) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 155653) (lf 7895918111459421437968) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 1071945231396356108) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1071972171041849426) (lf 43435743043599) (lf 43435743043599)) (lf 139104933028021)) (node (node (lf 7379382255801213173892) (lf 8043591149838238384156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174686383) (lf 135250937389174) (lf 16174686383) (lf 16174686383)) (lf 119311441748167) (lf 69827243729007)) (node (node (lf 7600842271574581174410) (lf 9372026947921477763116) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 67624193450027) (lf 1098955284019249160) (lf 67624193450027) (lf 67624193450027)) (lf 14832853149) (lf 3227943)) (node (node (lf 1253401) (lf 9371927884122838220872) (lf 1253401) (lf 1253401)) (node (lf 696393) (lf 1098993767329447950) (lf 696393) (lf 696393)) (lf 16711753897) (lf 3441009))) (node (node (node (lf 9463472261) (lf 8043618164838932889616) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 909815644944941070) (lf 11342766217) (lf 11342766217)) (node (lf 8781587041621250719886) (lf 1108019659892768806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204444672231)) (node (node (lf 9597722763) (lf 9371927859933582409756) (lf 9597722763) (lf 9597722763)) (node (lf 169328817668149) (lf 1157560355305472038) (lf 169328817668149) (lf 169328817668149)) (lf 9076798001593970114710) (lf 2105585)) (node (node (lf 114910844559497) (lf 7600977388355065577518) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107357) (lf 7305658325498614562824) (lf 12685107357) (lf 12685107357)) (lf 14967038159) (lf 3391797)) (node (node (lf 85232590831888008332066826) (lf 9372026969911710318676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 118211393151111) (lf 1098969578610147350) (lf 118211393151111) (lf 118211393151111)) (lf 16980517037) (lf 3187075))) (node (node (node (lf 4765048839) (lf 6715326495137909162008) (lf 4765048839) (lf 4765048839)) (node (lf 11879686285) (lf 141303619960854) (lf 11879686285) (lf 11879686285)) (node (lf 14027432137) (lf 1108019662845558866) (lf 14027432137) (lf 14027432137)) (lf 16712130805)) (node (node (lf 112711552835723) (lf 8043591150937750011934) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633159703) (lf 1157536168196784198) (lf 65424633159703) (lf 65424633159703)) (lf 67626206978075) (lf 3547567)) (node (node (lf 14295670917) (lf 9372026949020989390894) (lf 14295670917) (lf 14295670917)) (node (lf 12819292335) (lf 891802895568650252) (lf 12819292335) (lf 12819292335)) (lf 1826977) (lf 3260743)) (node (node (lf 52228882915351) (lf 1157503178686709768) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663051) (lf 91262283989018) (lf 1663051) (lf 1663051)) (lf 1648386740299874350) (lf 981891930814890000))) (node (node (node (lf 40134926082057) (lf 9150296715071022415900) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 135250735710234) (lf 855780697969049742) (lf 855780697969049742)) (lf 5973385299) (lf 138005018534075)) (node (node (lf 43433863553039) (lf 9150566932148176764958) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 1157555960211685458) (lf 8120639541) (lf 8120639541)) (lf 1126021967399051474) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 8043681238323460374586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548473) (lf 1098960781980123150) (lf 1548473) (lf 1548473)) (lf 1990851) (lf 3391829)) (node (node (lf 270353) (lf 141303619846152) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 115459727441962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13577380161132323012656) (lf 1144052856904466556)))) (node (node (node (node (lf 1161938600137375748) (lf 7600833256674315042832) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035923583082487942) (lf 1107974028415385612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 134156391841902) (lf 114912858300559) (lf 114912858300559)) (lf 1135043461982863540)) (node (node (lf 7379454317793767399556) (lf 8043618171436002656284) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686353) (lf 141304022728826) (lf 16174686353) (lf 16174686353)) (lf 122609976631495) (lf 9445881521099734106334)) (node (node (lf 9346855575561) (lf 7896026214343152943150) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 738672811387830280) (lf 137451705696443) (lf 137451705696443)) (lf 16980353229) (lf 3408169)) (node (node (lf 10268893321) (lf 8855365009061525962828) (lf 10268893321) (lf 10268893321)) (node (lf 630789) (lf 90170020020246) (lf 630789) (lf 630789)) (lf 136354878521512) (lf 3539313))) (node (node (node (lf 11074117765) (lf 7600959357463881646096) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 1157555955648282638) (lf 11342749833) (lf 11342749833)) (node (lf 5436465225) (lf 134154512121898) (lf 5436465225) (lf 5436465225)) (lf 135805995245751)) (node (node (lf 1155085) (lf 8043537107742221467678) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 141300532297770) (lf 12685058213) (lf 12685058213)) (lf 8120901705) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 8043708253324154880046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 1098989368880218120) (lf 12684992669) (lf 12684992669)) (lf 14966972575) (lf 3440961)) (node (node (lf 33537051025421) (lf 9372081014206750490710) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 1098993767866318870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 138554573144236) (lf 3277179))) (node (node (node (lf 13355786375) (lf 9371765728147973521432) (lf 13355786375) (lf 13355786375)) (node (lf 846773498580074636) (lf 141298384551962) (lf 846773498580074636) (lf 846773498580074636)) (lf 16174948497) (lf 69827377979483)) (node (node (lf 112710479126669) (lf 8855274911780210950174) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292327) (lf 134153707462726) (lf 12819292327) (lf 12819292327)) (lf 50033349713947) (lf 3178765)) (node (node (lf 116560313385092) (lf 9371765743541136310324) (lf 116560313385092) (lf 116560313385092)) (node (lf 17114325167) (lf 134151425589260) (lf 17114325167) (lf 17114325167)) (lf 1810593) (lf 3162443)) (node (node (lf 86441664369572614550798358) (lf 90170759118856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1486237360290619402) (lf 134154512121882) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 132507191861423) (lf 981891931620196380))) (node (node (node (lf 92918464454791) (lf 8043537106642709839900) (lf 92918464454791) (lf 92918464454791)) (node (lf 8781505959783715618958) (lf 91270472278054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14564368595) (lf 9372076526007534436538)) (node (node (lf 81605370723237347941498886) (lf 9372062969021915398174) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639157) (lf 134156391817326) (lf 12416639157) (lf 12416639157)) (lf 6241869901) (lf 3490073)) (node (node (lf 100615985504407) (lf 8043708259921224646714) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515697) (lf 747687707626749966) (lf 1515697) (lf 1515697)) (lf 1892551) (lf 3473761)) (node (node (lf 1319057) (lf 725157614727577612) (lf 1319057) (lf 1319057)) (node (lf 12249052440094493458444) (lf 137449960325162) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1974449) (lf 6862891436130552741904)))) (node (node (node (node (lf 1138823) (lf 7527055287578597376016) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218145800) (lf 90170759168014) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813078204559) (lf 137455329378426) (lf 113813078204559) (lf 113813078204559)) (lf 2023543)) (node (node (lf 2885787659) (lf 9371783744745506291740) (lf 2885787659) (lf 2885787659)) (node (lf 16308986039) (lf 1157533967026012198) (lf 16308986039) (lf 16308986039)) (lf 135804116164759) (lf 2105473)) (node (node (lf 44531361898505) (lf 7896044228741662457902) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107771) (lf 891802895300214792) (lf 8389107771) (lf 8389107771)) (lf 6376087583) (lf 3522857)) (node (node (lf 17044376608787) (lf 9372081008709192351820) (lf 17044376608787) (lf 17044376608787)) (node (lf 1468216364308684806) (lf 90170020151318) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 1925323) (lf 3277175))) (node (node (node (lf 1543577607) (lf 9371864802941729341456) (lf 1543577607) (lf 1543577607)) (node (lf 1342097980676988938) (lf 1157560353694859278) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 5436448785) (lf 1098993771087544390) (lf 5436448785) (lf 5436448785)) (lf 9372063017957968232630)) (node (node (lf 42334217707533) (lf 6862972508620426952734) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154597) (lf 141301337702442) (lf 16443154597) (lf 16443154597)) (lf 14564384969) (lf 3293443)) (node (node (lf 1234031379621265427) (lf 8855401021365870575662) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 4228309039) (lf 639588115719241740) (lf 4228309039) (lf 4228309039)) (lf 761937) (lf 3547567)) (node (node (lf 10478164998020239958028) (lf 9372063014101892137072) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4899528713) (lf 11006197786) (lf 4899528713) (lf 4899528713)) (lf 1957999) (lf 3391869))) (node (node (node (lf 11208417415) (lf 9372080980121890029592) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810447) (lf 141300532297754) (lf 61026049810447) (lf 61026049810447)) (lf 1522266157712302098) (lf 1702429936701104218)) (node (node (lf 6346382602072256233604) (lf 7600959365160463040542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577388711) (lf 1126008769299300422) (lf 16577388711) (lf 16577388711)) (lf 138003542139091) (lf 3408145)) (node (node (lf 47830836387863) (lf 9372062981116543303732) (lf 47830836387863) (lf 47830836387863)) (node (lf 499761) (lf 909804095509184524) (lf 499761) (lf 499761)) (lf 2105553) (lf 3293515)) (node (node (lf 999887088878010510) (lf 88519813185544) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 120410282221707) (lf 909818395200405542) (lf 120410282221707) (lf 120410282221707)) (lf 9372026984762366017742) (lf 981891931754414110))) (node (node (node (lf 110512261111943) (lf 9297933718055750565916) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288702993) (lf 108862658322502) (lf 3288702993) (lf 3288702993)) (lf 16443449557) (lf 14020102025499227422780)) (node (node (lf 113809185431687) (lf 9371846801737359360040) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 1157562559160598638) (lf 12416622761) (lf 12416622761)) (lf 8389369941) (lf 3326235)) (node (node (lf 118209782161559) (lf 8043744288718243676218) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105521) (lf 945846091231412238) (lf 2105521) (lf 2105521)) (lf 16040911015) (lf 3211631)) (node (node (lf 98967590576260) (lf 141298251169804) (lf 98967590576260) (lf 98967590576260)) (node (lf 121509793849485) (lf 134153707487302) (lf 121509793849485) (lf 121509793849485)) (lf 2007283) (lf 8043483056850111528976)))) (node (node (node (node (lf 1089541) (lf 9297942718657935556624) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 88520215838734) (lf 11342766245) (lf 11342766245)) (node (lf 122609439662223) (lf 1098987171870195750) (lf 122609439662223) (lf 122609439662223)) (lf 69826975031351)) (node (node (lf 5033287691) (lf 8043735265026314502172) (lf 5033287691) (lf 5033287691)) (node (lf 16241868980) (lf 1157540564095877158) (lf 16241868980) (lf 16241868980)) (lf 8191327264458147414166) (lf 1056881)) (node (node (lf 82209907429036952849055752) (lf 9371783754641110941742) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 134151425556488) (lf 8389107757) (lf 8389107757)) (lf 14967070935) (lf 3309867)) (node (node (lf 50031738724379) (lf 9298239990318203011150) (lf 50031738724379) (lf 50031738724379)) (node (lf 113812943986823) (lf 1071946881334886422) (lf 113812943986823) (lf 113812943986823)) (lf 16175161549) (lf 3424633))) (node (node (node (lf 2617368583) (lf 9372080975723843518480) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 1157516373765963798) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448525) (lf 1098993771355979850) (lf 14027448525) (lf 14027448525)) (lf 2039929)) (node (node (lf 95117487743115) (lf 7895990176750040891422) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220149) (lf 135250735710250) (lf 16443220149) (lf 16443220149)) (lf 14564368537) (lf 3416479)) (node (node (lf 12147957893) (lf 9150566940944269787182) (lf 12147957893) (lf 12147957893)) (node (lf 12819325111) (lf 76968632729612) (lf 12819325111) (lf 12819325111)) (lf 1827037) (lf 3342661)) (node (node (lf 990895282853224588) (lf 16375881857) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14564270279) (lf 130852890460186) (lf 14564270279) (lf 14564270279)) (lf 69826438094895) (lf 3506557))) (node (node (node (lf 1122313) (lf 7526983236581629083676) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 141301337702426) (lf 131403519221903) (lf 131403519221903)) (lf 1089988771796639938) (lf 140204578857179)) (node (node (lf 7527046286980976582788) (lf 9371873817837565493278) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9076653869361651826838) (lf 134153975898186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 138003676356811) (lf 3391763)) (node (node (lf 47832446984211) (lf 9371909859828724056118) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564857) (lf 1099009160358248460) (lf 1564857) (lf 1564857)) (lf 1990887) (lf 3227987)) (node (node (lf 1318945) (lf 945844441561317384) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 1107976778805067814) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 9372026984762097385646) (lf 981902379597906006))) (node (node (node (lf 110511187435657) (lf 7895990175650529263644) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 130852890878062) (lf 7583703057) (lf 7583703057)) (lf 65426781003847) (lf 16980598973)) (node (node (lf 113811198697611) (lf 7895990184446622285868) (lf 113811198697611) (lf 113811198697611)) (node (lf 16711622825) (lf 141304023384186) (lf 16711622825) (lf 16711622825)) (lf 8389369885) (lf 3359007)) (node (node (lf 963857191877664902) (lf 9371927876426256826426) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1663171) (lf 1125990076326559758) (lf 1663171) (lf 1663171)) (lf 15503794345) (lf 3309935)) (node (node (lf 1324087979945549830) (lf 891801246301208588) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 44535523139655) (lf 1071967772995338314) (lf 44535523139655) (lf 44535523139655)) (lf 16846315731) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 90119) (lf 8043492064049366286352) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 1157555955514064908) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 134154512793682) (lf 61028197556239) (lf 61028197556239)) (lf 136905641074869)) (node (node (lf 7379454313395251101828) (lf 9371765730346996776988) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686313) (lf 141303754293366) (lf 11879686313) (lf 11879686313)) (lf 135804250415315) (lf 115457138711704186634616894)) (node (node (lf 7600842271574581174406) (lf 9372062976718496792620) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67623924883483) (lf 738668413341253640) (lf 67623924883483) (lf 67623924883483)) (lf 14832804045) (lf 3260711)) (node (node (lf 10330573028833030774806) (lf 9372026963314640552008) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 598021) (lf 1099009160492466190) (lf 598021) (lf 598021)) (lf 136355549855944) (lf 3457393))) (node (node (node (lf 1122437) (lf 9150422809263519252496) (lf 1122437) (lf 1122437)) (node (lf 97318121808009) (lf 1157536164438687758) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297806) (lf 1126034058402283558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204444672183)) (node (node (lf 13624254603) (lf 9372026939125384740892) (lf 13624254603) (lf 13624254603)) (node (lf 12416622757) (lf 1125991177113255974) (lf 12416622757) (lf 12416622757)) (lf 8120901719) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 9150503890549486485550) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091067) (lf 7748380183268449107976) (lf 16980091067) (lf 16980091067)) (lf 17114587351) (lf 3424565)) (node (node (lf 85232590957988797898440714) (lf 9372062998708729348180) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127007486173319) (lf 134150485262358) (lf 127007486173319) (lf 127007486173319)) (lf 16174915757) (lf 3195259))) (node (node (node (lf 9597689991) (lf 6862900447727854010392) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 1157560354231730198) (lf 12684992677) (lf 12684992677)) (node (lf 14027432081) (lf 1126034061355073618) (lf 14027432081) (lf 14027432081)) (lf 16712114393)) (node (node (lf 95117487743109) (lf 7527109338470707314718) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639143) (lf 945864784204152902) (lf 12416639143) (lf 12416639143)) (lf 52232909905947) (lf 3178761)) (node (node (lf 98966516727940) (lf 9298276001523035996206) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819292319) (lf 909817294078165004) (lf 12819292319) (lf 12819292319)) (lf 1810649) (lf 3293511)) (node (node (lf 52231030431771) (lf 1157507576733286408) (lf 52231030431771) (lf 52231030431771)) (node (lf 12175256455500821782538) (lf 134151558971418) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 140203907735787) (lf 878288799225069596))) (node (node (node (lf 79791760533807327459983364) (lf 9297870667660967264284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071961176731410598) (lf 141303753916442) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6241820755) (lf 9372081034555501134042)) (node (node (lf 43432789794827) (lf 9298140884738121613342) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825541145) (lf 134154512769106) (lf 3825541145) (lf 3825541145)) (lf 1126021967399051466) (lf 3408153)) (node (node (lf 84023517546404981246148614) (lf 8043699252721969889338) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548465) (lf 90169483149326) (lf 1548465) (lf 1548465)) (lf 133056612319426) (lf 3318163)) (node (node (lf 1319071) (lf 1107974028146950152) (lf 1319071) (lf 1319071)) (node (lf 1679437) (lf 130852890460202) (lf 1679437) (lf 1679437)) (lf 1657395039200477232) (lf 7600743184681767469072)))) (node (node (node (node (lf 1106053) (lf 7895981161854204739600) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999046) (lf 1125988426924900364) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405666967751) (lf 1108016361223667822) (lf 131405666967751) (lf 131405666967751)) (lf 1117027414004367540)) (node (node (lf 1138699) (lf 8855274910680699322396) (lf 1138699) (lf 1138699)) (node (lf 12550856885) (lf 91270269976614) (lf 12550856885) (lf 12550856885)) (lf 122609976631447) (lf 9445881521099733975230)) (node (node (lf 26939175854093) (lf 9150404811357684154414) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124085) (lf 90169080496136) (lf 4094124085) (lf 4094124085)) (lf 14832738461) (lf 3424553)) (node (node (lf 12416393367) (lf 9371873843126332932172) (lf 12416393367) (lf 12416393367)) (node (lf 696325) (lf 891795194289274902) (lf 696325) (lf 696325)) (lf 136355549610152) (lf 3211639))) (node (node (node (lf 1351813) (lf 8043681215233716191248) (lf 1351813) (lf 1351813)) (node (lf 11879653513) (lf 134151224279054) (lf 11879653513) (lf 11879653513)) (node (lf 7583965263) (lf 134156391399466) (lf 7583965263) (lf 7583965263)) (lf 140204310192311)) (node (node (lf 15944059559941) (lf 6862963501421172195358) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548469) (lf 111061479538730) (lf 1548469) (lf 1548469)) (lf 5973286937) (lf 3252619)) (node (node (lf 1812127763) (lf 9150512897748741242926) (lf 1812127763) (lf 1812127763)) (node (lf 16980091037) (lf 1098993766926794760) (lf 16980091037) (lf 16980091037)) (lf 17114587295) (lf 3473729)) (node (node (lf 51129237069837) (lf 9298239996915272777818) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466154191170060422) (lf 1099009161029337110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131957100478636) (lf 3309947))) (node (node (node (lf 10134610055) (lf 8043618169236979400728) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 10804871194) (lf 1433647) (lf 1433647)) (lf 1728595) (lf 69827377979451)) (node (node (lf 112711552868493) (lf 9150422816960100646942) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292311) (lf 141303620354118) (lf 12819292311) (lf 12819292311)) (lf 67626072694811) (lf 3211535)) (node (node (lf 116560313417860) (lf 8043618184630142189620) (lf 116560313417860) (lf 116560313417860)) (node (lf 17114325151) (lf 1107975677682827276) (lf 17114325151) (lf 17114325151)) (lf 1777873) (lf 3195211)) (node (node (lf 86441664369572614550798350) (lf 141298251137032) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410416455883) (lf 137455329034266) (lf 120410416455883) (lf 120410416455883)) (lf 140203773485263) (lf 878304192522305566))) (node (node (node (lf 110510650499207) (lf 6862963500321660567580) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 141298385584166) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 134705007206611) (lf 2072701)) (node (node (lf 81605370723245044522893318) (lf 9372080983420424912926) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416639145) (lf 141303620681838) (lf 12416639145) (lf 12416639145)) (lf 8389369947) (lf 3244315)) (node (node (lf 118208171548823) (lf 9298086856935755857978) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515681) (lf 90169483280398) (lf 1515681) (lf 1515681)) (lf 1892519) (lf 3490145)) (node (node (lf 99517413531813) (lf 1157507577001721868) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432139) (lf 909835987386449990) (lf 14027432139) (lf 14027432139)) (lf 16577896691) (lf 7379400270195359711248)))) (node (node (node (node (lf 1597575) (lf 7600842263873569800208) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 141298251186190) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 122609439694991) (lf 1126035157779693686) (lf 122609439694991) (lf 122609439694991)) (lf 69827109511255)) (node (node (lf 5033271307) (lf 7527172387765978988572) (lf 5033271307) (lf 5033271307)) (node (lf 12483739828) (lf 909818394999078950) (lf 12483739828) (lf 12483739828)) (lf 135804653068487) (lf 1056895)) (node (node (lf 44533509398537) (lf 8043618181331607306286) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094074909) (lf 909817293809729544) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 3195179)) (node (node (lf 32437673631771) (lf 9371909873022863589454) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762355195910) (lf 891802896239738902) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846282987) (lf 3309943))) (node (node (node (lf 2617319431) (lf 7896134284241535614992) (lf 2617319431) (lf 2617319431)) (node (lf 1342104577746755594) (lf 1157562552718147598) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7583965257) (lf 1099009164250562630) (lf 7583965257) (lf 7583965257)) (lf 9150697582724241866934)) (node (node (lf 42334217805837) (lf 7379481342685233922078) (lf 42334217805837) (lf 42334217805837)) (node (lf 2007221) (lf 141303216980010) (lf 2007221) (lf 2007221)) (lf 16711885015) (lf 3318163)) (node (node (lf 10537345157) (lf 9150548926545760272430) (lf 10537345157) (lf 10537345157)) (node (lf 4228309023) (lf 738672811656265740) (lf 4228309023) (lf 4228309023)) (lf 729169) (lf 3178821)) (node (node (lf 12684861581) (lf 9372081028500401651824) (lf 12684861581) (lf 12684861581)) (node (lf 12101460473106039095304) (lf 108862657576986) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69826572574799) (lf 3416479))) (node (node (node (lf 13355901063) (lf 6198817663272125448220) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 111061479538714) (lf 61026049777679) (lf 61026049777679)) (lf 1522266157846519826) (lf 1702428837122097210)) (node (node (lf 7526974222789667537028) (lf 7600977379558972555294) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577388695) (lf 1157562556476244038) (lf 16577388695) (lf 16577388695)) (lf 138003542139083) (lf 3440913)) (node (node (lf 47830433718279) (lf 8043618185729653817398) (lf 47830433718279) (lf 47830433718279)) (node (lf 466993) (lf 134149814173708) (lf 466993) (lf 466993)) (lf 1712289) (lf 3342667)) (node (node (lf 999903581619609750) (lf 141296371318792) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 129207314800843) (lf 945847192219435046) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017710) (lf 1144021519950659638))) (node (node (node (lf 92918464454789) (lf 6862972507520915324956) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703085) (lf 141300533067846) (lf 7583703085) (lf 7583703085)) (lf 16443482325) (lf 14020102025499227422780)) (node (node (lf 113811198713999) (lf 9372026945722454507560) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 135256306098294) (lf 12416622745) (lf 12416622745)) (lf 6241820701) (lf 3391773)) (node (node (lf 118209782210711) (lf 8855419042361449857082) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105505) (lf 1071946880798015502) (lf 2105505) (lf 2105505)) (lf 16577781959) (lf 3244399)) (node (node (lf 1368103) (lf 747686058225090572) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 1107994370991112262) (lf 13758980237) (lf 13758980237)) (lf 16846348531) (lf 6346391609265000529936)))) (node (node (node (node (lf 872488965) (lf 9371729694952907980816) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 141296773971982) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532684431) (lf 1098989370893484070) (lf 131405532684431) (lf 131405532684431)) (lf 1684415537923154006)) (node (node (lf 2885902347) (lf 8855419025868775440412) (lf 2885902347) (lf 2885902347)) (node (lf 16241868982) (lf 1157555957258895398) (lf 16241868982) (lf 16241868982)) (lf 9076798002144061571222) (lf 2105599)) (node (node (lf 79724190736521) (lf 7600959373956556062766) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107741) (lf 1107975677414391816) (lf 8389107741) (lf 8389107741)) (lf 14967070927) (lf 3326251)) (node (node (lf 32437673615379) (lf 9372026966613175435342) (lf 32437673615379) (lf 32437673615379)) (node (lf 127008023060679) (lf 134151425671190) (lf 127008023060679) (lf 127008023060679)) (lf 16175161517) (lf 3449251))) (node (node (node (lf 4764852231) (lf 5829873772398985314328) (lf 4764852231) (lf 4764852231)) (node (lf 11068316686594672508940) (lf 1157536164975558678) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448521) (lf 9076743951245441122378) (lf 14027448521) (lf 14027448521)) (lf 13872528070710259286072)) (node (node (lf 112709673787531) (lf 9150368773764572102686) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154597) (lf 141303753916458) (lf 16443154597) (lf 16443154597)) (lf 16711885001) (lf 3449251)) (node (node (lf 14295441541) (lf 9298140893534214635566) (lf 14295441541) (lf 14295441541)) (node (lf 12819325103) (lf 134149814042636) (lf 12819325103) (lf 12819325103)) (lf 1827033) (lf 3162439)) (node (node (lf 1302559) (lf 725156514947497992) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 16375906330) (lf 13490512009) (lf 13490512009)) (lf 1648386740367253582) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 7600770212876601507868) (lf 22541666230281) (lf 22541666230281)) (node (lf 131404458746023) (lf 141303216979994) (lf 131404458746023) (lf 131404458746023)) (lf 1089990970819895490) (lf 140204578791643)) (node (node (lf 1171471) (lf 8043735266125826129950) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 141303620386890) (lf 3825655861) (lf 3825655861)) (lf 138003407855819) (lf 3211543)) (node (node (lf 47830836371463) (lf 9372026953419035902006) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564849) (lf 1108019658147938316) (lf 1564849) (lf 1564849)) (lf 1892547) (lf 3277139)) (node (node (lf 270367) (lf 1071945231127920648) (lf 270367) (lf 270367)) (node (lf 8043708269824413548682) (lf 1125991177314582566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9372022478413690945710) (lf 1080983770423492698))) (node (node (node (lf 110512261177481) (lf 8855220867485170778140) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 141303217422446) (lf 11879702701) (lf 11879702701)) (lf 47834326425623) (lf 16980549853)) (node (node (lf 6420178585566483398790) (lf 8043618180232095678508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1531963) (lf 1157562559697469558) (lf 1531963) (lf 1531963)) (lf 14832853205) (lf 3408159)) (node (node (lf 963870386419859607) (lf 9298239979323086733370) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1728707) (lf 1098969578073276430) (lf 1728707) (lf 1728707)) (lf 16712081609) (lf 3342703)) (node (node (lf 1324087980348203014) (lf 909815644810723340) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 61028331806795) (lf 134153975922762) (lf 61028331806795) (lf 61028331806795)) (lf 2056435) (lf 7526983229984559317008))))))
set_option maxRecDepth 524288 in
private def p25970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86438787110d7e1b043c286eb0bce14e421b843b03162564410807d10990e7e34a86a10d3e258c3518961089e1aac47882e908d2256c352895f04f6362c3eb85550aa214dc25384ad0bce25744ac878508b61afc2b3870f073e086402e83c28e77033c0964469895213d432184690eca1e6a355c6ab0be63282359c7670e751aae34f82131b161f5c3008567053e0bfc2b7856b0ada2a8457c8acf0d5e011457e81fd0e061c1c35586b30f4e1e5432c8621098611ec230457d8afa159a6c6c6a50d4215542a5837506d609341fc85b29b17164c2b085dd86d60d8c2ee4d89833a194453545dd861a0a7a2edc5dd0ab6176a6c3c54b06ee0dac0de4d858362360e37d86c30f7a19e26c0c09d079135fe56b840315e935f62fa8c8a9acf359c6bdc6a50d4216442d54d7988ae35de006875f0ef61ac26bac5710ba935ce2b98d628f4b31843ae46c78f4a1b1a66bc70b19ae0e5a6b8c37506c6016402982649adf0dd41b18055009e09926b6c4931ac535ae02b8d629ad3132c22a4d678d4a1a842d5856115de322c53f4d658d3e14ac2ac43358682076216fc33505be0d6243ac28703de08c2437c86f062a0c4443a486f90de0c744494d6386f60ec26b0c4450785357e6a581b49abb0d8c2a181d89ab707a4192833d06f135662f885669aaf1d041cb4d558a8615141bc491f8a0e0fe246ac72b06b122de46a80e501c622da46ac8d501c2247a6a9c2310ade084268bc6351a2e18cc2b285f900360e8424e4d518bde18ca0eac1e703a9353e1bd839d003518e611082dc8c6b18d42ae86388ee717ec14e46c58d8a1dca6a6c6bf0f39352e29d86f70f6e1da2287c1e90a1e034c0de47658f6e1d923b7c6c30ede14ea6a4cbf708fe30223dfc7c10f7d351e1e784e28dbf1ea436f4d45981613346014d438f6e1c926a0c1a90eba1bbe3c986ee9a7f164c2d84d3d8356051a69dc30b059a34e62ff829e9a6f164c2d749f593ea27cc1bc4d35850e0ca40f7824c9a672a2c54683789a6307ac68e855106f134be2c2860a8e4f1e7c3934d2d8bee159a695c57b0acd074e0f381d29a53164c2b34d27951e2a441bc4d258ade159a691c6f10ef61c6a690c2b3053912f625e8d1c9a3f0acc0a34c858792321411b4d1d83d6064a68dc33f061934660f3834103a51b3e36787a90e9d345e2af85790aee016c00d4c5998b21c0a68ac7510eb9344e3b387ae9a2303bc687cd070e85343665f84569a1715cc2b34cff863e33fa684c0ef0e0a341e3c986d09a0b17ec2b885669a071d04355874f079134062cb856687530dec1d44cff8d3213f41ac81b50e561edc37b4cfd86b21e1c3c4872e99f71edc3c14cf98eba1eae3c987aa99ef0acc15b8b4c99eb17ec2b34cf3990a324a64acc950e2d33c638386e38ef61b8a4cec6a50d421a7c4d185b9133933a61298257143d321e2678cc08d5f07dc35286a10d3e152c2a1837506c61abc2cb85ff0cce33a42ea85d704ca106464384e2999f333c1ca4cef8ece1d1a676c3cd19d7321411c4ce98ad21aba673c09b04a208e2672c0470201338e0df81a88d771aec38f4ce18e3a1ade00686b58d6e1ad266fc3cd190a319a66ecc770729336e35d870a99b31c2c1cc8cd78d761d2266ac7a90d9d334e24980570305334602286a50d46161c2c483b304260e540fd8ccf8e8e1d9c3844ccd8ad2161a665c02f0035332622b8cc7997e0e62662c5690acd330e352869f0ad21752660c47d0732313c65fc74118b31ea43ad47518f261d42357c6a10d3e164c35785ff0ccd1abe357854b0a8631642718cbd86fa31be2c987198bfe159a357cc590aba1abc6378ae88d5f164c350869f0aba19a43518c6d15de0bfc2618abb14c6314438c86af0eba313c65dc56b15f211f42b68ace9973012400d4cb78ece1d8265ac77b0ebd32ce35286a119630f3c2d54caf808a07f2656c253046932ae01e825703fd32a6578840315a531662c985fd09be1a8434f8c590cd1329e35286a30aaa15442b68ca58786163a651c56d08411b363d286cc99431a8c35084730c15327e1e58c9d801a1d4464dc7930d593246037812a98b30bfc26186a50d42316455b8a5f192216aa64cc11f008e325e0528102992b31540fd4c9195b6027c35286a107ce324c3aa86b70e3a323e11b8c7d847616b262ccc870d4a1a842d583e709860bfc1b181f706ea099c64786af0e0a1d0c64884c307ce31f438e86b70eaa324c2b5856d15c2094c35286a30d3e2b140228c5903f6084c2c783b3072e186c30ec61d1291324e05183ca99230bfc64786af0e861c142aa8543156215b42108aad008a100c1cc8395076615ac55680450d4a1a8c34f8abf0b1e084c0fe861d0c362682647c7190ea231f45288ab101420f2a646c0a518fd322e35186a119130ad43064c8786fe159a642c71d19071d9c3aa4c8181420f3263fc053003531661298c5918fb094c62882390146296263dc40318f30f341cc8c7798c61d3a39bc7a50e6d31d6351869f092218c2639c23b046931c6027801a98df1a8c3508c6d856e18322b1c0250ac631ae0528047003531a6052801a98cf027c11c4c658e3a08e2631c7a90e8131863c9871898bf011462c4c5d83fe1abc3824c5b98a231660ff8c578e2e31563d4870298a7100c1cc4c51813e094c11c4c4f8266115a626c04503fd312e57282531539) (q (ReplayFast.packedGroup 6 0xd8c64483c30b0e163c13b855b0abe15a42b7856b131e16ac43a802f0492099c39d83f90fc623b44da89a7107625544a4843703ca09f418c85e70f061e1c35e86c10e4a1cbc16f839f05ba0a841718853027605c44548613003523b62a88555078615a42b787e306c60dd4133869f159e12b4476890b076a274c4f0825313ad23b634a82e512d51f8e1b1837504ce1a7c4918abb1542094c57747818152014400d476582ea3472388c31f036904de2318983026e32242a8855507861a7c4f28acf076a1c443b2898f11e91d9635286a30426163a388c02f05661d9209bc1371306118c388476586d6053c28781f48e23257c4b080270d4a1a84388855b0abe15ac2d68781031a006c06289ba8e231a943518589045a2a0a09bc4630d4a1a8c09b804900961c443c0856b0eca161a3c0caa1148a0dc41b182dd15f20b141cf47118d4a1a8c350860b0e2215743b2c0750b1104de2aa8551078604dc13b46d98d4a1a8c350860b0ac216b209bc5550aa20f0c09b846306e21b644a68d1d02e605c41cf82e10952118c35286a30d3e1a541b887110b0e163c2348cbb10ea25ac4a846d98aa215541e1800f0d4a1a8c0a6858f0eca263a13bc6a50d461a842c3855b0b5904de4c184f508c61a94351869f0aaa15444da8781026e214c25587e3001e05240a689891b0e02b41fb80d3019a241c41d82770db2011c4c883c30ab6161a36cc6a30d3e1a542aa854306ee357421188ed13421464071853b02321b643b649918d4a1a841b8804700a2264443a85ac93131a7c35186a5136a15541bb8375085e10ec6cb89a110760fdc07a81288fc7262401387e308c626ee2a5837706d606f40a449b38dd21e7c3b549898d3e1a8c42984630aaa15441bb8375078626243f1812d1076018438889e48fc71a8c34f87e3130600ac4d980c3003526ce23181488f8302946ae46d98d821b62309c6a30d3e15442aa83c3131226cc52a83b5139506c603987c082d7150c1bb836302d6075a09bc6a30d3e260c09b88a9063e1e043f184f508c61a542aa854b0cf21ef436186fb036a06c405683f90c2604f44d9801b12be26ea4d9c6a30d3e0ddc1ea80a9136635740cc88ec8c271a8c350869f0aaa15443098acf029e009c1e189e5076a262209bc6a30d3e1f8c2a5837706d604dc67d89bb0036030c0de49bb959e15542a889bb00e60f0a4ddc6a50d461a7c4c483b513ca1f06038858e8f031a8c34f81e103c622a44298cfb13751bf63c087c10df936662b485d69b2f1a7c35186a5136a15542a1842f0876268441d80f50845260e6c786a10d4a20842d58d7b0ab616542aa854308421a7c2a88acf15de2aec56f83810806260c1e189611542094c668489b8316226c0da478f8f521e3a6cac6a30d3e12643184d93831a06026c8c0bd003532262a8855507861a9435186a10b1e161c4c7855d1911257e35186a112bd363e15b88f09b1715843054cfb8d461a8409d81390c25329e35186a10d3e26e430d89ac994b14ec3218d4d0ed531b600782bf028e01c40f945398a7223c24a6c37506e20dac1b1804b00aa34c229cc2bf129a14e402c89c7931e264635286a30aa2155465245398d4a1a8c1ba8371046214e24a6c6a50d461a844a689910b0d264e35286a30b1d253635286a30d4201d44a649918ab616aa390c6a50d461a84388858702861c824c7c6a50d4615542a8837506e208c41e1856f0b0d25ae18c82a30c861c943db879a92c31a94351856f044a16224afc5f518d9257603b80790b1d1c862ae860c848309dc18e82410bce33ec390495b86b21cb435f879d0c85256634a879b0c8521362aa837706ea01fc09648358d4a1a8c2b7821d0b11208642688350d421a942d986a3104207bc4a6c5ab0ab61622426c835109a23c44108d7b03e608745778abb0d3e0dd41b182671542094c49448218d421a9441085b291e31a9435186a10c1a15842d5489b8dee1edc37348358d421a942d980ad0d3e264c34a85550a860dd41b185ab1af6164c2ca88f11136032c41a81e504fa10ec2f3878b0d861b6c08c80df04d6109c49480e5131d23c634f86a1132a1a542a5854306d60d8c0f084fd063e19e43de86c30df606cc18684e712d606744c848878d821e1a426c6a10d4a16cc015802f10430dd41b5824c8faf0dc41ba80a50abe15ac2b789e90462274c162802d18e2271a3c2c06d00351d9635286a303de163a388c6a50d461a84305855d0b0d14ce2548642873f362c34f86a312c21a944af86a112c61a542a8854b0a8616b42d5839f0e2214cc29b84a7095212c44ae895b109a11e409d8141110e183418f85ef0cf2127c3da818d0d7a1cec3c1882104fa179a388c69f0d462584352895f0d42258c34a855506ee0dd4388888703c213f418f86ab0cf20d5c17482eb0f6a1ef4478884d0d7a1b0c3c186fb0bce06d421b843b015a2564410808102591c4635286a11b1616ac2d6869f0d4625844af86950e22190c3cd879d0f461af435f86c30f6a1e143768765109a078c0c5805d0e7620843d3c27d0876179a3b2c6a10d3e258c34a813b0272256c4a684f5063219e2388c2eb05ca213409c894c8d570c7c27e86430cf21e6c22dc7b70f690e7e34f86ab11e20e7c22d87108e7715541bb83750e751c4635286a30a73329c2c4445b8d3e1a944af827b0d462584174869500ba) (ReplayFast.packedGroup 6 0x1a9406189530d4626d406589ab094e043c39586a1136e0c7c0f0869506b218fc30d839f02da23ac198828f1301043e1ab869f0d461a944da86950c85032e34f86a50186254c3cd86a3136a1a540ba839f05c2050429989a481871cac37f86e70d421a7c35289b7063e078405f86a3136a1a542aa837706ea0b940618851019614c425384a9095a26ac4d28987036605bc0ba88eb073e0cdc1ac81d101be04a441c810f022506ce05f86a50d3e1f841ba837106d60d8c6988a45027e363c03986c10035043e352869f0aa20dc41a98279021e23dc0e8808111d605bc68e41138d3e1a9435189b5019612b44c384a7135614c437380c310a20b9439586ff0d4226dc18f81e1017e1a544f7816f02ea23ac1cf833706b2074413c811311ee02044e040cb8d3e1a9435189b505ca2562061c2e503c212c40c340bf8d4a1a7c06186a1017e00ac06587e1003634f410a41438d461a7c2bc82d50bf618ca05fc02b01961a7c35186a5136a030c42882eb0fc20adc00d80a7028602fc4d241438d421a7c35289b70d4626d434a854b0a8611a45318adf089e133427189b0817f1a8c35280bf0ade161c4b083550d3e15541ba83770056032c3f082b7003602940958839063a09c447589b50186214417584b103c602b435089b70d2a15442a5814308f2229c18f87110dee1af4373818702aa26ac1cd8459133e26c421881b286ab1a7c352855506ea0ddc01580cb0fc20adc00d80a5025620e4053827111d6150c211899f01c628c219cc1e311350c76350869f0d4a26dc27e84f5114e050c4d243198d461a7c6a842718392032c34f86a50fc207be015801a83930ddc3e040bf8d3e1a940f780cb0fc2006c35286a10d3e0ddc1ba8363014a07241328d5d128a23ac0708839017e02f42d941ef8d4a1a8c2aa855106ea0dc401680250462264c1e181cb8ada16220e4c6a10d3e1a944db854b0a860dac1b180a5014e286c357830d09ce28dc4c08651136106c637686c30f46190a0b9c5910ba901be2c885d680db1a8c352855506ee0dd4095806f00da163a0b8c6a50d46333209bc37506c6080c132411784f2017c34f86a30d4a26d417584b103c61a54374870f0f3a06240a88117042e19040fb861502d5045e00a800f0d4a1a7c2a1837706c6353c029899f138a076c07188ea81a715a42c440cb8d3e1a8c35289b50186214417584b1015a1a844db837106d6034c1aa831f06320c744538953120a143c0658821107210d40b9805d00be23dc43a81ef00b2263a069c69f0d461a944da80c310a20bac25880ad0d4226dc34a8377022e14d427e84f9114e208406980cd120a20e413a81371aba23ac0b8864282e7078c0c5811d0dd21e7c36b417183c61e743d186bf0d861b5c39686ed02320d640e48186826f1a7c35288510aa2014c0238d61130e1c8403089e4822f1a7c35186a5136a030c42882eb09621a5408b813700a6190c34f86a30d4a26d4061885105d612c40f180ad0d4226dc34a85510a860ddc1b1879b0f461af436186f70dda1c440c388a703ae23ac0aa89ab093a113c234896b134a050c4a9416b8d4a1a7c2a8854306e20d8c25182dd135605641cf4137822e1a7c35280c310a215442a1837706c6076c475816b02e605544d581710946185434f86a30d4a26d406188510962078c35089b70d2a04dc02e861282e71a7c35186a5136a030c42882eb0962078c35089b70d2a152c2a18a3f030e1b9c35e87b50cea192c2738a3909a226c20b5c11707ee05aa0b8c6a50d3e15541bb8375074a01341d0899f0256261c41c806101c627120b5c5390d3e1a942a1836306ee076c4758a631462070452241178d3e1a8c35289b50186214417584b103c61a542aa85510a860ddc1ba81510092013c02b818702561ba441c86bf0e5a1dac6ae88eb022e14ec28c8517133e26ac2148179073e0cdc1ac83c304e225142e98586822f1a7c352855506ea0ddc09588390aa210e41e18986818702b4350869f0d4a26dc35189b50d2a15541bb83750362030c0b5804902e205cc02781cb11d60e7c31a89ab0256229c0ef82e1066e129c28b861b107213f418f8cff1abe045c4f440c3815a00ac352869f0d4226dc3f086950036030c45381e109fa0c7c6c1871084e7095454f41cb99f6072a0d8c37506e20dac1b181b11a61072e34f86a30d4a26d40b88173073e18d44d5861b15f1030e35086a5018506c601286a50d3e1f8435181cb0362006a0e5c3770d421a7c352854306c602940ed88eb0396085645380c3818603042d941cb83be029402e80ad0d421a7c35289b70d4626d434a837506c613f418f87110dee1af4386872b0daa24140e588f705d209cc1ac8339128a09940fb821483971a7c35186a5136a020403d8987107209d40e546d58d421a7c35289b709fa077c05687110dee1af436a80a500ba0dd41b180bd018a20e44108435023a09c44a28d7b04d5072e352869f0d4226dc27e84390d2a12b40f087690a76145c4d5872b0daa0c7c2a88371023a046402e8061039621441ac8d1d05c205d41cf41b383c2066428a8d4b03651b06352869f0aaa152c1bb837506d60fe41ea80a907a226c409481bd1aba267c41c88a711d6038c0cc8a128c270bac31f818b0f460b7e3b886ec85432a545568253159504de09b86a50d461a8434f86950aaa15442a5837506e2))) (q (ReplayFast.packedGroup 6 0xdc42a88081032601b40c180e1129608040e540818d3e1a8442a837712be1a8c4dc86950a860d8c0d8815103b623bc0e08a6280e3257c518883500da1a8434f87e5005e006c05e855506ea0ddc040812b107a0d8c08680d3039201c447740d392be282a066c20104c902f6040895f13c9020603983bf00ff01cc35286a30ada161a03dc5f918e901ce34f86a10aaa0dd41bb8073025620f435286a30aa20f0c4e38835017901d605380d680e71a8434f86a3137201cc1a9807300f6033434f86a100fe20f40f2805d026e1dc4069878d0e6a1c5437686a3137201d447c808110aa12c40c540d3817e1a542f3407584261a94351821703ee034c03a41378d3e1a8403f883d00e6033403d805d0d4626e405f86950e261e2c2f285b500ea07dc11288f905d2085a03fc07300f60174350869f0d4626e403f807d11f2215417481e30962062c37687710e260862067c4f70671033602e86a10d3e1a8c4dc80bf06ee15541ba85370a6a10ec219883d132a04a403f807d019e033405688f910aa242445582e906360ce203dc0bf0d421a7c13d827d11f201fc41e40738d3e1a8403988550d461a942c7822500f620f405ecccd00eb15542a1837506c601d2039c6a10d3e01b43f28185004e021400d855506ea0ddc09480bd04ed01c60708265129501b6350869f0a860d8c1bb81370092076c47781df0096013402e80bf0d4601cc4c584370d4a1a542aa837500da163c41e807104fa21540aa85e50b6a01d6214826d00e90556350869f0d4626e417584ad017e10dc34a85510a861e1c3c587890ee21e84375874b0c8206241db861509060d5209bc6a10d3e01cc4c583770aaa15442a1837506e20d8c095883d026e016402b819303b621544778061138a03840b8826d129504de34f86a10aaa0dd41bb812b107a01cc35286a30a860d8c2c78171085201d4101826c80eb1a8434f89a3017e252c2dd83ea80e704dc1ce8159026e0d5c2da839d017e1a7c35083a1107a10ec13e81e50d4626e434a83770aa2150c1b1805d009201d403981db11f2215447782e9096217943c387890f421bac32081890c2a05520acc5550aa20f0a09bc69f0d420e8441e89a302b204dc6b783eb8d421a7c4d186a51296176c0728a2c826f1a8434f89a307d605641d0883d0d4a0ddc2a8854306e20d8c0c981db10aa23bc07189c5145a017c2ed813711f10fae0ac80bf085e1a7c35083a1107a09f40f2869506ee150c1b1805d0092076c47780e30bca046c1d8c78b074b1dc436d43a186ee15541ba8c9082b3003c00a86a10d3e02fc35185510a860dd41b185b50b76252c136894d040a0154025805910aa258c68b815886af15542a1839d0851046613e843b023105560aa8355894626b20acc4a302b10d4e17482eb11f2020442a43518462072a09ec13d00350c760a2860a85cb17bc2b5856685c3124c0be41598d421a7c6538159135906c60f182eb096206c40c342798bde159a138c37b0ada0ec20e5c6a50d46072a0acc159148d08562b68d28828b051400d413f827e229444a81a310d104fe09f88d3033225f20f0c37b0ada159a0e8c079025906ce2fa82b7053905be0d18a6a82d71a8434f854b0a86139c27185930bfa19a20a9ccfd0bcd04fe0ce819711d1044634f81111105045e5548a4d15220456183823682271a9434f85730ba90446350869f129625046c4891c8197067453540c3860e247205fc69f0d4a0ddc05f854b06d6030c0de88a68187044406580c302a202fc352869f0aaa152c2a1837706c6075c4758197033226044d884e709c619946508a0b15be0fe41f4882082231a7c35286a1136e0c7c27e81e10d2a3612087c24d0b59032e352869f019626c434f86a506c6150c061815106ee075c475819912be298a065c6a10d3e1a944db831f09fa078434a8d850d3e1a941b18543018605441bb81d711d60dac0e281971302032c4d281130c960c32065c69f0d4a0d8c2a180c302a20ddc0eb88eb032e2604088810f10a2070409f80cb01520f546c78a3081971a7c35283630a86030c0a8837703ae23ac0cb898102221f84065801a821f1a7c35283630a86030c0a8837703ae23ac3f0855102aa054c4d5839f08b2043c24f41138d421a7c35289b7063e13f40f080bf0d4626d434a855506ee0dd425486750f6a1ef435e86c30dce1da437d853b0e220fac41083cf133e10c42168839130e04b4426807d00ba23dc42882e9031504461b583630b360c32065c69f0d4a0d8c2a180c302a20ddc0eb88eb0196030c0e08151035615441b88111022634746368a308227003c0d58d1e82230544352869f0fc20dd41b8836b06c6011c02980511a6221440aa815302d626ac1cf810f8ad618b42b340cb8d3e1a941b18543018605441bb81d711d6070405f855506ea0dc41b580cb0f721afc50b804700a204b469882311072214447b81171325032e350869f0d4a043a061c6a50d3e1a844db831f01861af43da80ca821f26dc18f80cb89fa1a5433c40c38d3e1a940f086a3136a1b9c061885109620bac0c340c38d3e1a94061895301960adc52240cb817e1a7c35186a50aaa0ddc1ba80cb107204b403d807d0b1d032e34f86a30d4a26d406589ab094e1da437f86a1136e13f40f080bf0d2a043c1a882e1073e05b40c688eb0a2e14ec0e8811502222702087c79b0d3e) (q (ReplayFast.packedGroup 6 0x108413682030ade15ac1338ca9122e2474342835484db0dac1b1830d06ea0d4c183856f0ad6099c53382198d0a03e20e4c0a30ad20dac1b1830d0ab61a9435083750b5616b41f3850f047608d438e87670eaa0f241ce81c91afd045e2a5854309ce0dac1b1830d022e2b045588a5109a215a455b835704da08644b6426d8aaa150c651421986ae1a7c4ce864f1335045e127836b06c60c342ad86a50d4215a410c80a30b5616b41f3850f04760e743aa87670e3a08dc1a982530ade045a10cc54b0a86139c5718a5915b60c1c1298357153210c4101c6a10d3e25b44b8864d12dd06c6350882112d219344b340fb81463212046c55d0ab61a94350869f011a199c101808d0d5e0f4417440f98d3e01b44a08651123902362ad86a50d4216b407c80df0ab61a94350808d074209b2046c43906d60d8c186837701f2037c6ae8375011a09ac0d886a10a9610cc05381bd04ee044421b84a7043224c449680fb122510de3508af506a610da253c1110d4a032c234c5b7127509de04680f904ee06c2219c36b06c60c341ba80f901be023413583d103622b6c05580c1086510e62ad86a50d42152c2a184e704070f542d5408d81f2037c2ad86a50d42080c1d0808c87a3156c35286a10b5a03e406f83c5040606c4047855b0d4a1a8411d85ab07ce10e41e88d80887303e406f83c50406101c202856d15950f463aa87670e3a08d413bc25504a215bc54f416f86ea037c1b1826b078a152c2a1836b061a139c0b78277122625b412a835484ef0f142a5854309ce0ddc06f8d5d080e0d5446580e9122d05be1e2854b0a86139c1bb80df1aba1a8434f835304aa101c10c8933126224b407dc64f02dd03e607c827707a202a42188a990d5e03ea218c5550a8615d42bd842081f70f4405480a50aaa152c1b580f904ee29641bb81bd01f61a7c2a18363061a139c571813f0ad22b6c21086850aee2b821e8c0f904ee156c35286a1144e0e861e885aa84ef15542a183c50ad2328a136c5550a86080c21340f984da0e84054843101f21abc17440f981522b6c52c854b06d60ddc05281bd03621a7c2a1837506c60c342738ae30866099c07c82768867296457183070a96150c27386a108661a1457085791532094c21bc9170c9a246a219c69f017e04442dd8970886329640d8855d0d4a1a7c1b583630aea15cc2ed8a99158a093c3578045061a2b8c183842f98ce1c5c216c7a9053e1c0c1f5c2c103fd0e86136855b011a28b45138a1306ee35742a5836b014e06f42ae855b0d4a1a8434f83630b560f543338a37061a04fc342856b146909b62ad86a50d4209b42d6433991fe193c481426d8742029413686af067109b61d080a5142615a41e281b10a96150c1b58363061a139c51b826d060e13444b643a1847606c4047855d0ab61a94350869f0b560f9c1d086690cce0bfc26183b799e608da1d0c36b06c60c341ba824d0aba34821cec3c50a96150c2738c9307920d54065c0cb06af16f42dd80be81971a9408885b7123221fc32980ca86ab297c2688af486a7297c1838af4867315bc50d42e98ade2a6213dc815106203a43ff4277827e15e43428ae084db1a7c1ba8363145a284c51b840309a2288c2bd857704da28d434280bf0b76250210cc6a50d3e237446d85b91171085e5288ab10d3e152c2a18ac109ce1344342899a8407156c2aa8543011a15cc21141c98af6099a0dac8b7105906c634f85550a860dd41b8836b06c615a42b6856f0ad6099c55b8aad1a4e2afc0da89fb03922ac40548a1f085233a435784090361072635285550a96150c1e2840307d210841fc898d104216e449241b5956e1a7c2aa8543014e02945588427143e33a43578407036324cc3428ac0832704bc0e0803b01de003464d86d0811b1a9434f837506c6176c2ea857504c9020600786a512861a844a3869f12921a541bb85550a960dd41b5802b004e06f4096888110360c7c27e808d0f0e1e243dd86f90cee02043268927127a0fe41e7892f0bb6040c2db8d5d145a038c45f408d8d4a250c34a87a681170234007808a831714843494189921e187449b4171859e0a7c1a0817a82ab1134146812a826f1114280855882271a742f2410f8c12142434040d3809e03fa05ec02f03e502060f280b309f606d203fc5f306fe11cc22f407b85d612c429d89b3030d01b603686a50d461a8434f85550aa20dd41b8836300f601fc023805300a2013c1e1898b0b1e05c4133894b0b0e0a842b583b505ba1f5c4b1407f80f600ac03680a5010101ee03d80270a96155403f83f900da02a403d804701031a8434f87e5003501fe350807b0d4a0dd41b585b3049a16ac2ad822d0d461a942c4407b8d3e1a8403d89950aaa0dd41bb812d107a079403680df017e1a9434a836b06c616cc3d3824d0b5635ec3c588350b2a1dc413386db129604641f48ab11532094c56d407b8aaa0dd41bb812d00da1a84352854b06d60d8c1fc80a90b2a01ec02984150206044c1338835021d01ee05f869f0d4215541ba8377025a20f421d827d03ca01b406f86a30d4a1a542a883630786271c4c585870f4e20d42b4878b04ce1dc44a586db05420ed408d407399ae07f2038c57700f501b60388a1706ee150c1b181d900e201cc03f83bf06e20dd41a886a10d3e23bc03f80730aaa0dd41bb83bf025620f407189a30736) (ReplayFast.packedGroup 6 0x75a22ec37f08b90ebe1bd83ae875b0dec1d6445f86fe117a230c37f08c10f761be83dc87cb0df41f243df86fa0f7a1f1c37d07c51a4e34f86928c931a8c32441d983ce0762348c69f0d211a3e34f868e8d1b1a7c34646818d421a020aac1ed02a90c6604083188d8301246c946bf86b214ec36287328d7b0d6439a87328d6b15cc20f86b180a6358a005c0a5023e0362003c47d0996002c003800908570f34212cd1508ad002e23e84cb084a002c664442588fa132c63c426f88561504212426984d20d7c13741938132064a357c1c111711ab6100858880e701140394695887614ec3b687890f0e1e9a33bc0810d4a1a8c2aa85510b0e25841e146758d0a2be2332c5fd0acd12b602a84ac8ca300fc63c46418cb2344c3aa463f8312100c513426d8d620032101c20304321a8434f826c8c17043407645dd810233422dbc4cf08a90dde2678456842f1d9c36941c9804e32e2073c483073102362678c4e810315bc2b680810ad209cc2a1855501be10a41ba836304ca1574350869f06d60724046830d0ad60a7c16080e7126624c448982170c9e2bfa073c08104e6177401e81ff0e061ea438b80e715ae102457a40e78b6e0dac1b1830d06ee037c6ae80e706a60c1c2048a548b6f2ab42048ab681cf09cc1ba836301be0994352869f1232247445a85b701ce08e455b42178d421a7c49989311226182c3278aa905d22b5a0e4c0810ad209cc2ae855b0d421a7c0c481c90cd2199c35782ff09862a445268a990136337a0e4c0810ad2062413985430aaa037c21481c90ad62adc10b8abe8c6b1ab4006408d811a15742ad86a10d3e137c333462d8ef61e5230ec77b0f5902362b6808c8c171a8c34f89330c2e24ba2f3c7b10cb102362b7808c8bcb03940748804811b15ac04645dd952a102454f41898bce1774565408d8102037c2aa854306ea0d8c0468ad3154a09942b4842915e2102435786a101022afc12889310d3e24cc1b5836315fe193c1868912811b15442a1849b0102037c2ad86a50d420dd41b182650ad209cc0c482c1011a179430e862d013632ac38187a90e2e31f411a408d83120b042a185550102037c214808d0abe15742ad86a50d461a8434f892b126a24e42db8a9f15962b9401e81ff080a1c2456d876707ca1d84261845108c6182c577427384e6094412b8ab684e709cc548462d952a11f454e461d956a11f4556461b8732184e63187168bcf101c2048ac48bcb2b2c23e8ae48bbb101456d45c58d0a04fa29cc6a50d4202fc4d7864f12ed14de0228ccf1899143e2878398822f045c3a145358f261dda299cc9d079914c605084d10799145e00686b50e110ba602282e88a1f1d0c27ac685022f1e4c3bb85c48103020408b856f06ea0d8c1b8836b0d5e349a08bc56b0ade045a256c2d3030510de0518cde84ef11fc0e8c04309f5045e040856d0ab61a7c2ae86a10cd2199c2618569022e0bfc35286af149a2a9454a809f03a22a6426f8a9d026611f422b875f0ef61c6c64741d1880609da08bc6af153d02061ba8363022e15a40408a1f086e15ec13381d0886f15ac2b78ab715822afc3428aad0d3e0dd41b8836b06c6099c69380450a2e12b416084f50a1e2ad423e84368a1f157c2ae836b06c611841e7830d0a1d145e04685510a8611ec251804f095a0b040bb862102121e5c1fd842e895b15742ee4437817e24e431085bb0f2e10be67783988757196467c84568543010c24184fa83a302342af855b06ee15542a5854306ea0d8c20a805307ca0f84081810909ca075c249801b075603240e840818ade0202061c71f0cb21ca43d840818ad60dd41b1856904ce12b41b5830d022e1a7c040856d0a1e0a842178a9f149a030c552442f87f6156c35286a10d3e10bc28b82c10a6224743428cb1086d14c61a983070d0a29542e2804518ba1dda217c55d14ce2b4c1838045085d10ce0ff839d85820a7a150c36b06c60c34046855f0aba1a7c2a88543073a0a842198a9f149a1a1418384f5079e25f42678a9d08c2117c14f829d094605e40a24433873a0fec1b58363061a02342af855d06e2094c0228a5f190e2b9414f829d05ba013c219814508bd10ce2ad8cb281871a140614081811a157c351837106c62bd45548aff086615b456b80450a1e0fec28b82c105ba07fc02787090e16006c3b387290e8e1dfc1cc85c50c2e020228bc55d053d143e046855f0aba156c35286a306ee15541ba837106c60f8414f82dd009e040c00d80c912ba04b227dc39909ef00343a087a90d5113d62ad86a50d4216aa256c36b06c60c342b4869f06ea28dc516826b142615bc2b58307143628d46748685123912a63d48d56894f028c350869f126624c421cc64f0c9a33b2219caf504a62aa21cfc6850b890626351869f03120e7c30c861712190e7e34f86a303120e7c30d893888631d3c2e283d18f521dd21d0c3fb07990e76578825315490ba666c81fe84ef156c35286a10b5616b41f3823b01f50866329865100d9045e2a5854306ea0dac1b1830d09ce045c0e48ac1156229442688569156e09dc2bd857704ce086455f4277956e2ac4350869f0aaa150c5568421080609b6101899b0c9e26620e4c54b0a86139c1b58363061a15a40e48ae315b60dd41b1856f0ad6099c10c8ae0839315b40e485690a96150c273836b06c60c3434f855506ea)))) (q (q (ReplayFast.packedGroup 6 0x1c60378adb0146192c06581590102152c2a183fb00e214e40b584e10da604440378af10d461a841b88363128e1864255453995e2020435186a106e20d8c32684cb128e2b9430c86d30957244447b82dc82d7028c350893f0223193c6b3823907ce1c7464183ca80e32b6c04086a30d3e01c4368863115ca290423d813109961bd41f38d6681f303e432586a50d420dac1b1830d02d6044410c864d12fe16e448d41118d4214e42dc8111122d0d5e2aa837506ad03e6325836b06c60c3407c4357818e3634014812c818f1a9435080c68407116c36b40f981960a7c25582d30102056402c820d01960dec03786a50d4215542a18363053a17140b581d701f20d5c1018427014a03fc00d80c7818e03242d945c58d4a1a842aa854b07f234d42d944ab8cea1714325854b0a860dc41b182dd0956094c27380f8895705642e2864b0196152c2a184ab1532192c34f854b0a86138454e84cb12fa0c1c52646758b8a01bc32580cb02b20204351869f0a96150c03886d10c620b54270847b01f20d5c1298c4b04062a6451e84cb073604c437a83831309171655d8d7d14e504462dc81108957124c273846088d30f9c0e5c0a307910446327893e819718042a585510bea11e40ac80cb00ae0dc40268d1d00b2003c35286a10ac216b40a686c50395032e0ac89030196105435086a50ac216ac1e785f50bfe17ec1fb84ab0d3e152c2a1836b06c606f418681d90222171412a8a5108d204fa2e2c3630a86076434f8a37146a1714509411186c60dac186854b037a044433a8afc88d32b043428abe8197152c2fa85ff0d421a942b085ab12060fdc255836b06c6241c1ea81bd061a032c1018afc81971a941ab80cb08d20442483c6010a8617fc2b0854b120b13941f249038d4a1a842b085ad0b5605641bd85550a960fe447cc0d1018a006a47bc83514fd12ae03785f515dd06262a18363020e05dc0eb4159917223d4255806f11722b2c33b8a9f031228b435186a50102161c2aa8543084232640ac4189831223da255c8b9095623d247bc2730bb923d635186a5010216242c385550aa20f0c1168d8c89571a8c35280810b12161c45c855500de150c2108159045a326447a8ce9095629da47ac6a501021a8c2c385890cee05641168a6e89571a8c35280810b120dd41b881f70bba08c464c84aa91df08b41e148ed851e07d2475c21b11b523a635286a107ce0fa42d98249140d23762ca80a707ee0f8246dc04b041922fe04a82349173165404086a50d461a842aa855106ea0dac2c385ad0b5616241e183f7045a0932037c0810d4a1a7c03748ab8b2a0f82454c015002204a409382890111229e19281bc914b13fc273489b8152006a44ac5ff1a41220e02c8210910309a413580590502083a43fc34b03b121d625d84b3075121a627b839490ab0ecc2c54853853a0a6c17f82c118b52146141812c907b100c1e447778eee1d0a41dc52b084120e667082369063165c662482d83ae0422410c32904fe0de240dc02f03e120562b983ac900b280c50083788fcb297452d83788e23338411a42ad8bfe0ab438847078c5a1c1a3e0c56f0f811f8e6a686428fc301040fe472f82621204162872e8faf11041d647c1843a08323dec2b505351ede0168c688f6b08b41df858a8f5b0ecc23d83ae8e571cac3ab47a988f618823d3c02116211e7e64187968f3b15b41d647958806039a06ec4930da60ebc21f80dc8ebf00e43af40dd875e1d841de876681b7037400880da8f2717f422f845d090a1d9a3c4c66b0cd20d240c5458f8402163a3c3c2f30c911dee20783b907591dde63082368eeb093c0ff477185fe19b23b6c47108bd1dae261876988f61d823b3c4d509b615623b0c5fd08c11bd637a84568ebf00cc5b847598806340c6294755879a1d2e68a84548e8f00e41cb47418ade096c39dc22104191cd6324858e8df3133437c4733842e1c72398cd7708a51cbe02081688e5b0b1402081fe8e571aec11a472984a200f40ff4725808a0e5a391c58b0b0e0bf425b86488e43063438fc02701110e7617f839c8e3717fc2cb871586f6342a389c25104691c46184829c898313040a6470f80860e5a386c02116191c2e23e8481172d1c0e1e6870188f60fec6b146fb899a0eb41d783fb08f61be61e68d150d111bde26686890deb345464946f3806a1ada378c26104191aae2ff82d3053d12a625486a883c700fc0f146998d06187a344c4cd189d078e20283988197130c065407b83c601ea31fc6990d5512ae2da863e81cf010c07340cf8956033a120c6990481190e34d86428d0f1a5c34346738d2e1a220f2c6990ce504760f2811c8bc71a742f1418783c6061a33cc6990cf119c634c86708ddb1dc438046b98e521ae2375c7290de91b9639486e48d971ca436546e98ece1bca373c7890e4504d63db81348dbb1edc3ac46db8ef61bc2364c7a90d9114ee3b5853a8daf1da429d43598e620d62353c72f06b104d636e8134801b1a9c00646b98d720032354c6a90019077e35186a50102161a0e6c1df0399073e0ef81ce8237079408d418b8d3e062a087c6a1021d04660f281188dab1a743d346d380ae35b2368c0811b290cd60f383348d8b0bd443a46c3888a247a096c1ed0259049e0f68126825707b4095412983da04a20dec1e903790f861be83e083b7079c0ed41d783ce) (q (ReplayFast.packedGroup 6 0xac49a41cf8a360cec0e749398aa615142bc857b094524de2fa829a926b0dbc1b4837306c200bc4fa49318cc21a42497c5ff061219a2496c2f1041d03de22180f692570bd4176820e8fb700b412481f48fa30acc05e4107876a0d4a082c105002a041a29dc3bf009a0eb2225c03f080a13ea044c089010612d42258438894b005c00c82890502040a089c27d0876044a250c4a50a7e1282279c43509e614ea3e5c7d10fb606643e541778c0205dc14f8d1906820764247892a82ef18041a3817703b224ae29184608b6f04cc2db49278ac2156c492c211041e0a6c14f833f05020bd41588378924712ec25983ae924315ec02c84e909ce147c2468d62923f14f42a484268487091c12183788c5f0d24293862f0d25043e195810e923b02a420a83e09237358c2ec85db0b2e1862378c0510aea1bc248cc56f0b15245e2cc841907c11b1e363806885b3015416c8210922711fc22949118886147c214490f805a0fdc12480d8921b086c014804b0ade1f040f9806f1217083c1a282ed00d9242637d8d63096a127a07bc28301ee04a2483c5210cc61a3a482c52b06921a3a438c51d10e121fe294887e8eab132c3aa4229805208a40f949038dd61d5a37dc0590df523de014821b11ed23e6028857504c2084247bc1f1065207ca47ac499030123c602c8d6291d3132c22b48b9887a109a441c57b110510ae265842a916711f437c48af89be1d82449c22511b521c625a81368ef3101c1e646cf8c5a1de20edc2ef109905de1a381770a52076a077c3cd0d9e03ba426c28706460de241ac4d10cb1208610e856f0b19202e0f681eb009600a4405427383ce07ac139480b8436020a3f7c02f03d207ac68f479381361ae23b3c1e903d60522399c60108b91cae2d685af0656143628686808df715ec1d646f58a52075236cc16907321b943a446d189661b1629284388d6715c434586308d4b198c14f46a389be0f8a350c5ff05391a7e2ff829a8cef165c2b48d588ceb0ca4191829c8c9712542fc845c8c33149c30c461f8a5205dc1a381d68c330d24317868e8bbb177405980b71015177643880b50fdd17160db802b028d0cd629483348b7317a42b48559069a17522acc5690bd217622aac5010a0e117a2a8c547037211c40a7814905ee34722a5c5e90b5d150e01d8cd50dbe03bc380816880db01b441040dd80da037229cc06d0f2512ae0368766826f01b409b44a780da356a21cc06d0ab10de60368378886f00fc1ca43ff89860fec1f2435186a2239a1e9c19911250dd61e9856686e30cec339436b90b222cc0ce88ae86c7047c0424357860e08e21aac2c100e50d4e24182c500e50d464bd819711450c76249846086331344183843684e70b4c0bd400b804a002a120c22504cd086602c820e84031a141d541df8096006a0d8c73301dd05ae064812c8223101401f8cdd1b01031e02c83ae817f028437d406f805201ba040c6850c3d01c60518ceb039501be10d81f080db01b41d981de80db01bc12780810d4a1a8c2aa855106ea0d8c2c4858700da19dc1e18267045a05ac1fd8a6f0bba29da036c111106a086435186a50102162403782010b0e0efc0d880ad00e2093c350837506e20dac1b18a7314f6273c54180a300420c6454382730e3a1df411a823b0b5a16442c98a7f1a66031c34283ff017e0904036427387ce01bc6b8837b0d660e4423188f90db108660888835150606c4037837506c635ec13580a50d421a942d585610d4635c41bd831d11e106c60388d8d11ea20d40884189814633b20b7c3fb05d1050e051814282d70204352869f02e505662c8856682871cac1e4411180de0204352869f06ea0d8c13382650b22107c2ea40fb838203ba063ca7f150e0e7c546407180de0dd41b180fb0b2a330c037837506c609ac06380710b2a237403780a907ca130c6618aef1416093c1ba83631576099c04a814315f21a14061830714c5030e061823880e3165408880710be6192c0ac854b0a8602a448241598b2a330c037837506c609aa088c06f06ea0d8c07dc8b90826105413540c7818e17d4038c59506fa01c2063cafd0b2a0204352869f1576031c57785d5082622e2063c5b500de0dd41b1826b04ce014445c80a90b2a01bc12780810d4a1a8420a88dd07ca358c50584c309be11ec5318ae90266115c3ae8c6118fa22fa037c06f0b2a031a07cc04d0197009c00d406f80de164c063c0cb02b20dec038c0810acd01be0378a8d00de05641bd80cb0102159c2c98c8b15f901be03780f914fe1554037854300e2109c06380a502b2014c1bd802d0035031e2aa806f00e20fec07c8ab715b6192c35286a10a96281c1fc83e90b6608ec1a980fa80e301bc32580f9156e2b6c038816f145901c60ac808100e201646b183ad041a220c1bd818906ae31a4426407180e201bc07c8adb02b20dd41b88273145a031c4748d8d19320d42063c64b0a96150c27380f900de2adc0388273145a031c325836b06c60c34325806f06a606c2063c15900a60dec2aa854b07f2325c05280c7003501c634f80710c96152c2a1811109ce2502088c06f01f22b6c325835480e301bc07c8adb156e028c06581590d4201c4253811102d6130c10c84cb04722b9438e846119060e6c1e48383124105ae350806f01f22b6c55b80710222150c325854b09ce24fa088c0a30871) (ReplayFast.packedGroup 6 0x221c36a888f0b460f4c151c4ef0ce109e60f381e910b614540f687ed10820bac258869b03ba10d42768ca4835b079c0f4819910b614540f687ed1326210408e884705d612c434d81dd098a06b44448435194906b64c984c503ce07a40cc885b0a2a07b43f68841023a211c258869b03ba06b43cd87a308b61dbc21d888f0b46169c1e9886f0cf106b64c98841023a211c17584b10c8506664c98841023a211c17584b10d3607b40f381dd033213c43fd81ad07a609e426884c90546231c2d1869511990a8e21a80b30dae1b741f6427983ce07b43fd807b12da264c0f486430f42221c36a88cd0b46169406d88c706d602d450741ad9326210408e884705d612c431f411d80f625b44c9836f03ce07a41b4837306c207ac08e82a310820b9c0cc84f10f9e09e409f81ad07a6193418f86710f721c9c152814b057e34ca152c1e70c0e230c17182a485cf264c151896d03ce07a40f587c904f204fc44881e703d2216c19d851503da1fb442081eb07a6193427786710f661eec3df88870d0e19cc30a85b50daa223c2c0857f0c4a21aa151c96d132607b40f381e903d606740d187e90f8e20fc13c813f0ca6144c19981ad10ce0c540f287b30f761efc44386870ce618542da86d510c616042bf862510ad06b60f581e91121047603d896d132615140f681e703d20d8408e8849035a06bc34e859d0d1e04fc19983a50fea09f436a82a30f1a1e0c22d8337062a0c3c17388a2874b1a744c9884903da079c0ee81970626201c13e86d50f1a1e0c35e845b05c62314302833911ce19e219bc1dd03d2079435e88a305c60b9e30288848547079c0f4899312da1f3413c813f10c20cc442481dd06022344302888505c623546a182a2835b047403d896d0c8a06b20d7c1e703d2227c0cb88e2835b079c0f489930a8a0d84347813f109207b40f585e90b0215fc04581ad0b3e017c032882e835b079c0f4886d032e22b208ec07b12da264c0f381e90fb209e409f811d12ee19143e5411d83ce232c0f4899300f625b43ec8279027e146c34b833703da20940f5884f111a077413e843b0daa1e2c3c683a5035a23cc2c2896500c212bc08e81af0edd06b602f82e7023a06b435e47cb83da20940f5884f0bd216042bf88f30c4b022c02f859f93d6279c34289de84f315141b086910d1e18942c882788b3b191403d4351932620ec4bc43399326079c0f4835080f71f2c57d83690a9a1a044c9854503da079c0f4836100f616542c88add15721a442688307027e2234412897b063e13f433c87bb110e1b544bb859f0b3a0ce406d80b1141101ee3e58afb06d2153434089930a8a079c0f4836100f61a44576813f11a21a143268af70fb222862b58cf480f72bec4de83690a9a1a044c985530a8a0dbc0f681e703ba07a41b081eb0bd222842fd86010d1e1924573813f099e23444bb897911962234427882500f625ea450c5530a9a3314009837f08f21d9a3e5c55306de1f2c32485ff1502164c2a283610cda1a4c2a98557198a15a42f4837b0b1223bc2c3483b83ce07a445047cb92e21a2c2fb899303ce07a42ab8aed0ad634a41be837b10762b7456684030f9526960f381eb001e05f24d1c3e9079526862c885e91b31267e2b88278933b15c40ac499b8bf2124423049998832258a4cac5fb1309264e0d98a6093230dcc1b082650aea09aa4c7c2d5053d26362ca837d198926162c88cc492af0df4472c5951a49233e34286208c4f165405383f707c5109611681f086e319142c343598c8a162216fc4250795071e20281c584a2050a0e1c40704aa050a0c3c51b06e104660e1843b04fa1afc1ac81af074a0b7c08c81c1030d070e13e81c280f709f425882eb063e01ec0e1c1c7038a0d6416f818680f70c7c27e843b04fa12c417586bf038601ea19bc7d903ce232c0f4833b066e04fc4ab85530a8a0d8431389850f0d224630286030295211e0f381e9119e066444843d383ce07a41e9484183ce07a40f588410332211a450c8a1032e2392473c19709fa239a424c1e703d207ac4248197108523460f381e90ca6193c1a8464d83ce07a432683d387a6234214cc2d50bf60a6c2fd82d50d1615d431982f90aea0b542fd8299041e005c69442998aea0b542fd868b0c66165c4c6830b053223e42c082210ace35d41bc8d5506fa0dec2ab8422931b0b54497c5fb053d0a66184892f06560a624c5c2ed05b91c4e04d8712931304bc0b2498784aa170a4c2c68f0cee1a4a4c1c09f0d71260602286b892ff00e41cc46f981421be2077c40704ae03ba4bec3af087e358a4b8c5f70b2619b20d8c1b104710dde1bb84cf1a8125be1f1843d07c925b62c985f10cf619aa4b5c033080e14ca4b4c757079914be297868e83b70cf40fa81db03e51b4621e85fd0aaa17f43b086d108bd258e2cc83e492c30094635495f80a604024aec3b513990806240820092b307b40f3837306c20414080805104cd25560bd817f00ae126a4a9c04f020125460f681e719c925360f681e71297014c20a8100928f250c0478947013e02544f881ed03d20fdc49a80d69293294c1da89c8928f250c0478a4f012627e44a2c1ed121e29c249fc02b01ad24f649f893c85c3079c0f582e09287250c557809f14ad250e05080a3149d2506322860c927f028c04a89fe927b27e404b8aae92772aac1da89d4926b))) (q (q (ReplayFast.packedGroup 6 0x1f2c22b4871843a07c2437c54d09c91bce01086f290db07040d4474b899a1d2c2d444978aee125a435c255047116f62de865890cf0924005486581460f32431c09d12d52186349866683fb1c240fe4357813e0d5a42dc30719cd215e293869084db026401d81c110ae09b23e6c2c102fd13ae1d684eb1ac51c3e04d870e8f17026401d81c10f9a09b235fcc1f0b32308a233c0230f15119623384650d7d215e371816890a719bc308484f8b360f92037c80b00dd21262f786450c1d13ae18f841509d62472318c6450c61086e2ff8d0080df23dc475821b00de083c0f9827f068a24ac1bc4847883e0c5a421c7c1043a07cc48581f090830b140fe483f925601b241dc667105f0d0c3494825883e098422d88f88ccb166c3324807880e064a3fac09f18a20104670470f807a1c3a3f1c0231691064e12a8192883b107420884388fb313343b187570d1211ec6b183fb1901125e24b841b1ac51f5601a8b068e1f1adc38747cf80761c4612a87108f9b1b6c0d447cb996e1e5a3e4c31f0f9106ee0dd814a8f2700ec3c947c9923a105437d84eb063516a605085a88f8f028420286d712d11efe1a081d68ca3101432847bb808613dc34d47b999ba0f223dac023168d1ece29681d68f471a2c33647a181222d9a3cdc0930d71168e34d8cbf0b451e360118b42854b0a24152478b81261ada3c1c0910d6d1dee01f8d1107291dbe204825703251d1e0218b928e4f3354075470f8e3a1c4a373ccf10e5d1b5e01f86d68dbb047c06a46d9998e114a36bc0990d7116163a487630b09122e24583388dab11fc686869a8da311f41cb46c580720ed41ca4455899a028422a46bd85060de2353c0410d4d1ace23f804307311a9e12987108d470d2c0eb469b88fe1c3a34ac47d07311a1e28f88a48cf3028c0508b688ce711ec18d467185ae0602331c2f709723472329c1e903da0352326c32105d5082e16a820a89df010c27743f5869a18ca1f8c3f107e9190e1da87468c7f0cf419f88828c4b0f944b786c48c13012c10741b9805611c40dc814e8c0b07ac0f48146818f12141de80c68b73108c28f852507d90916125824506f116a626683ca8b4704c4489459f85aa0a6a2cec2d30535161662783ff073115661838c508aa313fc28383e28a7700ac0a6406b830a01aa297c48908b914561cc83ff08ad144e26f834f0da20f9227ec4c307d913e602683bf075d13ce26680a1193d13c63ab83ca89df0284276c12f09510fd61fa843889d721c41f244e990ea11e2264c3fb11b912f60a384bd029d11566bb8454898b094c429444b813a112a0d8c09b036112c602186d881bb15b406e44af814222ca22dc57312350dde0998376888700ac2a842758ad209d21dbc0a3076d10d6053894486c700941b143718ad60dc21acc56b06b10fb6300846087a702a44a543a5814e243a1b5c5910ab10d462c885b8869f166c35143398bee1aca19bc04503f50cd63008d20866715b43da43318ae61dea0d6c055035904fe1a1813e85c3015c170431f8152253218dc57b11e10c5e2b6853a862b0d3c29740c78af6031a187c80b12190c061a1890685d7180414f42e78c020a72171c4c308f61182152c44302510a8e1bd8d2a84eb17a42c4423f8812095c174420389d614f427441e58aea015412d821083bb00540c686c1066a05ea0d7c483072d06b62bc82db0421068e2fd82d7053506762818680833309fc1324153805a09240f840cd85020d14066413f8cc604762908690823315141b0856b0ad21a4a03dc07b0332068c0a9811906360c5c18f88ff129e25ec30485a912e60e244b341198332079c0a988cb03d2264c03d896d0fb2067409f833b023a0d440f5884f05d612c40f688250d36077408c88ff04ea256a08cc19902a607744c981e7119607b441281a303d6213c08e83510d360bac0f4807b12da1f640ce813f067612c408c89770a3616942d3833912ce13f433c84350405054e0d1811d03320d444c9884909620bac0a9863f0671054e4c9819903ba04741a881a30626212417581ed03ce065c40381e900f625b43ea819d027e0ccc0a981af0d36168c2d288d906d6036c0598275141e1a9c18386e7047d054e34d827d0876054a0d1c11d03320d4434d807b12da264c0f681e703ba07a40f587cd111a1fd4421886109620bac0ce813f0a36068c1888315061e21cc45188850b52182444c889d0fc613ca0d1c1ad03ce07a40cc8861132601ec4b687cd033a04fc28d888d066204741a881eb10860bac25881ed0fea1a6c0ee82a304ea09f40d18873035e0ce42d381e51132116c21a84f90dad0a8e34d81dd12b506b60f381e9132601ec4b681990f9a067409f888d10c20cc408e835103d6210c17584b10d36077418088d112b6068e0f481ed0fea22344c9827504fa21cc2d281ae833b15141b082a2833301ec4b689930a8a079c0f48361033206740d187c7035a194c09f82a38d221a3c13cc5ef133906b64c98199033a079c0f581e9034620fc08e886505d612c434d81ed0fd201ec4b6854503ba0d840d6885d086a13b432187a10f46221c3b786d50a26218c09f85e90d2106b60f381eb03d220fc43282eb0962190c0f481ed03ce1fa43cd87a108b6221c15188670b461b544314199823a264c0f681e91082211c25882eb03321fb40d682791112190c3cd87a108b6) (ReplayFast.packedGroup 6 0x93438181ed03d220ec06b80a50032254c2c981c70ace2644047823b06de241c2be89850e6a15bc08c84c30462169433485ab05fe17842b685530a8a155c21183c30286057406889cd079a1d3c3ab83d10d76170c12b87fc939b100c2038a208b4b19ec2d2457d83da07a406b89530b26006400a81eb010a020c0e3857c82872b0c51285450aae108c2a9836f06e60d841e189db076a050c13589910cee1924489483b86e60da4015824c8e6b0dcc4c2854506de10842c98d29120e15bc08c883b0462199c2d2c5a50e69267e042857d0105254e2a2854d09ce10824a8c1ed03ce254a3c5c12f0f150e9e2a28557074e15c421448b78a8a155c2b685690851226e098899e902700bc15f86048e6b154c1b785570e691ff611b8a1c828707b40f3814285270df41e783a700f60a4c2b340d1952627440688a188e6b15b42b583c30e691c0e06285a08bb30df444d45a78832099a2d0c37306d213863f7824c818b0924062442180f60da41b0830c836b338408a40d188120ed4068415d8aae15142148553078607b40f38ac913be28ac1da8143916e034440980e90ff903460f681e70369031606283f714f1031611d83e70a8a155c2a683c507f209242d085a701a203140ae81c514e229d42108703142a108c2028143049e15d42ec44218a8a07b40f3855700a203fc08082610841071e2a283690a9a0d842ff860109c20c3403d41c586f6016400d415d8a9a155c1e283f9018a169c2d0824904760f9c1b08a4502ba06640e383fb14da29c40e28a14838f17642b98a6d14e228540e38a7482bb15342ab83c507f20314124823b03da079c5238951020a04041278031009e014c5368a71139a29d451d80a3046a00841da87170e3a318c62a86b70e4a05746264a4787ce155c2a683c507f209240628a4504760fec523824f028629c2523c41f07f60f9c0f681e701fe00c40238a71139a29d405183b50f7129161e2854503da079c2ab837306c2099c52280ff020a014c2104a4584761c0e5388a7d0386285222bc70308ad23d602b88f49137011c44d4a4186860c323dec5f50f7928fe292849e84130a7c02a835f067e05c4104818d1aa528f6107821106960de24dac601068226d207bc0f7011528e6261807e8c9b0b54326869c946f12fc3c34a358a420fb2105c579041512ce1f68625096614942514a318af20b54107c20f05020842516c3270619062e349818b0a4e0fb2513c3bb010d167e2fd859e9447087405e4a1f8966142421c4a1b814e139a1a3c3470302075250bc04902f51a8618486a0942717a42b4858a9417029c00d4a09804e06f2503c02703bd07c601481f08d7b0d1435e4a03867a0b724d7c4470b5d0a36226828c856b17d415a89ae8f0700f43c149fb8902114a4f7c0a7039126b623789ac93a70bc44e9476585e21d924f4c1330d6d24962fa855f002e24920fdc25303f525b633d859312da19a429084ff09c5279616582a905350b6612f82d893c30b6c02a820e8a1711cc4d685f308ba212428e84c1094506f60a3814d0a1606f24ebc5f50539274e25c8764939f13fc2908438824b049411783c1011521b604c812f10d9272e4e58bc31776132c5dc49cb9a8a13442678bfa938f1c2c23f8bf68c4b180422f45518aa218924e2c64b092a0b5c0d189c1828205fa4dec5fb05aa15e431d498b85d6262c17349bb8e9e26e61e8839e936f2f043428bbc936b0d1c14f47b381fe1ecc08149b38c020a6a288c5110379082602a82d304110a361468128935f076c14e49ad8be6117a4d5c345050a0de2312c4b30c491306260860e9347025c4d142f385da0bcc30649a78d1234542d447d787721f5c2c3499f899e1e2a305cd070c15264e11687d092f70c5c5894979814e2cea4bbc13111cd25ce2b684ea92e31d243b185148e9704cc3a54651813a1942077c09d01dd037602b80dc918715ec461466586fa1992037c04b00dd144e2cd85128d3b17e42cf4679813a19e21b1c04706c513e62b684f884e70154139469786fa014c44d45c18d3a1a5c2e0496b81222e0209bc3bd026d25a61298b8692cf118c0a6496586f632324adc67b0ccd253e0178a80929b00bc0138b149297104c6b94945877e16324a0c56f062e13e41df82250a4a163425b849e8f9316543e446098ade089430440f986f603e2461c0591185247615f822d017913ae054841500a613aa461c317077e089401388c28f030df43c046b1882a1ac23e4c0a90f9122364468854923719ec69f49138bd2161a487c47d1741243633d85ac921701142298cbf072d21560228c6318aa0e5442a83368cbb0f9432e85d4910b17c444248e791d6010c23f88e70e61241e2b58d2c91ff084c65748f78b2a2f8a479cb530fb62f6a478c645177d23be20c836a91d70e3c1c385a291cf0e143dd48e38b32267a46cc5ef128123562ca82e48f37008c3cd48d184c20daa421c56f1085045604f8114919b08b40a948cb8cf616aa32ac6850ca9231e2668c80918b07041bb48c3841a03dc043412b851204aa459c5270d19228e2678307114522b62fa85669147095444e489f899e0c1c44ec68501852266127835690ab084c42a489180422c7a447c25506ad22362f085c2904b17a44124889807a0264443c517195520ee33d883b12d9221633d861090eb008459145438382150a439c4cb119e)) (q (ReplayFast.packedGroup 6 0xb04404813481c3019402f827300c60b8426f860106c20da4186829f058204d4173837304ca0df44a38a19151e292c553830701c211640bc80e913a205fc65c802914d905fe0f681eb0022029c1ea83d9010627dc69a806081d31d9c183803f03ce07a400e80e906ae21dc45a871d032a1ada074c01d007e07b40f381e902fe1fec3f680e9032a13ea0bfc10d005627da070c1ed03ce245446480e110450196139806300be079c4e284df06c20da418682e703d611ec4d2817d002a00c4024810f00ca2a8a09acaab14a6288456a83071055043e1b0836909be0c341738733021e1514347837304ca08cc300836106d2137c186829f0582225c26f894703da07a412887290e121c14630813519ce05fc0cb89eb14d2043400f87eb03361ada0cbc1ed060e2724086881d0c9e207a0bfc4df13e20d5c507406586c20da418685450d1e286454789d114962a9c1838065018a27da032c55306de07b408688290c2e0adc324882680bf09cc0f381eb00be11ec0bf817d05ae015c0328a9b154611f4549406583d6079c02f847b02fa012402b801502fe0b5c16089a504e601940628301032e2af423e8aaa860328cc23e8a20832f251c0cb427b851e18120cbc1eb03ce11ec0be804900ae00c40bf82d70582065c4f38a0d14ca1ca4384801f13d1065e23e872913fa27645298709003e04cc3c1413598e6194a032c37306c209944a38ab31452277412887290e0a318411c80c5032d017e02f802700be00ac1398065026a00f401b89c2826b09cc02f8065003a08cc09a89dd04f604cc4e442338fde29c209ac05f003a0dcc1b0827304ca04d4119819684f7251c2618d78832f0dbc0f681e703d20da41b98361145220143f28251021a1fac0cb87f8826b079c0f5800f02f60b042ed801d02a20dbc0f681e906d20dcc1b0827b14522014128810d03fe1fac3fc88110e120c043c1881f032a04d428d833b0dfe073213dc01d0467251c2618d790266050e3f78a4880cb1fbc536405f80c607ac2a9854503ce017c160895500ca05ea02fc06300be01942ed40fd86fa16646824065802a17ec1be8065074e0f5c2b340658ad622ac1be837480bf018c02f80a70189017e1b9836909c207ac2a9854503ce25541b9836104e60994031837d03da07a402f8a1913ee01941e783d9003632e40bc89d1021a1fcc40780b7106501961be827303da079c03083d5003632e40bc89d1078e04342f2883680bf01940f585530a8a079c4aa837306c209cc132806306fa130c02f817d0036126c1ea83db07b203f45148a1d1422313c3ad8c550f1e1884341814304a628ac2b985de828707b40f581ff03f200dc1098083138503f60308a0113f227c43948c59189d01860f681e703d2050c13d806111f602c443c406181c2039446b405f86e60d84139826500c607b40f381e900ae01240bc805f143a27e44ea83c7021a17943f9880f106e02dc1e7883280bf07b407e8a2113da270c1e3805f101e08cc41188ed1429017e0f584e31096018402f807289c707a411980b1142a23b444543c783da07a443e8819016223f207ec1ed03ce07a4128887d117a206447e80e301620ba44fe406584e62bac55e8aa314661ca43848cb70986313c53240638a8a1534271827303ce07ac170806315862a5c2e981e704e60b840318ac3152e2abc300837f01a2155c1b9836103d616e41328a2504a203f423d83c702f60b0403282e8878f03441bf860105c2018c2ab85b906e60d841398265152e2abc512825101fa1164007876681fb289456181ed03ce07ac4d2817d002a012432989db13fe043440b8065930a170a031c2e101a209cc4a384c306de07b40f383690aae0dcc1b081eb01fa2aac69387f10b72099450e840510020f1c4af874f08f6318c62a817f02fa10dc1608049195e275403180650fcd20060f681e907ce050c06d89f88fe30d841b7836904e60dcc69382e11556079c0f585d3809e05f40bd847b08b20b0440085d1809e07b40f380d302de040207ec1e704e60b840f587f1009e05f422c860106fe0dcc1b0890104ce03f4400895081fb03f42e885d30acd24060f3804f03da03fc400c0110ecd1fc617081e701a209cc26181ed03d2155c1b9836103d616e4132889712022a4c52584050ca211ec4d2817d002a012432989d113ee043400f87f1100206543e3490185c2130c0f681e904a224044e68c9307ce050c06d89fc939b1d3c3ab8c550d761ca4673899d85820bfc1754901928e130c20283cd02ba1d3a44bc7ef142920ae54985a58b4a339a062c1ed03d2194c06280d68b4f02a408085a701a517760f681e90bba225c41580b11201264606880da92bf10140f18c77078d203620187b89013009c0f681eb0106021410983b300e51cd638d89528ba315140f681e70aae108c2e880fe8bb7079c0f587348b0316042ed414383da079c0a1880d12be02dc3fb80e91011257e0f681e703d21fac07487e8901b079c0f480b501c602cc42c4143901a02cc0a1480d83da07a440680b70fe121ee2038255073d217e2ba8158907715bc69447fd8bf226723e6c5fb14191cd616b817a8cd30f9c1db45c3880a102456c45a598ae1ca22bec5ff106105be127816e82bb01140f381eb18c631541cc8c4d08f61f320a1c1e703d221ec070885e823307b40f3841f12bd03463f7837306d2) (ReplayFast.packedGroup 6 0x55c0af82d5108902de11980610b360f8c26183e107f602d4049815d025e07446bc8035067502d613d8233014e24d406240b3816602c60f681e703d202d442e80b10ffd02d60f681e703d202dc05a87e884670184068891b0fde2a02070c0290849018603080e1078e08ca1eac0350076270a1e3c06101c210d44fc423383da07a44c889f881c303844a9419789a21e2a070c02300c208cc18f83a706020fec0cb894701c205741b48361061a293c55582eb025e010c27d82d509062af20cbc36906c20c340cb43a78152245a070c23306020fec0308a4f063e066c0ae812f0f361d240708a93072a0ed44e88375804e1762070c23306020fec070430181522562070c15d025e119c384879b0e9208cc03083010eea02a40f681e701fe011c18f80e112760e52180c36906c20b0418682ea85c315ac31d42338286008c030823302ba0da41b0830d143a01ec261878a84e712046bc40b383da079c0f488b110b202cc3fb411988f626f2030c953046604641708061112e0254011815d007609ca030c24f05c204641808897015a168403043018232008c1fd83010b32104c1ba8251074e046405685990b420df41b4854d10be16c42fa8680874f05742cc837d15260e9c3c9874901ce341455143a782ba04bc525437585c20df445b88ad145d0c0612782e10a8a155c214830104aa094c50c80590f822852180c7ef14f90b8608c80ad0466154c0f681e706d2155c1b980a9063e0b84127810501fe0fec20c803100a2011c1e1830104a6277c56483b509c21772180c095152627441da85dd072a08ec3bb42e1863e008c04a815d04721c7417083010d6e1bcc19dc19b13b2202c53a4301863e05740978a5285c30254011815d008609ce1d1812f02850466119815d05c209cc08c89ed067627f4021895306020dd41d1809f13e10e8e35b8c6486eb02a40f681e7049e041407f841900a2281412989f686770c7c4a9411983da07a406d811901a10b862a281ed03d2153400e827b0842286c06b427b8fde27ca139c15d06de07b40f4836906e60d8413d879304e60464180427b84661d2413d811902ba00ec04d83010d6e1c7411c8255140a166417083fb082627f419d80e70f990cee04d815d00760c0435b871d04720954502859919ce27dc2ba837d0acd0c060ae812f13e10b860ae83dd09861e2c4f8427b86de07b40f4836906e60d84139c0d101b61fbc4fa42658b22342a119c7ef14e22a2c1838a488337057402080431525065e03d854510dd06563058634823307b40f480a7127d0196012811900c905fe00c80130ca5057602f8a43102628ea09ac2b70c2104663818652821f04c40978a5a81d307b40f5899e81c31fbc53a40d3989a011466b406583da07a401280d680c7101c463405f80be01ec0f381eb00c6004400a827b02f5018e13980d300c6034402f807b05fe07ac07082d70bb623d4007804f0ca627b44fe89f713fe01944fc40e184e6034c03180d100be01ec17f85530a8a079c0f580e901c2194c4fe89f713fe27e403289ed009e05f400d837f09350386074806303ce017c13980d300f60bfc0f5800f134a05ec23d82c100560382074c0e900c6079c0f4894304e6034c3f780d103da07ac1bd82e100ae006c0be847b14f2043c54789f71536036c1f38118821f0074015810e82331bdc524410f93e228044df8133099a00dc6bc40e981a61fbc1b7836906e60d84074837b197200944fa40e983d6079c031804902fa11ec50b82c10bb609cc069805f00f60bfc2a9854509360dfc65c802501c327f44fb89ff13f201942e889ec81a7154c2a281ed03ce0dcc1b081eb01c2013c0be82730bb603a408780d304ce046424d837f0391043e02f807b01c2079c0f5804f021e05ea074c1e703d6018c070804f02f60b04056893d00be01ec17f837306c204d4127826701d205744e8829504721c5c62a8c4d13b205e61bd898482bb03a41b98361026a099c12781eb03ce018c070804f02fa11ec0bd80ad127a017c03d82ff02ba0a5411c871718c605e44a8811907f625fc5494179803226120aec37306c204d413381e703d60384027817b00be01ec08781e703d60384027817b058205f423d87ef0232174453a40e986e60d8409a826703ce07ac070804f02f60b040be847b00be01ec1b783691a4e0a3c07481190ba22aaa09ac1e703d60384027817b00be01ec0f680ff021f004413d40e18fde2854031837306c209cc132854d0aae02b41fc80d10a8a01842118735084d0196202825119ce057438b406380be01ec1b4836106fa018c0328015061a17fc2cd80e107c9019602f807b03ce07ac0bd828f00ca03a6008860481c322dc2b3406580be01ec0f381eb02f60a541be898500be01ec1b0836903ce0c342cd83e506fa07ac0bd829502fa018c2a2855708520e8c2b3406383da079c1b98361009e02a40698101083209cc133405f83da079c1b9836104e6018c02f804f0b4d017e031827303ce0da41b0805f138a180417084df061a0a7c160813501c201140328015001e01240bc810e80cb225c02f80e100ca09cc03182e109be18041b08369061a0a7c160813501d218041b0836909be0c3414f82c1046608fc1be82510e521c243828cef18c21c940bf8357129105fe4c28af281d30384032805f04e6018c17084df0c020d841b4830d053e))))) (q (q (q (ReplayFast.packedGroup 6 0x120c3c08b0713660b0458781c103c512c62ab8021161e155c010801d038a2c542cf8b1f000a16bc58c837f0c0226cc00d859d058201445868b070906070420284b08b632c642d7c38d071e1d2a2d3c3f91639078e002800100422c340b486e30e8a2c541bc84b103c60fec46e8b168b47147427342bb857603a22d0c2bf1445155e1598a2282ab16440aa4553858a0dba0aac8dd07ee09241d2841902aa16ba2a8c5fd06fe20c22a6c4090325151604e87788a730b2415482968a5f17ec4f2804b0b3e15e416a8a31053e0f7410845298aee124428dc4610a2711746b1897d0a3e13fc491810489ef15842bb8d630c7614ac1a185cf1261138e192851089c3147c21e810489af04c435444bf8c8a17bc42485090c1912ce00a86708957029c0e344a38ad618c220ec5710839126e04d886a88f3101421b443b86fa27ba1bbc46d0a5d0a4604c81c108fe0dda119c253117d081e14782910f1108161028207046508662bd821888730b0447f40f1831a11841a780f10a46076221ac0490e4110b633181488853137c22f442587da07ac3124277826209da211c177138910861698882883b1a2c2cb85d684fb166c13e435b861619b41a4829e84d70d6c1b3826a869b0d3434741a79206069a1d8c33d02ad046e19380e88227044c1d8811a80bf017c3de42fd85fa03a2207c1cb014632721fcc5f308e611721f8c507088a041208dc43b02350f76190833f01d109062b7805505a617d40ae82410acd08ce1a2823287b717a40b9427180b20cc40638105091a106c13843d98ab61c8a1ebc40304a606221eac1331af10f1e04987a086f300840118b00868f12fc21f8104839f1f0c37681ce865b103c08241d9868e076213ec4d707c5046e13e811a863715ec18d897d0a3e0412060c011031a051c060832d14110c7e01e872d0382342206ec56d0da6124c06e831e86e7148c29483ec86df01040ff8cf102d10da620389bb07990d86342830704a6030a1a7c18d02f9088e18380c2843f087c11180e8867717e44c743378bee165c3d1431f88ba1a1c230430186fe17f469442df809a0dec01280e1045a364415ac3bf009a021a149c02f02c109ee1da85a2848b336419b42438026159a02fc05f0569090602f89248467017c41f421d80be1af20fec05f143d07b602f89aa83d7017c2a841e980be273a0f3c05f147904de02f813683b7017c42141d180be10720e3c05f0a25066e02f83f082ff017c122416380be090a044c05f0111058602f81da82bb017c493415780be2132036c05f00d9037602f80dc8287017c29c413580be12aa087c05f1ac9041602f843881d3017c1bc40d189960b7a062c2d7125d02ce05489988163027420280ad807e13dc21b407b8af233d2032c0150109018626583ca80bf01941be80b10b2a15b42b3860100f602c42b680650b2a0184381805f0aa6151405680c5093e0ebc1d4800f052607d2056ca81016215b4032859506fa22b203dc3b300ca01841fb80ad07ce05740a1812f128e02c418f83bf00f61ae439e839108c607a40f5814b0ece0adc4a740b180c21c0c068881b01a2019403083f7016227f40a18213018a08740598ad081a302c453a40b382ba04bc0cd8a9308ce0b140fe40b180ca01841fb815d028604bc4a3870303da07ac02180ad0d721aa43a48c550162031407080b30766022c1098225150a29b41628cae8167057402181af150902c6032806107ee251c0a180ad0b2a0df405980d105ca154c0ae812f00be1514251895d016103460598a80818b019405ac59506fa2282059c9470286019403083f7015a16541be88131142155c2a983c302ba010c09786a918aa1ae43a4805f0a8a0dbc0f681e7094619240588821076a27444f3872d058a120c073824f04da0fec08289c28163057402186b90e7a1d2403083e7035e0e4447384630e662baa056c0610e060074011802113e610944df406580ca0184381854d0aae0fe40bf802b018a02940e38605056e057456e8ab914c228bc4f18021100e2614576407b87aa0572032c0610e0615342ab83f902fe01940128015038e254c2c980e880eb1804239813480c3018400e8023004201d403d89f3137e0344212407b83da07a44c8407580c2008c00e81ed03d201d413d406180f60dcc1b480b5015a057403081c109c202ca030c0b5015a01842d0891b14c101ee05a8061046605741b7836906e60d8403d8a11149e02a418f83a7060202541a78a5307f6043c13b87e480f702d40568061046607a40f580b100220054054807b0292154c1b4854d03d611e415b81bc80f728742cd805f0a8a0dbc0f681e90aae0dcc1b081eb09be22bc03d83dd08f60bfc0ab893902c209ac214821107360a3c04284bc82c3137c20982990965055e1fd809302ba04bc50c80410fea28ac20984fb144102c605a809302ba04bc03082330b3607b40f3837306c207ac1a783e107f602c4514831f074e2b1c02186b90e920e541d983b513ba011c045824101fd02c611980610b360f8405a809302ba02c418f8413143a28ac2ff80b70546286205bc12f00821fd412986a905fe10b2058c23302ba01842cd83e3069e02d4049812f00be154c2a2849d016e120423f8ad1155628841d38ac902ae1aa462a816315261a9c12980b102c207fa0b1c5f7137a0b54352415782ba079c0f5819b02c6) (q (ReplayFast.packedGroup 6 0x1a623f4c04d020a0cb41dd88148e0300ac59d45e58bca0a6a34ac0a3001e00743c485078e0235e221ec43d0a0d18e631c80e883a312140e841d98a561a320bec1d902f914462ba87fe888f09541d1443f807e1a52206c0a304710d9e1dd8104867f0cbc288431b867e0d9c186410f887e043a144c40d0fd10326300831a80ef0a2422380c900ee04b20ebc9b503ad13661dc80a909b20f7c0cd8686902300b406b480f84a618aa343c687025a21441af882c86df0b141b7480b8ada3562404c30706ae348c43648058ada0c02400c24f0f151ffe2f98158826b17f40828135091e11823fec18d0e450c6e2bd845d063611821dec56d12fa0ef41d747fb8af2266c248831b08b91fe623f86508f9b15743dfccdb0d761fda2efc133013e0e8a1d5c4cf02660c1c04683ab0eba1a0c63088990bbd1d06183889a8e2b0a7c190829a8e0f315425144d989b21f3232ec3f307de0412315c2c50c561cb232dc2c5094618ae38386208c47026c04f8b668827008458c4137882616642b6836b07b617a43a08137069a1c5432d865d0b5600541f783f30f3a0ef61de8104826f104c1ed837d026e252c3158264826f15b420983db0bd21d042cc837d002a258c1f08265026e188c25d4741882616641228521129600544b142fd8bea01640ae8741058e0b3407482b1053a0c9c3084287850e0bf21b7c1c104a20dba1b9c3730f7d05b60b680fe8637016418d41bb855e11c40dd45c7813a1ada1e0c48d08de04120f4c5f908ba11842b5837f05ca10a408e864508d6171c0f483c10b0d1fde673839d0e51186630c89051ac510ae098842a8c3700fc204861b09351fd620280068fe706fc2e847f1804a035a3f7c0510bc916362c6829a82370cfc08d451985ea0f720e6c519039911a61b5854b07f611a237ac35f0de9152e2c8854a8cd3087c46d40d786fa282a06ac0d501ae08ec33447ed880e09540c446a18812039a34fc6a10d3e0b1c07442ed8bfe0a7c335829d06560bb407447e78bba03a415482c90d3d0f8e4b787e707c51fae01c804516211fa620b81048fcf0fcc08247b3860e1c8237ac2890f6503ee04c803b01f5075637a81d50a5a358a17dc2fb12590cde17f84c3066d1f961a080fe8f9f318424d442d885a053a3e6c4d30209047632284290c6e0d2408e45778aee01642cfc59f05aa16362f2829e863713fc491831a889319142b583590b1a11241e147c392da0a0a104c2cf0411130623a84c08f83026c3e745d58baa26ca18fc099063d088e04f822286d302741b44361813e0d82100c13104011ef60a889c68cbb157432e426d825e09b23ddc1310f751b5609886d489e704cc2794455826611522dcc02f0b711c562cd871486b717fc1ad431b80b20c6a3d1c37d11c51bfe028882481df00f4077444586fa1bfa03cc44500f1128e0208840885317bc251434f8bfa10a215fc049069d0a4e15f82928f43028c11a44bb8ad2244a037c02900dd0ec617783b087e312ec1f8478b8ade224a16cc57505b119762cc865c8f13028c2994785897617e424883b9094607a423045d5809e1ccc0bb89c0889b0a6c0a0817a839f17fc1ad8860810b17641be801b010a029c4544089811202120c3c1cf030d091629285270ba904a622689ae824f01141224089820a12e40948127051202223c1c3b509511de61e0810486cf0d9c1334777898631ea3bac023169d1d8609a87608ee7149c41744e1887a1384087863a85070adc4424101867e01b2072c01700320424080828307b9038e07180e51175147e280851f1a8d0ea62bb849107511d9e16b80c5092a04fc17046178d3a0b542bc861685c3180417044f780ae0dec16b85fb018a15dc27b85668e4b0ed4392473d82661334431442d885a1172158c2ab056203a239ac02512c91c8e15b89d708e601fc0a5853b0a0a229a18fc257063d09ce09882728a8702642a14721893609544dc87168e2717e423047038476038237fc0a7005a054c3c283a48def00e41da840310d11bb65d2801300be2e4a369c047014a047c3d946bd84a21c4c01e8c948d4b01642bd820c8d4700bc20d423383f6315c119468f831a0192343c1010d46040a340c37f0ff9198e23e8cc880cb0044032416b825e1fd203cc07902d5194e02a860105a6185c14d464f912a0acc0b0869e8ab700f4584428b801e004428f8523021108c6322855b06e2163414582308c7717c42c9895a8c6326cc30bc5e505d5182e26c86058b2a10921edc56907b506be02181ae83d7274c0a3814b002211640f543438c6e18cc1a188568bcb083c108892b07b9177615786a08bb702a40e345d3875e28fc1d645d1831a285a20dc05503b50cb620d832c8a0f141c08245cf856e068a229c47d08a5170e15b89368b730acc258c5fb096216c615987728b4f0adc4eb829b05fe0b042d242718566068a0e2c1c5002a00740ed82708963058414d4443856e167a138c021038a0de40538b17161e16c401085a7004207141bc80a5160e029c1388b15163a11ec58b807f09861942138c021038a0de40538b1716262c3c0528b070b4e15bc249844304e22c6c203825506320c0459041c5838a00842ab81e3856e2c720e2c0210aae00740e28b15000a000c2588b1706fa006c02a8b0d03c6239c58c41e38aae008400e81c5162a167c58f84b1162e0df400d8055161a) (ReplayFast.packedGroup 6 0x17fc0f04085882e00c401b8041007a2d8c5b88b07031a009c18b83bf0816021220bc793082d1e8601e8b068f2715b465e42158bfe085220bcb71168a2f842ff846704fb1c2438e87f68337029c2cd827d07c20f9426e819a84fb029c20b8289033609f23b4c251073a102410b80fa8e5f027c05b46e5808a1614372872e85a317fc168830b053d0e7638e870904a631441ce8c4c8cff166c1be8906824b1db4092458588fa161233cc47d07a9156e01b855a8bdb024c04f80991669175601580d68197011c06545a3824a113414781ea8abb0efc21a436f825e0dba29bc25706d114d6641886489eb00ac638434184ae0e7a0c1c07500fe0fe433f85a2822f01fc29a83f881e3117408c85690ada15ac078811717862f045dd8bb70bc62ef208bc56d0ad215ac2b7855d17662ed45e18bc1136e2edc5de804509ea094c08b82c1058a11ec1758715171a17540c18341061903c607881190ada15a42b5856f08ba2ecc5da8bc117762edc5de881704a611f4201880e81e3117408c80f10cf215a42b6856f17662ed45db8bbd16ce01143e687c30e92130c3b48c5281e304642b685690ad615bc2af845d0a6e25843bb80f117662f045db8bbd16762e342f683e909061d623c3c7330a6a18923bbc09701462cf2078c1190abe14dc4b0856d0ad215bc2ae845d17662ed45db8bbd1676011405183e90eb211ec07883ec8a6f117408c85690ada15bc29b464988e60a0a29bcbb3176a2edc5de8b0f04a6100c1da85370d890be6324878705f20a6a29ac47b0eed0c262f485ac84e712044744159806a09ca08cc53502b2113c061845d0612272c5da80a30b3e012c02a81c5171a04c408c41ef814a07ba08cc5fb05aa167c14f87150062290408c8d788e77014412c873a82b3056429a80c308ba2f043c98bc30fea178c0038b67177a0fec4684793976a028c4bb85e51719197e019809d0a66197c6bc479182621e4a34cc65f11d1193601d827282bb08ec12787a082b314d45db8bc1018611745df837b18de2f0c02c85f503c209040ac815d171a2ef41608481026221ca29acbbb0d3214d406185f905aa19341758a4111e218ca3b5c4fb0ed614ca34cc53506fe17e469445e58bfe015416985e50d55195601582af036e06e43f484bc878313543b6433187f60ecc34c42fd844a2512063c0590662195406380c907820bf232ac5f303c114d65dd8301177e11745e18bbb018614d45db8bc106fe14445de8bb50146194c5c68483008628e463d46418c82219229ac0c308ba2f041bf8511177a2ed40638059019218c423d848d0582233c3c885350f5621ec5b38655098626b4337c1050772074232ac6550cde01d2061c0c317651f0e20289cd07990d0e2fd8343053d17de0b8830c85db11ec2fb40c385da1f0c0614815814635dc6b4443385fe10ca058c38f01611f0e3e18bbe901f0b0417447c383660adc2e188d905a228b2176c2ed018518de01589648bef0b5c31b42ed85da117219bc46305062efa176cbb50bee2edc1768337177917de2fb837b1a5117b60208045171d14de29b874305821f0a19bc0a30d1617a41ed89a107f6093c42a87170e9e103419b83cc85db028c2c9825308061bf438b874f081a32b40e583cd05fe08ec1f384c31a6e0d6c2f682ec8dfb0f444464657826227ea2c3c5e10b0d178e201800687fb1a1440740c381862f02122c3db06d635ac122834c862b118c4298656860b0dac48289a085cf17d40ac41cd8582170a061c30905ce113c101845d17662f0c4e58815176e001c23e83fd08062ef41fd8bc30bd216441b583db049e1a0c18a834d176a18ac12280a3018626a447083050bc61bf40e64819993a268a40acbbf176a028c1bd8bc3115a16445de89b704a6030c382c2ff03650b9e5e0845d06120b9c5d98bbb06fe0b045e18bb50e0a2edc27a8bbd130a17cc5df44f5808a094c20184f503fd1c161bf85130c022e344c28bbd136e094c315847b07f22efa173c2e7176511a6127823b08d10b9e1738bbe876308ec17f872b052d0b9e22e8bbb17862ed41bf85f3130a2ef44db8253076220545c682e7176e313420184f589ea1c1240ac2530e5a1c143e1c2eb18c20bfc20643b184a6028c1628b8d05d60b9c17f8bb70186011408b83af89862052184c817177e164c18085f1050619ec3e1833d05e60c2407485ed121a16ac1d8817f0d86162a0e8c05303a20eba40bc5c3177d19ce1f38672902b11ec1f645c787da11ec3ac4519807a171a110c17b10fe0602035c181042601aa0d6c57913c206b40d180c5044214622cfc5fb0b3d1de611283bf142519ce11d854a8cbf0fec33944f788fa190a13aca13146e09d224cc01f0d710cce24c84f685bf084c3e841278812095c0934121824208bc04140f3805208b418b82df06660ad4079828c8a4706344b3448986ca12f222ecbcb17720b86017805e82c300bc159816081e3117423684ff06fe01240e482bf031a03c4291877900c904fe1f6873305d60b84290813f0d1622920f4c37f03d20b9432f8428826b148c15f4125891204d43f3818d0249198631986611481142e3fe82b7004e142a409c03d110d07460e883ac8a271804173c49300ae144c18e416193660584173471f93660b9c19e82dd05de0bc438f47fb8bf21fea08bcc530806045a3ffc37d11a91a6625d83db0c7a))) (q (q (ReplayFast.packedGroup 6 0x17342c743d9873615ec1ec85c905450f661ec85d683db01642bd83ad03da160c15185cb041907b602c857b0d5a116a036c57b00b218c416682c7019212343fd86530c020f14036839b084e247c45c8441124218940f687d70b16180c31c86750b6507b62bd8059019212143fd86010a2d01b63fd857b00b218c416682c701921234242860106fe0eb418b83b90eca04142aa81ed115a26b423785030c22362c697857f041a01b42d941ed8c020be431882cd058e194c0dd81ec8a6b233c367887a8a2f0be43eb450984aa0da20f6c639041a07b42c444f580761f520cbc307032d0f96050813307c9107620e80e887e71f2c34441878902196c0c383f2894712042518c590d1113762b6848d0cdd135610984488287211c18b83bf028512ee1bd8c7e85d3100c12982e88927130c31d44338a2e10ca143c28710790b8e050804508060e746778c8318a60b8c1e6448f813e024c5aa445f88f61c92226c045107a20343ac874f076611ec62a82748897029427a4143882215b42fe81d10922050c26a85090b26199c3b9866a887317c40f0441d84ba17ac20e415d8e3a0fec1f3836b02ba152a21ac2f305b910be23f844a854b03e418b83bf0d1e0a9421a4275886a10e43604235880a02742f4856904a2215438b874f046a19cc0e540cd819a09d21f9c6e709450fbe20188c687cb1ae43ab88c68783100c3b543a9865a0ea215fc47b057d0cfe24982be863f101c18f43378bfa0f0215acc590945078e20181e307390a1e641839c847f03ec68786b2842b14d413e40bf809a0efc2b680be83c7320c4634171804a0c5c27c82b50a4a048c21341218bfe00940c6804902e204843f341cf86f60094026801a8337284c14384ba816f0dec10a4085810a12ac04285db016d04960118978816f02dc5b38125176e02145da84df0bfa118423d81910aa22ef20c8c03d0dc904960428bb50bfa137c2cd81f7063a266c5c68bc1058a16941ad82ff131502de04284df0bfa02dc230847b0b0a066c0c8802303c615445a540b7810a154404284df0bfa166c0cd846108f60644264835b039e2ddc1ce80b719de2d8c3928125160d073e04284df0bfa066c230847b008a064426481e3039e2e7409786b6839f137c2cd835b02ee071c00a85fd08be1184211848f0316073c3368509067e168a0f1c045081210bc1ce419b810a066c2a8808509be166c212801506b618941f6817716e200f40c885fd17e61ca42628423091e1a4c226828f0cd90646042819b17c22dbc0bb80850bfa071c00a84df08c2117c23d878d032215445f341918ede08fc5ca82c1089902160c880851775066e2b686648323191c0c8873f033600ac5df85ff03c5064632387bd0e7e02a43c9804506fa032c58783b503220fec20c8395177a1d241298cdb177e073462641918f26191c1be873f01520cdc33f80cb161e0ed40988b8d009e2cec011859b07c20f941f383ef07e613741c881050e720644631872509ee11ec3388bc08cff191c59d80230f7a02543c989810ec6114c33f8bc08e7f191c5b387bd0c8e1cfa3dec64717691e4e323859b06fa2edc4058bbe8e7f17fc2d38bbe8dcb1024217827c8d8f1b1c39f46b78d6e09f2223c09b088d191e22780848c1f02a41be84f48b0b008c599451596e204dc5bb44c981260264599436f996e33bc23e8514810b02142ff836f06fa2f943728045098a0adc60341e3856e1302042c1330bfe0dbc04280a906fa1e4c0cd89610c1e132401081e3163619dc58e41e3808a078a264c133008a166c4c187490b0a1f0c26486c48c1f17fc2cd837d16261fdc1da847d12162fa42318647056e183a3c9c1330bfe0dbc02280850152166c3c9809f0f5626044f48585073a1ef23e1c59b06fa20723dec37d0afa166c1be88168f5700742ec83788f2704cc2cd837d16861e6c407436f86de0212219c25308660e8a394c09f168a2e5c01180b688cf0adc262436f8b360df43c9859b12e62f842ff8375162a00dc3e642178152032a042c467008a0df404285ff16de15f45bb84c5056e2de2042c467010a029c1be85ff06de2f9410b801d082632e45cd87690f85085e2ff8be506fa085c372c57d1809085e128809908121dbc1ce8b9b19de085c3d5436f8bfe0df437287290042206c1b7843b130a2c6a1b7c59b10360df41c9857d120e2e7460787bd06dd206e39480210b3617fc1be84090ed20e74677843f103610ec40ec907163d206e4838ba08e5317fc04c80450e51205e4838c0e8dcb166c04c80a706fa205c00e8021162632e45ca81c10dca1fda40bc133008a029c2cd837d1302203e2c287f7920e2faa233c59b08ce17fc0f08b7083c7078c26247cd898a0adc5fa446788ce17fc2cd81e10b4e2fd23c9c5ff0afa07845f944678bfe166c0f08be0882f11ec0df82be810b17b4042804506fa105c5ba8b4917ca17fc128879319de085c233812f17361eac20487c3930a30123d5c0450d8a0e540768b190766042c013868f19711e4e2ff837d130a0e746024417826601142ff841716de2ccc233839d130a2dda20bc5ff082e008c5a187930afa2d2a3c9c04519ee131220bc5ed0bfe01144f487090e3a1e4c3848133008a16d41ce841717d11e4e3fb898517cd1ca64f4827c882f0adc2e182c1082e2dbc2628b76882f1ca44448be6810b02142cd813317e2) (ReplayFast.packedGroup 6 0xf820f6cb7d0d0a2dea0e5c601092a1d9c23041bb813a00cc0c1c5070a6505c634284810cb503de09d80f68297008c40c414988722de2044c027009a00d427c83bf062e0a9429285d30a9e022209dc4f90c1218a412640898972151c044412d871213ca07bc03509f20efc18b877912821824112878b02ea05c407b4035827600d2032c023168100d603280530a06019402986010ada146c17c848d06560cdc01a814b083e0524096403580ca18042b681ed02c2046431b8035043a211c5ee8beb0eea2e843978c0e806b058401a408185560a6a01ac60100ca014c040856d0a36123417c8183100a019402986010ada146c17c803503ee020409640358102180403280530ada146c24682f9006a060e20f814b8a92180403280530c6e11c43b686870a0a004421640358306020440281bb0f4e07b40788b1117262f545ec8bdf006a0812096c5490c020194029863708e21db4282842d0022052c38a829f06e60c6c18680ff06be04b20a5c9d30c3e052c15482dd06be0d1409680fe83772f440c1c08100ca014c300856d0a360be419581498b1a052416681bb0ada014c2c682c70a6a03a412c86a4828704bc37940c780a6096428b86a4810318040328735010215b40f6884709f20c5c0c1847b02860fec20880c7043e0a8c5cc8b3717462e741f4868504a610c40e542a3844e008c151807518190a8e2b686010e5e0462113cb5107fa2d2a10fcb4317c62e545f38bed07d2025c16283c90f3e233a040c0650e6a07b442384f9062e0efc23d814307f608745a08bd50ada025c1f483c90e9e0f443c78bdf17b20204342863d0b0e16fa10ec0650e6a230a102c12f060e260c3d881be83e30dac1a683da83db0194029832b0ada1054358879d062e123426c41d9916607646b141d18146027c22e41cf89be213a0dfc685106906e611381f083070194029851b091a1214032836703a101960b0806482f301640ed416b8122026c59e414985f6347209fcbc10e5e2faa09dc56d0a25048e2a18b9480cb019430080f8820b008c5a840f98b2a078206ec40b07721bea064c8b3146a1a32032c60106f6261430080dd00ca03c45fe8b73173204bc0648bd501f230042488503027e01341608b170042222207ccb9901922f5412b812f03820264162872d0aa62224384847b0f6a008437483ed162e130c23681a917c60c1c60140c9825e070401d86010af60164064858d0afe11ec160801d038a05a43708be318c209541ab8c030bba0cdc10e40ef8b2a0a8a071c30702d502ae01187a705721fc45a0406d825e0c1c1d1406582c201b4032837901f20f14055407d83821344077406580ca18040bc406582c201f4032806d078a0ef43d3810500ae038c4cd84c301e21c3427f846a81c701b4032807d077a041402b83c501c603c2082c7a70c020f1428180f101c60c7426181bf08d5038e3d3870d08d60c7c44840db8c92060a03ec3eb00cb0584036801d009a0f14402818302ee0cfc30080f100ca15cc28d8485091a1fa43b684710a0a130c0a48185173e01b45bc8601009a15cc28d847b000600040e089890dc21d441d0831680cb15b4032804d02ee0cfc28181cf0c02146c242848d00fa18943b6821f020901f6300804d0a36123423d806504d220141e2806d003a03c40c18177067e130c45284e70a0a247c0a483ad030a01f45bc8b9f000600040e089890dc21d441e583cd0716038c4014065809a05dc19f8601078a15ec064858d090a123416682c700ca163c12d4065809a18042bd858d058e0b34064848d090a20140e781b90c4a1db408283bb02461bec032843d03da04ec06d41b9809a18042bd858d059a0324246806d003a0f1449088a50aaa14140dc891f02920abc37d807d0cd2081406d446d809a140c0e7873308da1d8410fc3bb02461c7c0a08064843b0134300857b0192163469d8485091a0b1c334821f020a087451344ff838203ba235c02116350fae0e2806c877b008458343a98042008c58142b980b201343d34215849e1344404406d82c201b20dfc257007a1514077874f037e31541f58cd2817b0ae405e411d90262f9a036c80500da0ef44cd84910e66180408e8b7880db0ef44cd84c309221ccc300806d06f604744c28c0d17d2101c10a411d89fe124408e878508d60ea21dec3c5077a060c5bc43bd877a0f140c143bd8c0205e46098c0d182a07f45f4432b8a8e14fc24283bc840f0b1c166851101d20cac103458f81f21954055425b81d2096c33444fd8c5e19b215dc2bb03e901b60b0806c83fb07f412a847b09fa0da22c4c02f03b503ce1bd804d005203cc00d457f80b20324318847b058209b2036c80500d915462b08660823b15ac08e45438bea169a058c385016107a60f487128a6b0bbc31c452986f61c6228bc2810de908263518208818f14f406343e38b2a0f8a288cd3b0d3d140e2fc852889bb02843bb446f8af2167a22dc37f0a2111062c9890c82ab11140aa44278af227821ecc5fb13c90e6e097854285fb008437b42f9890a1372126c56d05f901b60368bd1078a180406e856d00b20324318847b058203c45b7826d172901b60368601078a03745b68bdf1726065c07841fd880e14d44ce872083db19d40bf824d04fe19a2063c50303fa1892036c0590ff615ec318861901921214300806d018e0be40f6839b07b2)) (q (ReplayFast.packedGroup 6 0x13bc08c41e397362fec0f18bd7010a0f0c60541e386fa010c025852f0fe2302424181e3025e2eea0f1cb49012a1f8c35c87990c1215bc16088cf18de302a0e8c21f00d607445ca8043026211fc11f8b9517c6078c5e8808517da25dc047824d0262010c16283730f2e16541b741e386fa012c3f88b430f1a09dc10b8b6e83a3074405182270a5e25dc2fd8b9303c62e32113c97708062e842578b8c83a30a1c14583410136027c04a81d106fa0e1411380b5169e25845bd4385810a2eca113c22712c22db419b8b7c868325dc145431987d62f7a145c28717322e4c01385d916c6150c5cf4287850e25dc04a81d100960df43f8828b16990a1e5cc8b9f0bea255a10fc06b043e2f945dd809f05462f5c129834117f6100c18c8c0b0bfe0a1c1f4812116910d065eb837d031a009c0e485d9068212cc5ba85fb08f6064210fc21f08060e145da84af17d6173c5f44385843e0f1403580a304f603c409983ef099a10443a982d7018a1b6c211436787d22d02172c5af07c908fe20186d919922fa423184cb05062fb210fc06b043e2f8c13d8bd5008a03c45ff85f508cd087e10f80b500d60df45f5847d05462f440428bed065608fa151c27b00d5087e035837d043e0b5c0628027039217640ee421f80d6087c099827b17822ecc23e8085004e2f0c2ec832b16cd087e035843b06fa09ec10f801d00461eac3ba806519722ccc23e82a2843f01ac21d818104f60df410f81d70771087e049821e85630ac449b42db81360254599427b85a61822126c19517d508fe5b781d7815207220cac7ff17d1060604f836682cf102412a81b1082e186a049c6b90e9211f436883850e6101ae0498c0508d601ac58d8039177a04b6096845480d7024c6028be700d62e740ca8bbc80d7024c5fe837d16360ed401c846b180a2f9c1c98bbd013e04cc254806b08f611f45ec8c0f010a08c460640d3816a303a035c05500721aa425486c908f611f40358c0e8127034c5f28181172a2c4c1da869b0e8a1b8c13d846317d200843dd847f026200e415b85c30582059c0c2853b1686024c5da418181a62c4c010803917ca060420183e5176906060698b13076a008401c8be517c62ed4099824d16de06043078b42830304cc5f1837d16260ed40108039012612a423e8beb17d223dc17240d381a60f1420180a303020c7c07881d7038a0f9458c8b9b025e0bf20c0c0d3078a03c40c081d7878a03c40eb8b19162210442fd81e283af0f1407880a308060bf436281330e8633bc5eb8751073a21942ff89ca83030714236840300720f9423841098806038e05188690706103a069c10901a62fec58b81d1173200840c040d3863e034c58c841317362eec1da809f025e09342548b75090630240eb8bd7010a038c60541d780a211ba069c0d303ae008438683bd047e2c3a0ebc62303ae04cc05687bb047e0ed458341d7961e2e340c0c3b50f75034e18f818105b600841da80d3013e1eec5c9813307fe075a069c3b5171a2ecc23f825301a5060618f8781038a0144237818105b72c345878195813e25da0c0c3b50302027c09981d683030ed45c687bb012a1c02084c10917f62c5c07881d1007200841da813308c212a43548b7308f611f4364804f180201ac5ff8bd50bde10ca084c181032a188c0848b1916ea104c5dd83b50812095421b877b049a1d0c0cf87ce8213065416d8b0708da042458842db884e04cc5b382db1766150c5df4427876a0084311842710d212a4204847d16da2dec1ffc5fb086506060548181177611c45eb808504a6302c2ac8595016a1c5c60483d106c20ffc1cf447185a6170c6034181830204cc58783b505b62ecc12980b5178211f4069c0d3039a2efa0c0c37d0152013c00d801d03022c3c04f846d0fd62c444f4808504a61c741ab8b2088db090458e418186fa02a4027801b003a00e41da842708da12a423d847d043e068c16b813d0301087e5ee821f182511b61be846c884f06b4213847d0482304a213c3b5007212a404f82db84822efa035c2db00d6109a236c09f012a112c59d4461881210dc3a18c6109361c145ff40ad8e1a2c345b183b501590f0e19b80b518110d2605a8ba0846315ac2fd82e50c8a0204214834304620d2434885410a7e0f0a145c5950ade22b20ebc7bb121e12a2084c54316390046008800f0516075c08444538d5231541d1899d189910f626687f888730bfc30d4431892a1c4a1ebc40310ca1d3c62a83d7133a0d32216c56f0ca5108e17f87f30351104620184af099a2f740f183d70bfe0a22174c483058a0ba2205c3070c810fae0c88b7c847f102412a823e81db343c07643e18ade1fba1ddc03f00862d8a1dcc03f008a2db20cac03f00722c1a00fc01f03290eb604b8b42874302545a3438b9aee16da13bc409012209da1b9c47d119d0d9e04a8b3a869b094c6264341980a2f5c5dd8c09010a302c18e833716ea2e6c19fc0a918e10cde24183fc844f2d045a48b3708fa089a195c0450812095c28740ad8812026c056431f8072010c586431d88121eca18dc6010f7e1dfc17cc40906810b360228746859710244c342b9997e114a155cb4512c22c52151c0a7010a25e45a8885b0f4a0232144cc17060e2f02040c2cb010109666098423173d0936204809910d1087e2fa8432843b1dbc0718b6e840b165405482890cba) (ReplayFast.packedGroup 6 0xdfc03f842d17a202b44b08b43012e029a056c403078a000c58986c50e861d4429880f080ff2f8c054860100cb0ddc30583e309a60812001c06b0726000c1e2840300ca09bc056807f0bfa03c40bb82e301a6095407182690d5e2e4a071c06b003e01fa069c64916f101fe03280ad0776000c051806b0f0e01fc06980e308e62f6a071c60107ae0ebc0c840d38776028c3c3847316f101fe1dd80a30f0e100c03f825501a614bc34e82d50af20714175834302120bfc303861b0362056c5cf40d38146034c0fe81171825034e12a8403078a2e8c60b86a10e86341c07d80f080ff0eec3c38b6300fe1a7416a85790686181c5bc407f8f0e0e4c1e2826f080603240f68b7b0906265c22c807f16f102060d0819f0fd9019600180a308060f14035837f015a034c4b080810bfa039416680f105c60194071876a81cb034c00f808186fe25840518081059a038c072813c81c7038c1e2812481c70b340518b93166e0f5c1f484c30b8d02061bf896108060f140908081008604fc08280e30ee902060518080827f048405183c5027a0494040c40317462cdc5d083e9107a1d3c1e88080827b028c20184fb075e1e22072c023022e2d32069c0a3078a0dfc30080e501e20b8c09e87a700a2034a09ec3c501e20c7c1e0812f01b62e7a072c31f0146039401081171639039618f80e50c02028c1e2813d022e04945cf413d81460bf42198b1081cb0c7c1e2837f00a20484069810901ca049609780f081cb100c5868ba317421b1434287430e8a1d44316856f10ca18c426182c10f520fb2071c06d01e1034e00e8c6906f102b6035860100060f1407882e3085a036c5ed40a787d21132040c801073d01b634284d10815000e035800301a5007e2b7830080070204035801f0002000c011806d014e12ac45781c7024a161459b847b0382102412a8d110731029e300839300da038c000837f01ca095405680a7027a11ec24183ed098620240a1413d8c360c1c0a040a7803a04145e180a70ed2077c5ef40ad815a2e8a072c3930a162de2071c01d06f2071402d80d680db008400e85db0bb21e043868b210f4e0cdc05a8b1e803f01ac1bf80e30c02007c042859b09be22bc23d813d10762db200fc0e300d602041dd801f0c0204fc036840901ca064c0a08483028702d45e0414184aa10240c8850f176614bc5e040e5827e02b65c6831d069101b631183bb16c62d9c10e806d10022db200fc08101c60eec03586010c46039400f859b09be22bc23d80ad028604f630d82ff09fa0baa056c623161a2e345b180ad076a102412a861b033e1dea00fc0150776188c09f813d028a11ec1f684c30282102412a8193161e25e41da801f02b61dea0a2c6230c02050c20482550c3606440c9850f0512185c5d94143960e2d9c1da84ec81cb0eec3118601038e04fc0728605098604f40a0840904aa064c58783b50d8a21a43bd874902b61efc30d8bb305fe0cea0a0c623160e2d9c1da8143060e04bc03688690f5e16f209ecb0d171a2d8c204888f0c261b12072c13f0776181426180e5027a2dec2a68bc0827f2f0c5be854d1745038e035837f0152032c0358081016a038a090c0510c2d038e2ed80e3063e180405480e50242130c09e813f17822c7c5ee809f025e01b41da878110d2093c1fd8010827b18041bf8685066e04f44728bb2827b04bc18389830bcd0486054860481cb18045c68ba10c0a130c1b089571725038e18f860117462c845e183b5013e1cbc09784a917be120c0288617182d0206035837f0102000401080e3162e1ed44b080f116e6059c18381211805038e0118021003a01ac1bf833f039605dc0718cb9087604f44bc8585169e0c745a840e386f20ef45878b1f09560c74590408181c6020403587fd17fd038e040815100d610ec07182db039605dc09e80c901ca10b413483b90282094c22981450ffa096209ec1cb027a0b4c2e840e582ee18045be80e5057e0c62072c2d3095a0bac23d843881c70204035837f03ad0206040806b01a7036c5ff408182a201ac0e580d3010209a409e80c90c4603940718141028a2dec2a18258828b094c0bb8685063623045b381a106c105065d98b6d063a2f7209ec601010a166c26f88af06b62db423d818b0ee2186a072cbdf16fa150c60a40818c020154169859d02ee05ec0a0834f0101034e1bf844b06fe02a402785db0c02060404080d301ca051412982390e2e31541a682c113660bac38a813d0bed05165ed85c3056e06cc1fc8595059e07ac192830c81cb0bfc18381b3177d038e3f5860108661ae45888bb317ba1d243d883b5060e1a141cb83af0cb1034e3f5860106fe2f7c5908bc3098a0e740a28cef08be1cca040c60105a61674175871505520824186406b83a22f9c6028081173a01ac051897680d701ac0e88be7180a02045ce8bfd06fa25dc04d809516ee25845a5408183a230145f3806b01a6085c60281e304f62f6402280a30c6a038c04986ef07f610146078b77181a17ec0d182d7018a15ac04086450e2a0bfc2a88bbd115a03942668ce2842f16bc5de40d380d607446028be717fa10ec5a58023012a0a8c5ec804501a6078e0998bbc81a7024c06941d180d6087c0e88be51736078c051821717ae0ba46048253080615ac37e8717081a1c146034217878a010c2978c0909061d641c1838d0ade)))) (q (q (ReplayFast.packedGroup 6 0x3bc5bc40638006018c0698bf117ee2fcc5db807f17de101c37c8bf504821c2a03fc09906fa04145038b4517c2008c12a889f17f201fc5cb82d303ba1aaa03fc03b00fd034e04580638006018c5f88bf3162a07140698bb680ff04c403f844681a71d7c04c89e90e3a2f8412a8c6700ff0bfc0d98bf480c715ec03f80f100c630146048bfb038a034c5cd84210bca093c4e583691815034e4038be480c701fc07880590af604cc06e82d3084217942e1824f0442272c17d826b03ce12b423d8c4f0eba1d440318bfd08d6034a031c0990286096c0318be281bb01fc078809901ba2c6c5ce8c0f17fa11ac266815881bb03c402c857b02860424160858d0bfe272c0e280990c9a03720a1cc011122050a084c1c5040203765cc873d161901fe02c857b00fe0b4c0af84210bca08642e181d7049e220406e81d9025618fc1a584ad08f604246028bbb18122d245f28b19181604343428307105104261bc823d182609845de8b1b02123042130cbbf04b7227c60a423d976a2c4c5f681098066081a03fc07f177a2e746078c0508d6120413681cd181901fe02c85d500fe0de40848255047a2eec5cd8b49163204bc0e0803b021a1c9c354423d80b217541bc807f0af608f465e8116847b09542ea803b0f2204c426b877f07461f0417f81b3197a0a2432685c1169a08f45df87910ec6195c09887c1062209540c9874107360c0c263840115120b0c23242598bda2da2126c45b173d092e300823f86fe2612118c6010351089e18382550d0a2304469826b1a3501ee61f859100f508964568bc881df17d40774217860e085a111c04b01ed087e2ba837d04350016002800105721b4210ec1330dad085e24088c481ef17fc69d85dd0b1a0b1c12d408b811603da106c13104e5082623780171309081e04c84cf07a903360668304840b01644844201890209b20fec0030d7220e41d1875708d107b622d8bfe83d7026c4bb41e9990e11f41fd83aa83c7026c5f141e1820a1e320efc2210421075e2f6816a83631d243cc81b083a317a42c8854b0b5a1cac286832f0911072e098842e836300fc23e843f06621b420cec54b0b56092c0ce41a986fa15d42cc85668347102436241a1880a1be20cfc3b5165d0656202853083170084589418583762c4a0c0c4cb190632dc34c83cc81a730445bb80d31635059e34183da82bf01542ea413b81320e2a045c035027613e41128609077e25040ba808b123210ec14640b9857a1712033c463029e05340d5818501720e04033412581460eb2081c00317e501b6092810300d9049603685930249040e2ba85e50b2e1bc447c805108de34ec08185e90a6a144433e83290b590496028846f0bfe15bc08182070b1904860018be080f311f4618407788fa0fcc310406d80f20484078820300ee1bfc2bd8051181630145fd846f01420764604806d17c904863e4807780f201dc078820300a22fc46058167139623e45f2830708de0b4c60484a11736120c3ee8975052a261203bc0790f0201dc0b3407982421bfc0ca89cb01e2080c2bd863700a2064423781d9033e01e4092857b0fb21bac09983070316093c21081a903022d3c5d0817b02be1e6a0c0c13300da2e740c08b4a80f3048437f819500f1062e1ab82230d761f640c5419f9806305c5a883e9134e30542408241174506563e4812180a211bc0908261060a23e2090c05108de000c5fb8bb717e62fe45f084cf02422e5c16985c317e904960928be680f301e45fe41918142123a0c5cc010d0a2ff20c0c48102f70fa404b80d082cf000c5f8406d89a20c1c342806d113a0fec2dd824f0df626c42c186a482b7047c01280828293133c183809f1139040e2b7873a80ef15d4054841904c20e9c028810300ee08320a2c0371631050e39e8b1e8283028c1d0407b86f601ea072c0e50f4104fe5f485f511ee078209ec48107f9049609980590af611bc5f58be90bea163416082d310e612045ca4121860e080208bc62317462d8c5c688a3174104265f480c78bea03e203cc05908de01e46018be3180203c44e583070d0a088c100824f08422e6203cc05908de15ec34b84eb0d62105405485610df6163425a82d30c3e127c06383d30a3a01e41ef410580961fc2073c59302910396019803716d9038e12980370bbd034e26581ba81630d741b682c9056102b609980f0814f02c43aa407f89920f1c59d4073895e03c2035c56b0b1500463a486c48007000c03580110726142c6064011800601ac60685c307f2274c391400380d6000c008864917d100460018bed00fe2e54035801116de01cc5f5804317d206545f1809d022d01ce35084830d0a1d143168be9039a1882008c00300d62fb403f8b9500222f8c0538beb00860dfc03989611686025c1f4875908f607a45f44073800601fc5ca801117c601ac5f680a717d604840398be8814f1e5424186850e8a18b431082c1058a26cc17583e117a10046035800300fe2fb4008824c80e715ac322834305822f44035837f07262c4c11883b508f6121c26a8072802302a45ca84830d0a029c5e8862b058a093c467879719de16540738643084a0fec58980110bb1029e300837f11c901fe0018bed00d60e4c0e58beb01921a1403f8b6f081210b45e8826904ae0be419589330efa11ec67783ed086e0e0c49483cf04dd01fe0018bed00d6) (q (ReplayFast.packedGroup 6 0x29c60a84cb013a003c2c885e9019a01f41fd83cd00f61d5a03ec5e90b2215b4122402b814e0f14056856d182a027401e802b01e202d402b8b9f00fa303205ac4cb016900ae01583c5015a027401e80f1017e030c0e8823b17d216bc38740c38ada132c02b80b58b5e060a053cbff003e2fd45f4809b026e303412b8c15016a304c44f8bbe80e704cc09d401f8022003c00f807317ae030c0428bfb014e000a061cbd70006030c0648c0b080a0f145dd89cb032a04bc328874f173611ec6318c5508f21b141d982751631032660583c51776272c0ca87c70e9e318c1c38478818702345fd40a7846a2f92039c01f001e01cc05380c317ba11f432884cd1765030e1e285c305ae03c421e8b92814f01cc00f8003001e02345ea408b8ad222b2039c01f0116029c20283c500e602be2a18bea814f004400f808b014e000c00f868b09261a2c328847b0851029e05383c5015a10141e2803f015e030a053c3c5015a000c2b885ef080a0f1401f8645014e272c3fc8cc905da2e8a061c0a7182d02be4e58662814f027420280a68117007c001808b012230045f185f50f7e06c2048c003011b15a41be85991159022e00f80030f46150c5f1401f803e01560078bda803f007c042800f17b6000c5f4823517fd007e00f80b5001e004400f8c07000615c401f80c317fe1014172401f801e007c00185990022033402a8c13000617a460381b100f71aec5ed8be9169a094445f83b119cd018e048803f0d8a0434076401f982600445ff8c070fea3052008c035003e00445f040558bd20fdc0ce8626803f004400f85f317d1007e11f8002802b26140014011806a003c125800317a6000c01a854317e9003e007805516ea00d40258b70801f003c02a8011002a2fc403d8062802b0154008801f085a005200fc055003e003c031801117e201ee1bd857301b9007e008803517c20044007803504962edc0e0801f006a2edc0bb8bf317ee2fe4064822680d3036c5fa401180060154008806917360b6416981e50562301a034c0030aea194c12640118022012e1258002802301545f2800f00aa302424180030aea026c5dd8011038a1f8c025810501ee2fec4e58650802304bc01f84a904da0ed416086091631003e02a800f16ea00d45b886810005003e0d68055001e004400acb9b006a2e5a008c00f00aa004400a80350a5e07145f082d500aa003c00a82eb05fe00d45f9803b013609541d18059825e2eda00ac5fb0aee2fc2008c00f00aa00445f2803517c1004614c800f00aa004401a823117f22edc2978bef038a065a008c29905aa18545f88c0b177604dc03d82151105003e16a81ad0bf60154001803f00b22e6c5ca846f0a5e0a7c118809b002a003c3868b0d05fe2e641da840500221b2c35d840d046e093c11d820b042601a4085810d166e03641f3811080b3000c02a805900ff092c5f24059807e0b542bc8055013601641e28119025e01fc175852f05fe07140fe407f80060e4c0454059800603f400181ed17f5015602a807f000611bc02c844317e9022e16a85fb0e2a0a7c14c81ad0af229041868633137a097c25b820b093a14942c0407f8bf6082202ac44f00c601fc5bd805516c6022c5b780af089e018c38d8b70811701fc5bd844f00c62d9c02a8b6309022df4267808d0eb6318c3c7808b0086330419881ae811701fc5be844f00c601545b18b7b01162dba02ac57500aa0b4c2c685f516f102be021813111d6024c5bc80a30bea06a45b9408b8b6a14545b980a316e21204098842b01a206040ae407f889e018c2ba807f015e0e4c5e0808b174212846a481c1019e34ec0e987d30435033e60b8291060e2faa045c57500aa022a057c57517ee0dec02c8137180204640578ba10436133402c87d90dd62fac144886c815f15d4045c2d905a6083c1588c1280ff113c084806300fe022c2ba811908fa02bc2f281a1173102be2ba8119013200fc1c9844f1396034c33c82d30c120712045c131007e23ac04981cb03c501fe227810900c615d408c808b00fe071413d85af173101fe227810901de018c2ba81190266022c4e580af00fe01540678be3030a2f8203fc07f172d033e2ba8119013204cc02a82d905a60844107824f04420ac40c780e9055e0a5c17f83a300662c72057c44f011618241698941172d022e08480f10266026407782031396018c2ba8151007612040e0864d189e1d6c3ae8cd50dbe1bbc0b4816510da069416082c30626022c02c81d51106093c07d80eb07f602bc0108205019e14f446f85c309d103be03185750212088c07881330aea17940778b99172e2c3438684cd0cbd03be07885970aea14a424080ee8213018c084811702b2050c025857502be008c0828b37031a0b4c0ef415f88fa00fc0af820704f62e320afc27b1745050e0af847d039a050a0afc37902be1c320e6c09b08fa00fc0e68207171a0b4c16c81e505622efa0e6cbc3164204cc3c14159822e04240ac847d007e07ac5da81e1040e2fb20acc117021211f40f58143838a08f208bc063026e16641be8575115a2fd2084c21f00c503be0e2826d039a2fd206ec2e7180d034e5cb8ba30fea2e62045cbb717c2085c5fc407f9732197c58640638006018c5b88b7516ee01fc5b980590af62d9c09980a10fb22de42d786b9016e022c1208b6f09ea045a03fc00316e2) (ReplayFast.packedGroup 6 0x30e00680f081830fec0b340ad83d203c2055c34507e9025e322856b0be2122c3458339089218cc23d821306a9013e02787b680fb029436e4079888a01f2039c079011e0ab4039408f86160b3c69c407d805a02b41d28153049216544b28129025501ee1c887ad08a101e6153822880e703a40b181b880cf16544b9405b92d62d5a01ec3e9101900c620c81f08037205426586b9071213c2006c1610019005621d84310c96125409a88a4801b01f4017801b0d2e003415980148037264c006801b005e017c3e885b9042630d40cf8bad06a6311200dc00d056601f4017804d002b005402f807b17090056006802f00be30b2006c07d002a00bc34b8137001a00bc02f82b3017a006c03d8b8b16ca2e1c09e84b11711006e017805f185e2e9c05e802f00be30cc3e885b9042605c4618400d805e1a5c09b805f05660df405e827100ae01e406b801b011e0034061807b17162e1c5c4814916d50036017805f056602f45958b811866156c5e483a916ae04cc03986a9001a043436486cd00cd0056018807d00b600f4017805f06fa02a46388ba9017a30ec2dc8c39027a005461b403180fa0df4017805b0152006c018803d00be0acc3e881f5042608ec1be802f015231c42ca80ad002a025c098847f12e2336c05581fb16b9025e59c8233175d016e4c9803d056601f41be802f03ee025c02d801b011e032402f80c0819300bc159805f00f625dc5b24097807a025c017805f0566030603d8b82812f00f4138802f00be0acc05e807b03ea2e2c5858b89047613dc3a18c61022a2daa01ec02f00be01f401e8c29005e17641be80a918e216e4017805f165630c45d382df020d00f603e8993007901e6159802f012e07d201ec02f00be30a401781f700f2016c06b803d00be25dc5d34079805e017c1388079185200bc02f8b810b3209c4017805f06fa2cac6188569004206c410e822480f300bc02f8c29005e017c6178b81005e017c16f8079024d025e1be80c10391005600a88ee80fb00bc02f809700f9031e022803a812f0acc3ed408d8492031c3ed407d812e01f40468b5b005e0acc0fa823b07d203245e6830709a20eda064c0bd188d023661e807d805e0acc0f982130b7202f4064807d011a2d845af80d31671023603e80970192028c01782b303ea08ec05e80cd16c22c1401b8021019e2cfa03ec097019200bc15981f5047607cc10983e9011a036c265807d076e1d3c17f830718aa0a5c16087e11721036e01180a3005e0acc0fa823b03e6084c2dc80bd00f631245d8813109461a9c0c3408d81920fa404b802f056607d411d80cd01b6132c1db82ff0a72023206dc3e9004602f4598803709e62f3a064cb59012e00bc15981f3042616e4011809501b631045d580410191036e04b80cd01b60254011802f056607d411d8b2d006e033c22e40db817a310a04bcc2d005e0acc0f982130b7202f46158097186630c40698ba6812f30ac0668b57012e036c26589a30eae2cac05a81331791036e05e8c3281a70ad410640cf826606d2066c2b3015d032638384d6818f16442f4872a815b02b440888dd01ea0e92061c25112d1018e204806280f707cc03d81f4817b00bc32740b5806e1262056c155015902be0c6802f03ea1f6c12381bc815b23741d289110c4d02ae04a80231301005600a802f04c609740b182ba814f0dac29589a0813b15c46ba816f0bad026614d8a030539023614b82cf02c502260c884dd08b901f62658c9280f708ec10986bc807b00f412c406d8b26232a02ac04702b501361be833e807b02640b5401f80222f5a00ac22b01790046036800e800f007c008800716ea0dfc2f98035002a2dc2015c5991989001e008800700562dc4001801f0b2e003c2f482830882232c23a847709c20d440cc836a807716bc09640078022007c0158b710006001c0468b72800f00445be801f00562dc400184cb0b2200ec5bd847d000e0fec1ed81f10ad222b429385210fb900ee008802b16e22dbc051801f12ee173c5b1402b8022039c008801f0056031c5b9402b8022007c5be84cb00222dbc0078b6d0366170c17f82c100f62ddc1298189081a0fec38b831718aa03940ff401f96f200460078011003e2f5c603854317c9007e01d801f001e00ac05b8bd2807700ac0078bdf003e2f4c02a807d17aa00f4015800f17a2007c5e9813717b2095404d81b301560bfc1d1803b009a2e4a01ec02b001e00f203ecbdf09962f441bd85f503660bfc3f6826517b101560158054809b04dc5ec833317ba227c5d9403d82662eca015c01f007a00ac2a18be0807b02dc015803d0a8604fa01ec03d0056013403e83c50b5e03c203ec09d0a321c740d985c305fe0b04673811c809b04c40918333015e150c5f38bed099614da01ec37b005619dc09b802b007a003c03e8c0317c609440788307009a177a03ec02b001e01f4026c01d0ae606cc2e182b7067a0c341b28325029e051c23a8477065a013416e81751ad5013619984bd009a125c3f4407d826e03c401e812c80f715cc1bd82e68057007c5fa80b7003e2fd401e80a717d215b460a84cb00f61a540158b4d013a02b4044807d0bf609f464189a2811315b41bd899501120de40e8823b0e1d02b62b68057054a0de40c1407b97d2029c60a84cb026201ec5cf833300fb30342848c1280f704c45cf83330056))) (q (q (ReplayFast.packedGroup 6 0x384466823b16a6008c05d810b0106021c1d9803d008606345d24015802a2ca401288cd16a5009600a8b2900c6306c1f48703038500560318407183609540518015183a0ed417e877b01022f1a00ac063004200d4610873d178d00260048161184100260178c27002a006c265800900c6306c2dc8c250bc630744b28b53178e268c18387530c3a06fa00ac00900c6306c1be80a9005e31c45d280cb09762ca460e8021076a1eec04f8bc6800b00541be8c1b009e01345a98029012a2ca42ca8973183a00e4002401581520df40988ba5005e31c2004c0150012308400ec133178d002601a8c1d081200540048c271836009424d87210e2e309463183d103460e541658b2907661784116806a802b306c12a809b01be309c00e8c21006a307401f8409004a0e8c24d87210042008c38b8c2516522d4c66a8015178e03ec5d2402585fe0cd200ecc1b184e007400d84cb0a121fb461282ff0b610076613801d1652306c03c8b530046038411d802b007e03cc60e401d983600cc0108447060e2f1a00dcbd500330b8460f400b92c22334005401780062f4a005c00b00020dfc5f2800b00020df42af811906f604cc00b80a117c20484022801b000a2faa00bc00b00020df45f1400b800e019417f837d0abe04641bf805d002e0064012806706be0db4037813300da0a3c038805500d209fc12e800b00fa06341f381ab05ba007460f80a1099a069c1e5407186da0d7c08f80170032009428b828102ae12940c680ff001614b41b183f1029901b603280670aca0a6c117836d06be01540368101031a1b4a037c37f003d01b6012813900f901a608f8017003205b436940678aca019c14d806905e20bbc02a4069867a009425380e9064601f2033c11f002e0064190806707ba1f94074406785ee0bd402a406586fe007c1bf805d00ce1bb41be855f02320194050837b12ee2f4a033c37d0abe04640328565053e0b041bf805d06f603145e98bdd000612bc060807680cb0df41bf8bd500bb157c02e406380c60b84003406396f200342ab8b7e80c315a428f84e50a4205ca02ec06f00210166028858880970954031404980222f42002c005012501060068be0800b0e1c1c780048063100c1da80390f7100ae04d8710802b06340248015092a10c426d817c803b19142b585ef0156099c142851706b1006e2fd8001001a00745f1837d0035007600e8001001a001c01585710bf62f84018856300821a2c5f48645085218cc23d82c10bd20272020c00d000e258408f805d078a113c06f85b517da080c26580c8806300345f08b1300621a2c0c583b517d2025c2148b9508f613bc5da4031801a2c4c5f684cb076a1b545f485cf172900ae0068be116860494022802b17da132c0a5402b824a2d0c345814b098618ec5f4401d8002003403f401b80562f8a000c01b00020034033800680030034003801b003a00c431b800d028201642e181b305820bfc0008bfd04a608e438b8c5503fe07e401b804104262c5c2ae8b988003016400681b305fe170c160800104a6103438b871d18aa320c0ff81f9006e0104109804b07d216a4078404b9602157459b400180b217d400682b7000206cc17f8141000e014c5a5804b07d2132c030874d0ea615b439b8cb50c3a0c5403d4059801a2ffc0068c0d016e00340a08b4d182a0fa403087570d761564078404b801a02dc6084001801a00040118b4b098a03c2018c01b0e360034003841f0d6a0dec4ca83db0a4e07c200ec00d000e006c01a8bfb003a3014129863716920fa460385c303660b0417f840d00e21c5c1fd8c55062e05140ff401d803600342b9803506f6037200dc00d006201645f8801b06fa012c00380a917ea17d401581b30196040c17f8b1501c62eda00dc00d17de006c5fa806500d2023c058828302fe118c48d83e7003901a60068b9700822fbc5fa801b0bfe001c0fb85c3056e06cc078833d098a040c33d80cf086901960068bef17ea006c5a283e90506118c00ec74b176d006e006801b02662eda00dc00d003a2e5c5fc8bf500ca2d1400d8037162a170c0d9818d059e02e4186401b801a006a032c00d17ea132c05189a302961d4c01b82b7196a2c544a685231ad1007600680410262006e5fa80a317f2132c0a58b450036001c052801d0042170c0d98b15067a0bfc08f80d5036e0c3202cc00d00621804003806d00b201a4054806480b3003402c8b9680db0034018837f0096001c03483c501522edc04f806d006e032c58a4069801a01a2036c00d17de18041bf84330056040a025c0070042008c15540278b8601b439183f9004e274a018c00d00960214001898d000e106405985fb07b61484018406d83660adc03a847309c6053a025c00d000e000c2c8804b0bea029c04585e90026170c15b81b309820cf406680ad050619ec2ee844100da0bcc0bf86c3033502b6006800304962fec60085690b2201140568c02819b06cc15b83d911b2034c12e811a814f17d400680030b22170c15b81b305820bfc19e80cd049e035c141867b0bba11dc306830906d6029c1a3819a81af003400185c3058206cc17f80cd049e0c1415b85f5000609e400984c101a717a41b589a1097e043c1b8404b801a012c5ff40cf8bba0f64168841c8097012c0068c07018e03c2025c00d0095033662f840c81931f1408985e90fbd) (ReplayFast.packedGroup 5 0x4e017801317d217d44c2812101f2003a011c003185a000c5f2800d0b42306200cc0030046004400c8bd28047155c00682e1183900660008040801700b4005830f004a002c015802c8017000c012801117a6000c012801117ba000c0088025005a002c011801b003203c4001847d00220d9c4d3402d800600940168011162100b60128059005100660018025003200d459340198006006400f802b923a0012012c023000200340188be0804700b40118025000600440488004804b0094014c02f0029008e00180a906fa008c0158b248047000c2ec8029004500b61ba8001001a2c4a015c02b00210066001830f0021005602f8004801f000c01e8015183200340074015807a005400c8be2802b005401e8033005a00dc0068120806f003405f818b025a00dc5894015802a00f600180358aae0042019c0c3178900b60168015000600b42ab8048805b00340788033011200b4001800d0ad22f940038be117c62d0c0998053083e1f6405a897a8067003401880070c6e2f82018c00d01e200b600780c717c5003e5f28003801e092c0b080028043071443a400f801e003401a800117c1003e0108161001e00b2010c161004100b601a8bf4805701446654027800e02cc0014025805e1e0200ec36506420c9c46c80988033003400c400f8366170c149801106fe007401381ef001d008e0088bd2804300d45e9401d80a2003a00ac00505c22f42004cc83196e115a002c015184200740118c1d004a309c010801518422f6c002817b08fa16e46124005804a2f6c00280091845008e012802117b60014611802307d20022011c025184e00ac6128015184200842658c1b01460014611856917b6034423d848105661ad45d288f300c6015c057802303762ca2015c37b000a26546114025817a2f6a010c021184e0014611801b06fa15f2010c0051846006c09b8c1d06fa1afc00a8c210ad22f6c60d8cf5184a009459480290bb2018c01f8020804b005461080051846006c09b8c1d06fa1afc2b48cf5184a306c01c802183d22f1a00ac0050496308a004c08d16a500165ed8bc7002a006c03c8b530046008460e80091836001403184090096064c59480731749001600480150036166c1be8907184a02a40128ba5038e001461040259836005400d807916a6025401180090b360df44838c25004230744bb812f054230841fd81ce802b306c0518025165200540188c1d004302dc0044015804a2ca4010801507ce0fa45a9802d014a054c12480d90426042c25d8c1d08060ed401c86c70d89009600a802507ce0fa44338b52804b03cc60e8403002a011c0148c1b01460f243a686cd045a)) (q (ReplayFast.packedGroup 3 0x4c0078003003e00445d98133013e001c26680050bea06cc2e182ff067a002c5ec801700a615b405b800917be0c343d781bf003a0ccc5ee400b856e17d42b48591002a090c00c84c1007600e4066800a802b15a41bd82e70009004e00d80030b2a0df4003801112e6001400c8017004e0e9c33b85e90006140403040018002003e0078015001e1684010800f001a00ac01280190026008c5958005076a076c20d8871049201445d3805b0f750086007800d00560082007cbe9004a04842fa898d001d00ae00180250032004c4c98049000e17640184025802600940bc8025002b00340098014804b004c0038697001d) (ReplayFast.packedGroup 0 0x2155c000800d0051000600180110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25970 : (runProg 6 (evenMask 217) (s25970,get4 s25970 0) p25970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h74 h77 h85 h89 h98 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z6074,Z967,Z967⟩,⟨Z1987,(R Z7544 u18 18),Z1987,Z1987⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z187,Z5112,Z187,Z187⟩,⟨(R u96 Z1232 96),(R (R Z6390 u18 18) u58 58),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2205,Z3207⟩,⟨⟨Z348,Z5464,Z348,Z348⟩,⟨Z1476,(R Z6717 u18 18),Z1476,Z1476⟩,(R u112 Z2376 112),Z3465⟩,⟨⟨(R Z562 u73 73),Z5749,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u34 Z1723 34),(R (R Z7115 u58 58) u85 85),(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u116 Z2672 116),Z3826⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4848,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u116 Z1022 116),Z6134,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2024,(R Z7615 u58 58),Z2024,Z2024⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u1 Z212 1),Z5184,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u25 25),(R Z6440 u58 58),(R (R (R Z1328 u10 10) u18 18) u25 25),(R (R (R Z1328 u10 10) u18 18) u25 25)⟩,Z2239,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z391,Z5549,Z391,Z391⟩,⟨(R u96 Z1546 96),(R Z6805 u18 18),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2430 112),Z3528⟩,⟨⟨Z631,Z5836,Z631,Z631⟩,⟨Z1800,(R Z7318 u18 18),Z1800,Z1800⟩,(R u118 Z2770 118),Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4910,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1121 u18 18) u54 54),Z6280,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2064 112),(R Z7815 u58 58),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3077 u52 52)⟩,⟨⟨Z281,Z5234,Z281,Z281⟩,⟨Z1360,(R Z6492 u85 85),Z1360,Z1360⟩,(R u112 Z2287 112),Z3335⟩,⟨⟨(R u74 Z501 74),Z5580,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1601 96),(R Z6946 u18 18),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2474 112),Z3644⟩,⟨⟨Z735,Z5956,Z735,Z735⟩,⟨(R u116 Z1863 116),(R (R Z7409 u18 18) u77 77),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2809 u51 51) u53 53),Z3881⟩⟩,⟨⟨⟨Z159,Z5068,Z159,Z159⟩,⟨Z1193,(R (R Z6338 u58 58) u77 77),Z1193,Z1193⟩,(R Z2135 u73 73),Z3146⟩,⟨⟨Z308,Z5298,Z308,Z308⟩,⟨(R u32 Z1420 32),Z6624,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2342,Z3425⟩,⟨⟨Z531,Z5706,Z531,Z531⟩,⟨(R u96 Z1646 96),(R Z7035 u58 58),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2515 113),Z3704⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6016,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1920,(R (R Z7503 u18 18) u85 85),Z1920,Z1920⟩,Z2840,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z983 u81 81),(R Z6090 u58 58),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1996,(R Z7550 u18 18),Z1996,Z1996⟩,Z2991⟩,⟨⟨Z191,Z5139,Z191,Z191⟩,⟨(R u96 Z1244 96),(R Z6397 u18 18),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2219,Z3235⟩,⟨⟨Z352,Z5508,Z352,Z352⟩,⟨(R u89 Z1499 89),(R Z6736 u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2386 112),Z3505⟩,⟨⟨Z590,Z5787,Z590,Z590⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z7170 u58 58),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,(R u116 (R Z2676 u114 114) 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z6142,Z1029,Z1029⟩,⟨Z2028,(R (R Z7657 u58 58) u85 85),Z2028,Z2028⟩,Z3035⟩,⟨⟨(R u65 Z233 65),Z5191,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6448,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,(R u48 Z2254 48),Z3319⟩,⟨⟨Z403,Z5558,Z403,Z403⟩,⟨(R u96 Z1556 96),(R Z6815 u58 58),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2434 112),Z3613⟩,⟨⟨Z644,Z5853,Z644,Z644⟩,⟨Z1812,(R Z7367 u58 58),Z1812,Z1812⟩,(R u118 Z2780 118),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4932,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 Z1140 118),(R (R Z6294 u18 18) u77 77),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2073 112),(R Z7852 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3101⟩,⟨⟨Z286,Z5262,Z286,Z286⟩,⟨(R u89 Z1389 89),Z6586,(R u89 Z1389 89),(R u89 Z1389 89)⟩,Z2311,Z3352⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5585,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1605 96),(R Z6952 u18 18),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2478 112),Z3651⟩,⟨⟨Z741,(R Z5970 u77 77),Z741,Z741⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7431 u58 58) u77 77) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2816,Z4148⟩⟩,⟨⟨⟨Z164,Z5072,Z164,Z164⟩,⟨(R Z1197 u85 85),(R Z6346 u77 77),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2159 u10 10) u58 58),Z3153⟩,⟨⟨Z320,Z5306,Z320,Z320⟩,⟨(R u32 Z1431 32),(R Z6644 u58 58),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2346 u77 77),Z3434⟩,⟨⟨Z538,Z5723,Z538,Z538⟩,⟨(R u96 Z1650 96),(R (R Z7070 u77 77) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 (R u113 Z2602 113) 116),Z3759⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6024,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1931 34),(R (R (R Z7509 u18 18) u58 58) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u118 (R u116 Z2867 116) 118),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4815,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u81 81),(R Z6110 u77 77),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2010,(R Z7563 u18 18),Z2010,Z2010⟩,(R Z2997 u114 114)⟩,⟨⟨(R u1 Z195 1),Z5145,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1284 89),(R Z6404 u85 85),(R u89 Z1284 89),(R u89 Z1284 89)⟩,Z2229,Z3261⟩,⟨⟨Z357,Z5530,Z357,Z357⟩,⟨(R u32 Z1521 32),(R Z6793 u18 18),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2390 112),Z3512⟩,⟨⟨(R u74 Z595 74),Z5810,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z7304 u58 58) u77 77),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u118 (R u113 Z2708 113) 118),Z3853⟩⟩,⟨⟨⟨Z88,Z4868,Z88,Z88⟩,⟨Z1036,(R Z6160 u58 58),Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R (R Z7685 u58 58) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3046⟩,⟨⟨Z261,Z5213,Z261,Z261⟩,⟨(R u89 Z1340 89),(R Z6464 u85 85),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2261 48),Z3323⟩,⟨⟨(R u1 Z421 1),Z5564,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1575 32),(R Z6882 u58 58),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2457 48),Z3618⟩,⟨⟨(R Z694 u10 10),Z5865,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1817,(R Z7396 u58 58),Z1817,Z1817⟩,(R u118 (R Z2785 u114 114) 118),Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5053,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R (R Z6304 u77 77) u85 85),Z1160,Z1160⟩,(R (R Z2104 u33 33) u57 57),Z3115⟩,⟨⟨Z292,Z5266,Z292,Z292⟩,⟨(R u89 Z1399 89),Z6594,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2315,Z3385⟩,⟨⟨Z512,Z5642,Z512,Z512⟩,⟨(R u32 Z1628 32),(R Z6958 u18 18),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2482 112),Z3665⟩,⟨⟨Z749,Z5978,Z749,Z749⟩,⟨Z1901,(R (R Z7489 u18 18) u85 85),Z1901,Z1901⟩,Z2829,Z4224⟩⟩,⟨⟨⟨Z175,Z5092,Z175,Z175⟩,⟨(R u32 Z1209 32),(R (R Z6354 u18 18) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u74 Z2169 74),(R (R Z3179 u54 54) u58 58)⟩,⟨⟨Z328,Z5362,Z328,Z328⟩,⟨(R u96 Z1445 96),Z6696,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2352 48),Z3446⟩,⟨⟨Z546,Z5731,Z546,Z546⟩,⟨(R u96 Z1654 96),(R Z7086 u18 18),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2612 113),Z3763⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6042 u77 77),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1954,(R Z7532 u18 18),Z1954,Z1954⟩,(R u113 Z2924 113),Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1015 u18 18) u52 52),Z6118,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z2019,(R Z7571 u85 85),Z2019,Z2019⟩,Z3006⟩,⟨⟨(R u1 Z205 1),Z5160,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6420,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,Z2235,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z377,Z5538,Z377,Z377⟩,⟨(R u32 Z1532 32),(R Z6799 u18 18),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2410 48),Z3521⟩,⟨⟨Z622,Z5830,Z622,Z622⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7312 u18 18),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2719 113),Z3857⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4900,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1068 u17 17) u53 53),(R Z6236 u77 77),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u48 Z2048 48),(R Z7794 u58 58),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3050⟩,⟨⟨Z269,Z5227,Z269,Z269⟩,⟨(R u74 Z1347 74),(R (R Z6482 u58 58) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2275 112),Z3327⟩,⟨⟨(R u74 Z497 74),Z5576,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1580 32),(R Z6929 u58 58),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2469 48),Z3633⟩,⟨⟨(R u74 Z715 74),Z5872,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u116 Z1850 116),(R (R Z7403 u18 18) u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2796,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5058,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R Z6320 u77 77),Z1180,Z1180⟩,Z2110,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z296,Z5280,Z296,Z296⟩,⟨Z1403,Z6614,Z1403,Z1403⟩,Z2332,Z3395⟩,⟨⟨Z522,Z5671,Z522,Z522⟩,⟨(R u32 Z1642 32),(R Z7013 u58 58),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2487 112),Z3672⟩,⟨⟨(R Z774 u77 77),Z5994,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1912,(R Z7497 u18 18),Z1912,Z1912⟩,Z2836,Z4536⟩⟩,⟨⟨⟨Z180,Z5106,Z180,Z180⟩,⟨(R u32 Z1218 32),(R Z6370 u18 18),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2183 u98 98),(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z340,Z5417,Z340,Z340⟩,⟨(R u96 Z1452 96),(R Z6704 u58 58),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2362 48),Z3455⟩,⟨⟨Z558,Z5744,Z558,Z558⟩,⟨(R u96 Z1658 96),(R (R Z7092 u18 18) u58 58),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2616 113),Z3822⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6054 u85 85),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1972 u98 98),(R Z7538 u18 18),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u113 Z2933 113),Z4770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4777,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,Z6076,Z968,Z968⟩,⟨Z1989,(R Z7545 u18 18),Z1989,Z1989⟩,Z2984⟩,⟨⟨Z188,Z5114,Z188,Z188⟩,⟨(R u96 Z1235 96),(R (R Z6392 u18 18) u58 58),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2209,Z3211⟩,⟨⟨Z349,Z5501,Z349,Z349⟩,⟨Z1480,(R Z6719 u85 85),Z1480,Z1480⟩,(R u112 Z2377 112),Z3500⟩,⟨⟨(R Z564 u73 73),Z5767,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z7142 u58 58),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,(R u116 Z2673 116),Z3827⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4853,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1023,Z6136,Z1023,Z1023⟩,⟨Z2025,(R Z7627 u58 58),Z2025,Z2025⟩,Z3026⟩,⟨⟨(R u1 Z213 1),Z5185,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1330 u10 10) u25 25) u58 58),Z6442,(R (R (R Z1330 u10 10) u25 25) u58 58),(R (R (R Z1330 u10 10) u25 25) u58 58)⟩,Z2240,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z392,Z5550,Z392,Z392⟩,⟨(R u96 Z1547 96),(R Z6806 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2431 112),Z3531⟩,⟨⟨Z634,Z5837,Z634,Z634⟩,⟨Z1808,(R Z7319 u18 18),Z1808,Z1808⟩,(R u118 Z2774 118),Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4916,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u118 Z1134 118),(R Z6282 u58 58),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2065 112),(R Z7816 u58 58),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨Z282,Z5236,Z282,Z282⟩,⟨Z1370,Z6570,Z1370,Z1370⟩,Z2295,Z3337⟩,⟨⟨(R u74 Z504 74),Z5581,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1602 96),(R (R Z6947 u18 18) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2475 112),Z3645⟩,⟨⟨Z736,Z5958,Z736,Z736⟩,⟨(R Z1866 u98 98),(R (R Z7410 u18 18) u77 77),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R Z2810 u51 51) u53 53),Z3885⟩⟩,⟨⟨⟨Z160,Z5069,Z160,Z160⟩,⟨Z1194,(R (R Z6340 u58 58) u77 77),Z1194,Z1194⟩,Z2136,Z3147⟩,⟨⟨Z309,Z5303,Z309,Z309⟩,⟨(R u32 Z1425 32),Z6628,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2343 u77 77),Z3427⟩,⟨⟨Z532,Z5707,Z532,Z532⟩,⟨(R u96 Z1647 96),(R Z7054 u18 18),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2516 113),Z3706⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6018 u58 58),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1922,(R (R Z7504 u18 18) u85 85),Z1922,Z1922⟩,(R (R Z2861 u52 52) u54 54),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z984 u81 81),(R Z6092 u58 58),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2004,(R Z7551 u18 18),Z2004,Z2004⟩,(R Z2993 u114 114)⟩,⟨⟨Z192,Z5142,Z192,Z192⟩,⟨(R u96 Z1245 96),(R Z6398 u18 18),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2225,Z3248⟩,⟨⟨Z353,Z5520,Z353,Z353⟩,⟨(R u89 Z1505 89),(R Z6745 u58 58),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2387 112),Z3506⟩,⟨⟨(R Z591 u10 10),Z5788,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u34 Z1730 34),(R Z7171 u58 58),(R u34 Z1730 34),(R u34 Z1730 34)⟩,(R u116 (R Z2677 u114 114) 116),Z3831⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4859,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1030 116),Z6154,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2029,(R (R Z7664 u58 58) u85 85),Z2029,Z2029⟩,Z3037⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5192,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u89 Z1337 89),(R Z6458 u85 85),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2255 48),Z3320⟩,⟨⟨Z404,Z5560,Z404,Z404⟩,⟨(R u96 Z1558 96),(R (R Z6826 u58 58) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2435 112),Z3615⟩,⟨⟨Z671,Z5859,Z671,Z671⟩,⟨Z1813,(R Z7374 u58 58),Z1813,Z1813⟩,(R u118 (R Z2781 u114 114) 118),Z3869⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4960,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1141 118),(R Z6298 u77 77),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2074 112),Z3105⟩,⟨⟨Z287,Z5263,Z287,Z287⟩,⟨(R u89 Z1390 89),Z6588,(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2312,Z3359⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5586,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1606 96),(R Z6955 u18 18),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2479 112),Z3658⟩,⟨⟨Z744,(R Z5972 u77 77),Z744,Z744⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7465 u58 58) u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2817,Z4160⟩⟩,⟨⟨⟨Z165,Z5077,Z165,Z165⟩,⟨(R Z1198 u85 85),(R Z6348 u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2165,Z3156⟩,⟨⟨Z321,Z5309,Z321,Z321⟩,⟨(R u32 Z1432 32),Z6646,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2347 u77 77),Z3436⟩,⟨⟨Z543,Z5724,Z543,Z543⟩,⟨(R u96 Z1651 96),(R (R Z7079 u58 58) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u116 (R u113 Z2603 113) 116),Z3760⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6026,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u34 Z1937 34),(R (R Z7510 u18 18) u85 85),(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u116 Z2873 116),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z6112 u77 77),Z989,Z989⟩,⟨Z2015,(R (R Z7564 u18 18) u58 58),Z2015,Z2015⟩,(R Z2998 u114 114)⟩,⟨⟨(R u1 Z199 1),Z5146,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 Z1287 89),Z6414,(R u89 Z1287 89),(R u89 Z1287 89)⟩,Z2230,Z3262⟩,⟨⟨Z359,Z5534,Z359,Z359⟩,⟨(R u32 Z1522 32),(R (R Z6794 u18 18) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2404 48),Z3514⟩,⟨⟨Z616,Z5813,Z616,Z616⟩,⟨Z1765,(R Z7307 u18 18),Z1765,Z1765⟩,(R u118 (R u113 Z2712 113) 118),Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4870,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,Z6162,Z1044,Z1044⟩,⟨(R u48 Z2044 48),(R (R Z7686 u58 58) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3047⟩,⟨⟨Z262,Z5217,Z262,Z262⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z6466 u85 85),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,(R u112 Z2269 112),Z3324⟩,⟨⟨(R u1 Z424 1),Z5565,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1576 32),(R Z6887 u18 18),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2461 48),Z3619⟩,⟨⟨Z695,Z5867,Z695,Z695⟩,⟨Z1818,(R (R Z7398 u18 18) u77 77),Z1818,Z1818⟩,(R u118 (R Z2786 u114 114) 118),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5055,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,(R Z6314 u77 77),Z1161,Z1161⟩,(R (R Z2107 u33 33) u57 57),Z3121⟩,⟨⟨Z293,Z5267,Z293,Z293⟩,⟨(R u89 Z1400 89),Z6596,(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2326,Z3388⟩,⟨⟨Z518,Z5649,Z518,Z518⟩,⟨(R u32 Z1629 32),(R Z6968 u58 58),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2483 112),Z3666⟩,⟨⟨(R Z771 u77 77),Z5980,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1905,(R Z7492 u18 18),Z1905,Z1905⟩,Z2832,Z4232⟩⟩,⟨⟨⟨Z176,Z5097,Z176,Z176⟩,⟨(R u32 Z1212 32),(R (R Z6356 u18 18) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u74 Z2172 74),(R (R Z3180 u54 54) u58 58)⟩,⟨⟨Z330,Z5368,Z330,Z330⟩,⟨(R u96 Z1446 96),Z6698,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2359 48),Z3447⟩,⟨⟨Z547,Z5733,Z547,Z547⟩,⟨(R u96 Z1655 96),(R Z7087 u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2613 113),Z3764⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6046 u18 18),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u118 Z1958 118),(R Z7535 u18 18),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u113 Z2927 113),Z4762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4823,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1018,Z6120,Z1018,Z1018⟩,⟨Z2020,(R (R Z7575 u58 58) u85 85),Z2020,Z2020⟩,Z3009⟩,⟨⟨(R u1 Z206 1),Z5164,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6422,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,Z2236,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z378,Z5540,Z378,Z378⟩,⟨(R u32 Z1533 32),(R Z6802 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2411 48),Z3522⟩,⟨⟨Z624,Z5831,Z624,Z624⟩,⟨Z1796,(R Z7313 u18 18),Z1796,Z1796⟩,(R u113 Z2724 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4902,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R Z6238 u18 18),Z1095,Z1095⟩,⟨(R u48 Z2050 48),(R Z7795 u58 58),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3051⟩,⟨⟨Z270,Z5228,Z270,Z270⟩,⟨(R u74 Z1350 74),(R (R Z6484 u58 58) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2279 112),Z3328⟩,⟨⟨(R u74 Z498 74),Z5577,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1582 32),(R (R Z6932 u18 18) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2471 48),Z3639⟩,⟨⟨(R u74 Z716 74),(R Z5942 u58 58),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1851,(R (R Z7404 u18 18) u77 77),Z1851,Z1851⟩,Z2797,Z3877⟩⟩,⟨⟨⟨Z139,Z5062,Z139,Z139⟩,⟨Z1181,(R Z6322 u77 77),Z1181,Z1181⟩,Z2112,Z3132⟩,⟨⟨Z297,Z5288,Z297,Z297⟩,⟨Z1406,Z6616,Z1406,Z1406⟩,Z2333,Z3397⟩,⟨⟨Z525,Z5692,Z525,Z525⟩,⟨(R u96 Z1643 96),(R Z7019 u58 58),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2511 113),Z3699⟩,⟨⟨Z775,Z5998,Z775,Z775⟩,⟨Z1917,(R (R Z7498 u18 18) u58 58),Z1917,Z1917⟩,Z2837,Z4632⟩⟩,⟨⟨⟨Z184,Z5107,Z184,Z184⟩,⟨(R u32 Z1219 32),(R Z6372 u18 18),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2189,(R u118 Z3189 118)⟩,⟨⟨Z341,Z5422,Z341,Z341⟩,⟨(R u96 Z1456 96),(R Z6706 u58 58),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2363 48),Z3456⟩,⟨⟨(R Z559 u73 73),Z5745,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7093 u18 18),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2617 113),Z3823⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6056 u85 85),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1977,(R Z7539 u18 18),Z1977,Z1977⟩,(R u113 (R u89 Z2934 89) 113),Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z6086,Z979,Z979⟩,⟨Z1990,(R Z7548 u18 18),Z1990,Z1990⟩,Z2985⟩,⟨⟨Z189,Z5122,Z189,Z189⟩,⟨(R u96 Z1236 96),(R Z6394 u18 18),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2217,Z3222⟩,⟨⟨Z350,Z5505,Z350,Z350⟩,⟨Z1481,(R Z6728 u58 58),Z1481,Z1481⟩,(R u112 Z2378 112),Z3501⟩,⟨⟨Z565,Z5782,Z565,Z565⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z7155 u58 58),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,(R u116 Z2674 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1025 116),Z6138,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2026,(R Z7630 u58 58),Z2026,Z2026⟩,Z3030⟩,⟨⟨(R u65 Z221 65),Z5186,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z6444,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,Z2241,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z398,Z5551,Z398,Z398⟩,⟨(R u96 Z1548 96),Z6809,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2432 112),Z3564⟩,⟨⟨Z640,Z5849,Z640,Z640⟩,⟨Z1809,(R Z7329 u58 58),Z1809,Z1809⟩,(R u118 Z2775 118),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4925,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u118 Z1137 118),(R Z6284 u58 58),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2067 112),(R Z7830 u58 58),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u116 Z3080 116)⟩,⟨⟨Z283,Z5242,Z283,Z283⟩,⟨Z1380,Z6572,Z1380,Z1380⟩,Z2305,Z3339⟩,⟨⟨(R u74 Z505 74),Z5583,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1603 96),(R Z6950 u18 18),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2476 112),Z3647⟩,⟨⟨Z737,Z5960,Z737,Z737⟩,⟨Z1871,(R (R Z7411 u77 77) u85 85),Z1871,Z1871⟩,(R (R Z2813 u51 51) u53 53),Z4032⟩⟩,⟨⟨⟨Z161,Z5070,Z161,Z161⟩,⟨(R Z1195 u85 85),(R Z6342 u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u34 Z2138 34),Z3150⟩,⟨⟨Z310,Z5304,Z310,Z310⟩,⟨(R u32 Z1426 32),Z6640,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2344 u77 77),Z3430⟩,⟨⟨Z534,Z5712,Z534,Z534⟩,⟨(R u96 Z1648 96),(R Z7065 u58 58),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2518 113),Z3708⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6020 u58 58),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1923,(R (R Z7505 u18 18) u85 85),Z1923,Z1923⟩,(R Z2865 u52 52),Z4732⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4805,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z985 u81 81),Z6094,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2007,(R (R Z7561 u18 18) u58 58),Z2007,Z2007⟩,(R Z2994 u114 114)⟩,⟨⟨Z193,Z5143,Z193,Z193⟩,⟨(R u96 Z1247 96),(R Z6400 u18 18),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2226,Z3258⟩,⟨⟨Z354,Z5526,Z354,Z354⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6765 u18 18),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2388 112),Z3509⟩,⟨⟨(R u74 Z593 74),Z5792,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u50 (R u34 Z1731 34) 50),(R (R Z7293 u18 18) u77 77),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,(R u116 (R Z2678 u114 114) 116),Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),Z6156,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2035 48),(R (R Z7670 u58 58) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3041⟩,⟨⟨Z247,Z5203,Z247,Z247⟩,⟨(R u89 Z1338 89),(R Z6460 u85 85),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2259 48),Z3321⟩,⟨⟨Z405,Z5561,Z405,Z405⟩,⟨(R u96 Z1559 96),(R Z6860 u58 58),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2436 112),Z3616⟩,⟨⟨Z679,Z5862,Z679,Z679⟩,⟨Z1814,(R Z7380 u58 58),Z1814,Z1814⟩,(R u118 (R Z2782 u114 114) 118),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5001,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u85 85),(R Z6300 u77 77),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u112 Z2076 112),Z3108⟩,⟨⟨Z288,Z5264,Z288,Z288⟩,⟨(R u89 Z1397 89),(R Z6590 u58 58),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2313,Z3372⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5597,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1607 96),(R (R Z6956 u18 18) u58 58),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2480 112),Z3661⟩,⟨⟨Z747,(R Z5974 u18 18),Z747,Z747⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7471 u58 58) u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2823,Z4172⟩⟩,⟨⟨⟨Z173,Z5083,Z173,Z173⟩,⟨Z1199,(R Z6350 u18 18),Z1199,Z1199⟩,(R u74 Z2166 74),Z3157⟩,⟨⟨Z323,Z5311,Z323,Z323⟩,⟨(R u96 Z1440 96),(R Z6690 u58 58),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2350 48),Z3437⟩,⟨⟨Z544,Z5727,Z544,Z544⟩,⟨(R u96 Z1652 96),(R Z7082 u18 18),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u116 (R u113 Z2604 113) 116),Z3761⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6030,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1948 u54 54),(R (R Z7511 u18 18) u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 (R u116 Z2879 116) 118),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1010 u18 18),(R Z6114 u18 18),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z2016,(R (R Z7565 u18 18) u58 58),Z2016,Z2016⟩,Z2999⟩,⟨⟨(R u1 Z200 1),Z5147,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u89 Z1293 89),Z6416,(R u89 Z1293 89),(R u89 Z1293 89)⟩,Z2231,Z3264⟩,⟨⟨Z360,Z5536,Z360,Z360⟩,⟨(R u32 Z1523 32),(R Z6797 u18 18),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2405 48),Z3515⟩,⟨⟨Z619,Z5816,Z619,Z619⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7308 u18 18) u85 85),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u118 (R u113 Z2713 113) 118),Z3855⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z6164,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2045 48),(R Z7779 u58 58),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3048⟩,⟨⟨Z263,Z5224,Z263,Z263⟩,⟨(R u89 Z1342 89),(R Z6468 u85 85),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2273 112),Z3325⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5573,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u32 Z1577 32),(R Z6889 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2462 48),Z3620⟩,⟨⟨(R Z697 u10 10),Z5870,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u34 Z1822 34),(R (R (R Z7399 u18 18) u77 77) u85 85),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2787,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5056,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1164,(R Z6316 u77 77),Z1164,Z1164⟩,(R (R Z2108 u33 33) u57 57),(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z294,Z5269,Z294,Z294⟩,⟨(R u89 Z1401 89),Z6598,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2327,Z3393⟩,⟨⟨Z519,Z5651,Z519,Z519⟩,⟨(R u32 Z1633 32),(R Z6974 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2484 112),Z3668⟩,⟨⟨(R Z772 u77 77),(R Z5982 u85 85),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1906,(R Z7493 u18 18),Z1906,Z1906⟩,Z2834,Z4236⟩⟩,⟨⟨⟨Z177,Z5100,Z177,Z177⟩,⟨(R u32 Z1215 32),(R Z6366 u18 18),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u74 Z2178 74),(R Z3181 u58 58)⟩,⟨⟨Z333,Z5381,Z333,Z333⟩,⟨(R u96 Z1450 96),Z6700,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2360 48),Z3449⟩,⟨⟨Z548,Z5738,Z548,Z548⟩,⟨(R u96 Z1656 96),(R Z7088 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2614 113),Z3820⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6048 u18 18),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1959,(R (R Z7536 u18 18) u58 58),Z1959,Z1959⟩,(R u113 (R u89 Z2928 89) 113),Z4763⟩⟩⟩,⟨⟨⟨⟨Z35,Z4824,Z35,Z35⟩,⟨(R u116 Z1019 116),(R Z6122 u85 85),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2021,(R Z7602 u58 58),Z2021,Z2021⟩,Z3018⟩,⟨⟨(R u1 Z207 1),Z5173,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6424,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,Z2237,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z379,Z5541,Z379,Z379⟩,⟨(R u32 Z1534 32),(R (R Z6803 u18 18) u58 58),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2428 112),Z3524⟩,⟨⟨Z628,Z5833,Z628,Z628⟩,⟨Z1798,(R Z7316 u18 18),Z1798,Z1798⟩,(R u118 Z2763 118),Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4903,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z6244,Z1098,Z1098⟩,⟨(R u112 Z2058 112),(R Z7800 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3052⟩,⟨⟨Z276,Z5229,Z276,Z276⟩,⟨(R u74 Z1352 74),(R Z6486 u85 85),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2281 112),Z3331⟩,⟨⟨(R u74 Z499 74),Z5578,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1599 96),(R (R Z6934 u77 77) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2472 112),Z3641⟩,⟨⟨(R Z721 u77 77),(R Z5943 u58 58),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u116 Z1852 116),(R (R Z7407 u18 18) u77 77),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2807,Z3878⟩⟩,⟨⟨⟨Z141,Z5064,Z141,Z141⟩,⟨Z1184,(R Z6324 u77 77),Z1184,Z1184⟩,(R Z2133 u73 73),Z3143⟩,⟨⟨Z299,Z5291,Z299,Z299⟩,⟨Z1411,(R Z6618 u58 58),Z1411,Z1411⟩,Z2335,Z3403⟩,⟨⟨Z528,Z5697,Z528,Z528⟩,⟨(R u96 Z1644 96),(R Z7031 u58 58),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2512 113),Z3701⟩,⟨⟨Z777,Z6002,Z777,Z777⟩,⟨Z1918,(R Z7499 u18 18),Z1918,Z1918⟩,Z2838,Z4676⟩⟩,⟨⟨⟨Z185,Z5109,Z185,Z185⟩,⟨(R u32 Z1221 32),(R Z6386 u18 18),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2203,(R u118 Z3193 118)⟩,⟨⟨Z342,Z5425,Z342,Z342⟩,⟨(R u96 Z1457 96),(R Z6708 u58 58),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2364 48),Z3460⟩,⟨⟨(R Z560 u73 73),Z5746,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7094 u18 18),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u116 Z2664 116),Z3824⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z6066,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1978,(R Z7542 u18 18),Z1978,Z1978⟩,(R u113 Z2936 113),Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4779,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,Z6088,Z980,Z980⟩,⟨Z1993,(R (R Z7549 u18 18) u58 58),Z1993,Z1993⟩,Z2988⟩,⟨⟨Z190,Z5137,Z190,Z190⟩,⟨(R u96 Z1238 96),(R Z6396 u18 18),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2218,Z3234⟩,⟨⟨Z351,Z5507,Z351,Z351⟩,⟨Z1486,(R Z6734 u18 18),Z1486,Z1486⟩,(R u112 Z2385 112),Z3503⟩,⟨⟨(R Z588 u10 10),Z5785,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z7167 u58 58),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,(R u116 (R Z2675 u114 114) 116),Z3829⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4856,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1027,Z6140,Z1027,Z1027⟩,⟨Z2027,(R Z7631 u58 58),Z2027,Z2027⟩,Z3032⟩,⟨⟨(R u65 Z227 65),Z5189,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1335 89),Z6446,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2248 48),Z3317⟩,⟨⟨Z401,Z5556,Z401,Z401⟩,⟨(R u96 Z1549 96),Z6811,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2433 112),Z3566⟩,⟨⟨Z643,Z5851,Z643,Z643⟩,⟨Z1810,(R (R Z7340 u58 58) u85 85),Z1810,Z1810⟩,(R u118 Z2776 118),Z3867⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4926,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1139 118),Z6288,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2071 112),(R Z7831 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3092 116)⟩,⟨⟨Z285,Z5259,Z285,Z285⟩,⟨(R u89 Z1388 89),Z6574,(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2308,Z3351⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5584,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1604 96),(R Z6951 u18 18),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2477 112),Z3649⟩,⟨⟨Z740,Z5968,Z740,Z740⟩,⟨(R Z1893 u33 33),(R (R Z7420 u58 58) u77 77),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2815,Z4124⟩⟩,⟨⟨⟨Z163,Z5071,Z163,Z163⟩,⟨(R Z1196 u85 85),(R Z6344 u77 77),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u34 Z2141 34),Z3152⟩,⟨⟨Z315,Z5305,Z315,Z315⟩,⟨(R u32 Z1430 32),(R Z6642 u58 58),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2345 u77 77),Z3433⟩,⟨⟨Z536,Z5720,Z536,Z536⟩,⟨(R u96 Z1649 96),(R (R Z7068 u18 18) u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3756⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6022,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1924,(R (R Z7508 u18 18) u85 85),Z1924,Z1924⟩,(R (R Z2866 u52 52) u54 54),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4807,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u81 81),Z6098,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2009,(R Z7562 u18 18),Z2009,Z2009⟩,(R Z2996 u114 114)⟩,⟨⟨Z194,Z5144,Z194,Z194⟩,⟨(R u89 Z1281 89),(R Z6402 u85 85),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2228,Z3260⟩,⟨⟨Z356,Z5529,Z356,Z356⟩,⟨(R u32 Z1520 32),(R (R Z6779 u18 18) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2389 112),Z3510⟩,⟨⟨(R u74 Z594 74),Z5795,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z7298 u77 77),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,(R u116 (R Z2680 u114 114) 116),Z3852⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4863,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1034 116),(R Z6158 u58 58),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u48 Z2038 48),(R (R Z7682 u58 58) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3044⟩,⟨⟨Z258,Z5211,Z258,Z258⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z6462 u85 85),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,(R u48 Z2260 48),Z3322⟩,⟨⟨(R u1 Z417 1),Z5563,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1561 96),(R Z6866 u58 58),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2437 112),Z3617⟩,⟨⟨Z680,Z5864,Z680,Z680⟩,⟨Z1815,(R Z7392 u58 58),Z1815,Z1815⟩,(R u118 (R Z2783 u114 114) 118),Z3871⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5007,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z6302 u77 77) u85 85),Z1148,Z1148⟩,Z2083,Z3109⟩,⟨⟨Z289,Z5265,Z289,Z289⟩,⟨(R u89 Z1398 89),(R Z6592 u58 58),(R u89 Z1398 89),(R u89 Z1398 89)⟩,Z2314,Z3384⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5603,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1608 96),(R Z6957 u18 18),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2481 112),Z3663⟩,⟨⟨Z748,(R Z5976 u18 18),Z748,Z748⟩,⟨Z1899,(R (R Z7487 u58 58) u77 77),Z1899,Z1899⟩,Z2827,Z4212⟩⟩,⟨⟨⟨Z174,Z5091,Z174,Z174⟩,⟨(R Z1200 u85 85),(R Z6352 u18 18),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2168,Z3158⟩,⟨⟨Z326,Z5312,Z326,Z326⟩,⟨(R u96 Z1444 96),(R Z6692 u58 58),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2351 48),Z3445⟩,⟨⟨Z545,Z5730,Z545,Z545⟩,⟨(R u96 Z1653 96),(R (R Z7083 u18 18) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 (R u113 Z2605 113) 116),Z3762⟩,⟨⟨Z920,Z6040,Z920,Z920⟩,⟨(R u118 Z1953 118),(R Z7531 u18 18),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u113 Z2921 113),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u52 52),(R Z6116 u18 18),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2018,(R Z7566 u18 18),Z2018,Z2018⟩,Z3005⟩,⟨⟨(R u1 Z201 1),Z5148,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6418,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2232,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z372,Z5537,Z372,Z372⟩,⟨(R u32 Z1531 32),(R Z6798 u18 18),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2408 48),Z3519⟩,⟨⟨Z621,Z5827,Z621,Z621⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7311 u18 18),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2718 113),Z3856⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z6168,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u48 Z2047 48),(R Z7791 u58 58),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3049⟩,⟨⟨Z267,Z5225,Z267,Z267⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z6480 u85 85),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,(R u112 Z2274 112),Z3326⟩,⟨⟨(R u74 Z496 74),Z5574,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1578 32),(R Z6918 u18 18),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2465 48),Z3632⟩,⟨⟨(R u74 Z714 74),Z5871,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1843 u52 52),(R (R Z7402 u18 18) u77 77),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2795,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5057,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z6318 u77 77),Z1167,Z1167⟩,(R (R Z2109 u33 33) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z295,Z5277,Z295,Z295⟩,⟨(R u89 Z1402 89),Z6600,(R u89 Z1402 89),(R u89 Z1402 89)⟩,Z2329,Z3394⟩,⟨⟨Z521,Z5658,Z521,Z521⟩,⟨(R u32 Z1636 32),(R (R Z6979 u58 58) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2485 112),Z3670⟩,⟨⟨(R Z773 u77 77),(R Z5984 u85 85),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1911,(R Z7494 u18 18),Z1911,Z1911⟩,Z2835,Z4512⟩⟩,⟨⟨⟨Z179,Z5104,Z179,Z179⟩,⟨(R u32 Z1216 32),(R Z6368 u18 18),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u74 Z2181 74),(R Z3182 u54 54)⟩,⟨⟨Z336,Z5414,Z336,Z336⟩,⟨(R u96 Z1451 96),(R Z6702 u58 58),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2361 48),Z3452⟩,⟨⟨Z557,Z5743,Z557,Z557⟩,⟨(R u96 Z1657 96),(R Z7091 u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2615 113),Z3821⟩,⟨⟨Z936,Z6050,Z936,Z936⟩,⟨(R u118 Z1960 118),(R Z7537 u18 18),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u113 Z2930 113),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,(R Z6124 u85 85),Z1021,Z1021⟩,⟨Z2022,(R Z7609 u58 58),Z2022,Z2022⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u1 Z211 1),Z5183,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6436,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,Z2238,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z380,Z5543,Z380,Z380⟩,⟨(R u32 Z1535 32),(R Z6804 u18 18),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2429 112),Z3525⟩,⟨⟨Z630,Z5834,Z630,Z630⟩,⟨Z1799,(R (R Z7317 u18 18) u58 58),Z1799,Z1799⟩,(R u118 Z2764 118),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4904,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u54 54),Z6264,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2061 112),Z7801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3075 u58 58)⟩,⟨⟨Z277,Z5232,Z277,Z277⟩,⟨(R u74 Z1353 74),(R Z6488 u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2285 112),Z3333⟩,⟨⟨(R u74 Z500 74),Z5579,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1600 96),(R (R Z6943 u58 58) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2473 112),Z3642⟩,⟨⟨Z724,Z5954,Z724,Z724⟩,⟨(R u116 Z1854 116),(R (R (R Z7408 u18 18) u58 58) u77 77),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2808 u51 51) u53 53),Z3880⟩⟩,⟨⟨⟨Z158,Z5065,Z158,Z158⟩,⟨Z1192,(R Z6336 u77 77),Z1192,Z1192⟩,(R Z2134 u73 73),Z3145⟩,⟨⟨Z300,Z5293,Z300,Z300⟩,⟨(R u32 Z1414 32),(R Z6620 u58 58),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2338,Z3424⟩,⟨⟨Z530,Z5704,Z530,Z530⟩,⟨(R u96 Z1645 96),(R Z7034 u58 58),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2513 113),Z3703⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6014,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1919,(R Z7500 u18 18),Z1919,Z1919⟩,Z2839,Z4696⟩⟩,⟨⟨⟨Z186,Z5111,Z186,Z186⟩,⟨(R u96 Z1229 96),(R Z6388 u18 18),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2204,(R u118 Z3201 118)⟩,⟨⟨Z347,Z5459,Z347,Z347⟩,⟨Z1466,Z6712,Z1466,Z1466⟩,(R u112 Z2375 112),Z3462⟩,⟨⟨(R Z561 u73 73),Z5748,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7104 u58 58),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u116 Z2671 116),Z3825⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6070,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1980,(R (R Z7543 u18 18) u58 58),Z1980,Z1980⟩,(R u113 (R u89 Z2937 89) 113),Z4775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25970 ok25970)
