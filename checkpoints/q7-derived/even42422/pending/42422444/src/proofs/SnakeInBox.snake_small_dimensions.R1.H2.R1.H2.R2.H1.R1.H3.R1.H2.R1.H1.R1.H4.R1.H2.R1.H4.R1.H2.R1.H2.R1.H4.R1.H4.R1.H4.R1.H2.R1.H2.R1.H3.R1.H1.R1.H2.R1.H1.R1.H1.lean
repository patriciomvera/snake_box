import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24517 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1080980471888609364) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 9076842997451894620174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027399313) (lf 140204310192311)) (node (node (lf 25840603766799) (lf 1071933684510367756) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 1071986461069115412) (lf 12416639145) (lf 12416639145)) (lf 6241820701) (lf 140204310388927)) (node (node (lf 15944730714125) (lf 1071931485487005704) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125984563269) (lf 1071964470836232242) (lf 178125984563269) (lf 178125984563269)) (lf 16040911015) (lf 3195187)) (node (node (lf 89462576903014139050622984) (lf 1071933684510507020) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 42336231399437) (lf 9224444004624952574026) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 11208351879) (lf 7379409277394614468624) (lf 11208351879) (lf 11208351879)) (node (lf 8855234388183685070992) (lf 1044926379994693652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 65427317907527) (lf 136905775325369)) (node (node (lf 1187857) (lf 1062939679260966945) (lf 1187857) (lf 1187857)) (node (lf 16845889723) (lf 11006263332) (lf 16845889723) (lf 16845889723)) (lf 6376087631) (lf 3318163)) (node (node (lf 122606218076303) (lf 909801896485994504) (lf 122606218076303) (lf 122606218076303)) (node (lf 118211393167559) (lf 15570108466) (lf 118211393167559) (lf 118211393167559)) (lf 136904835670185) (lf 3227975)) (node (node (lf 128104984289417) (lf 891790796242714638) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 9224444023316650246252) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107217) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 7600761203478323494936) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987297813) (lf 13153894420) (lf 64324987297813) (lf 64324987297813)) (lf 5973286937) (lf 114248065300118170422165562)) (node (node (lf 3556974613) (lf 1098986069003108385) (lf 3556974613) (lf 3556974613)) (node (lf 16980091037) (lf 9003074047650059616292) (lf 16980091037) (lf 16980091037)) (lf 663585) (lf 3211535)) (node (node (lf 29140078370853) (lf 130851011411976) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 7453376426261984362564) (lf 119310502125765) (lf 119310502125765)) (lf 68726792478765) (lf 3490135)) (node (node (lf 59926403915789) (lf 91268994875406) (lf 59926403915789) (lf 59926403915789)) (lf 61029271330887) (lf 2007157) (lf 878287699444989976))) (node (node (node (lf 1207006484530069517) (lf 9371657641756916432920) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416639143) (lf 1062960569982205972) (lf 12416639143) (lf 12416639143)) (lf 121510733373595) (lf 139105067245789)) (node (node (lf 84628054252200188107194376) (lf 7453115184498247565320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1056825) (lf 111061815083046) (lf 1056825) (lf 1056825)) (lf 16443580645) (lf 3195173)) (node (node (lf 161631833489447) (lf 1071933684510261260) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262138234951729288) (lf 130855172161606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135039063399366828) (lf 3178857)) (node (node (lf 1433647) (lf 8560181040999756775438) (lf 1433647) (lf 1433647)) (lf 8781650092566125297806) (lf 69827109511223) (lf 981891932425502760)))) (node (node (node (node (lf 9463472261) (lf 5829855753602429288464) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 909811792090447892) (lf 3288702993) (lf 3288702993)) (lf 48933972254741) (lf 1117028512710705334)) (node (node (lf 1216014783430656015) (lf 10805690382) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622745) (lf 1108016358136594452) (lf 12416622745) (lf 12416622745)) (lf 14832853205) (lf 9445881521099197104318)) (node (node (lf 85837127663781805736230924) (lf 738665109035188232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342661) (lf 1044943972181000242) (lf 112713432342661) (lf 112713432342661)) (lf 9076870068535266164902) (lf 3473723)) (node (node (lf 92919941079177) (lf 9224254819355742208012) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 135255500439656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773255855) (lf 3228021))) (node (node (node (lf 13356032135) (lf 6862945479326081286160) (lf 13356032135) (lf 13356032135)) (node (lf 7717953587) (lf 107756703334420) (lf 7717953587) (lf 7717953587)) (lf 16577667287) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849055752) (lf 1125991174495322145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 8707745998485074772004) (lf 4094074925) (lf 4094074925)) (lf 14967070935) (lf 3514795)) (node (node (lf 122608365592719) (lf 1071931485487251464) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 16509747250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150634525732254580904) (lf 3162443)) (node (node (lf 8560081976655523119240) (lf 1071934784021889038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8707854109071898132620) (lf 132507057856689) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 9150287705672744402968) (lf 110511187435657) (lf 110511187435657)) (node (lf 103366442524836) (lf 1098986069003108372) (lf 103366442524836) (lf 103366442524836)) (lf 16711885015) (lf 140204578660539)) (node (node (lf 46732801155093) (lf 13556596769) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 909818389160411174) (lf 12819325103) (lf 12819325103)) (lf 1827025) (lf 3457297)) (node (node (lf 160532187676709) (lf 8781713103371979554824) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107668906183) (lf 127556503011396) (lf 128107668906183) (lf 128107668906183)) (lf 68726792233005) (lf 3408225)) (node (node (lf 11879686285) (lf 891790796242960398) (lf 11879686285) (lf 11879686285)) (lf 131405666967755) (lf 66528305913909) (lf 981891931351760920))) (node (node (node (lf 95118293082253) (lf 7526983236581629083676) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322663) (lf 1126010965704917012) (lf 135802505322663) (lf 135802505322663)) (lf 138003676356763) (lf 9445872513900345131196)) (node (node (lf 972878685320454280) (lf 78074452492296) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564857) (lf 127554489745446) (lf 1564857) (lf 1564857)) (lf 15906676933) (lf 3326245)) (node (node (lf 819750800968704134) (lf 747674507313201164) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 50033081294923) (lf 8781695123058330501190) (lf 50033081294923) (lf 50033081294923)) (lf 1957999) (lf 3342697)) (node (node (lf 11142328850567662002190) (lf 8560199055398266290190) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 5436465225) (lf 65428660084791) (lf 900827139937992756)))) (node (node (node (node (lf 13221601413) (lf 6862873421732043227152) (lf 13221601413) (lf 13221601413)) (node (lf 11879702697) (lf 747687700647411732) (lf 11879702697) (lf 11879702697)) (lf 134704738771141) (lf 66528306077753)) (node (node (lf 96217938927759) (lf 107756703195156) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622809) (lf 8707610884998695272474) (lf 16711622809) (lf 16711622809)) (lf 14832804045) (lf 1056889)) (node (node (lf 990879889489084556) (lf 747672308289945608) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 1107994367903711282) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500509225) (lf 3178821)) (node (node (lf 101716168335497) (lf 130851279847436) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 135255768875116) (lf 114912724082829) (lf 114912724082829)) (lf 1144046262788145326) (lf 3211639))) (node (node (node (lf 1188989885655154697) (lf 9371702673355143708688) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11289920815357227335731) (lf 127550328553492) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 1108007568621101254) (lf 69827377979483)) (node (node (lf 6493974569610265067656) (lf 409633) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107373) (lf 8781559996377811468324) (lf 12685107373) (lf 12685107373)) (lf 14967038159) (lf 3293449)) (node (node (lf 270365) (lf 107761266884616) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 1126027458379579442) (lf 44535120453701) (lf 44535120453701)) (lf 8255283307) (lf 3342667)) (node (node (lf 12550791341) (lf 84671925010446) (lf 12550791341) (lf 12550791341)) (lf 44535523139655) (lf 9445818464106941382832) (lf 3473789))) (node (node (node (lf 7379454313395251101828) (lf 6346391613663047041048) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134153036538020) (lf 13288128532) (lf 134153036538020) (lf 134153036538020)) (lf 14564368537) (lf 138555311210682)) (node (node (lf 14429905055) (lf 16375619700) (lf 14429905055) (lf 14429905055)) (node (lf 12819292319) (lf 1071947978161668134) (lf 12819292319) (lf 12819292319)) (lf 9445732885817342951584) (lf 3473689)) (node (node (lf 810742502202318980) (lf 747674506507747340) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906181) (lf 135253084520516) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944845393964) (lf 3514795)) (node (node (lf 15906218149) (lf 1062927584633176078) (lf 15906218149) (lf 15906218149)) (lf 113813078204559) (lf 136905641074869) (lf 927848736091652124))) (node (node (node (lf 112710479093893) (lf 7379472340983537303592) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 16375513108) (lf 1515577) (lf 1515577)) (lf 1126021967399051418) (lf 2089087)) (node (node (lf 120407194837147) (lf 738665108095533064) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515697) (lf 135251071254566) (lf 1515697) (lf 1515697)) (lf 15369543845) (lf 3309863)) (node (node (lf 1035927981531652230) (lf 91268860657676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486246157188956235) (lf 129755928952906) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 62129856700463) (lf 3244397)) (node (node (lf 12819226791) (lf 127552879132686) (lf 12819226791) (lf 12819226791)) (lf 14027448525) (lf 13798705064518622036022) (lf 1116999922052169780)))) (node (node (node (node (lf 1122439) (lf 8855121781696298680336) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 882796790993436692) (lf 11879686289) (lf 11879686289)) (lf 134154915848388) (lf 136905775554777)) (node (node (lf 783713206245908614) (lf 1056788) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11585104751533025091610) (lf 111061009776666) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14832738461) (lf 2105593)) (node (node (lf 1302559) (lf 8781397851398063046664) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1062960569982206002) (lf 47834058006599) (lf 47834058006599)) (lf 136905372803301) (lf 3293509)) (node (node (lf 128104984289445) (lf 9224443970540092112908) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306960629963) (lf 137454926381166) (lf 130306960629963) (lf 130306960629963)) (lf 111225898279995991998988336) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 6346382606463792283672) (lf 110510650499207) (lf 110510650499207)) (node (lf 29140480991253) (lf 135247849472020) (lf 29140480991253) (lf 29140480991253)) (lf 8120901719) (lf 68727731871803)) (node (node (lf 221205) (lf 13153894433) (lf 221205) (lf 221205)) (node (lf 12685058205) (lf 130852890460196) (lf 12685058205) (lf 12685058205)) (lf 14966972575) (lf 3244301)) (node (node (lf 1319069) (lf 8781559980984648679432) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 1126029657402867762) (lf 57729259986953) (lf 57729259986953)) (lf 8255266891) (lf 3490133)) (node (node (lf 1523886) (lf 747675606824828942) (lf 1523886) (lf 1523886)) (lf 61028197556295) (lf 7852679219) (lf 878285499884830736))) (node (node (node (lf 1155085) (lf 7526983234382605828120) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 1107994367903711252) (lf 34638307680295) (lf 34638307680295)) (lf 9150562459341049888920) (lf 114852675792889672658419804)) (node (node (lf 117659959230598) (lf 1126029657402867745) (lf 117659959230598) (lf 117659959230598)) (node (lf 17114325151) (lf 8560172046994641551398) (lf 17114325151) (lf 17114325151)) (lf 1876163) (lf 3490077)) (node (node (lf 1026919682631049348) (lf 909804095509004300) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107668906121) (lf 8707773038774536716358) (lf 128107668906121) (lf 128107668906121)) (lf 139104127590573) (lf 3228003)) (node (node (lf 130304007577741) (lf 107761669537806) (lf 130304007577741) (lf 130304007577741)) (lf 131405532684431) (lf 1135043461982617780) (lf 878300893987373086))) (node (node (node (lf 918828891648401540) (lf 9298077847537477845046) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639449) (lf 1071984262045827092) (lf 3825639449) (lf 3825639449)) (lf 6241869909) (lf 140204578889951)) (node (node (lf 119857371906203) (lf 909801896485748744) (lf 119857371906203) (lf 119857371906203)) (node (lf 1663171) (lf 891820483057057842) (lf 1663171) (lf 1663171)) (lf 15638257863) (lf 3391789)) (node (node (lf 22542605918217) (lf 891789696731332620) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860459299010) (lf 137452510462026) (lf 119860459299010) (lf 119860459299010)) (lf 13503584176538449985582) (lf 3285391)) (node (node (lf 16040583343) (lf 135249460641806) (lf 16040583343) (lf 16040583343)) (lf 14027432137) (lf 140204444672183) (lf 927848738104918074))))) (node (node (node (node (node (lf 1597573) (lf 1135023667417153620) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 9224416950041839468558) (lf 1450033) (lf 1450033)) (lf 16174948497) (lf 1144050661371723990)) (node (node (lf 43433863553039) (lf 1098955282677243916) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 1099008059235991572) (lf 12416639129) (lf 12416639129)) (lf 8389369933) (lf 9445881521099734106334)) (node (node (lf 51129237020685) (lf 1098953083653881864) (lf 51129237020685) (lf 51129237020685)) (node (lf 178126521434181) (lf 1126007667169984562) (lf 178126521434181) (lf 178126521434181)) (lf 16577781959) (lf 3506485)) (node (node (lf 89464347826477860678565896) (lf 1098955282677383180) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710733) (lf 129757942218856) (lf 59928551710733) (lf 59928551710733)) (lf 132507191861423) (lf 3482023))) (node (node (node (lf 13355835527) (lf 7526983229984559317008) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 1062940778772611092) (lf 3691421747) (lf 3691421747)) (lf 1540282755513507910) (lf 136905641238745)) (node (node (lf 9346855575561) (lf 1071946878649925665) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845856923) (lf 1044925280483164196) (lf 16845856923) (lf 16845856923)) (lf 6376054863) (lf 3350935)) (node (node (lf 122608365592731) (lf 9127215112) (lf 122608365592731) (lf 122608365592731)) (node (lf 113812943986823) (lf 15838576690) (lf 113812943986823) (lf 113812943986823)) (lf 9150666052579048063176) (lf 3293511)) (node (node (lf 128105521160329) (lf 909805195020632078) (lf 128105521160329) (lf 128105521160329)) (lf 8707854109071898132676) (lf 132507192107185) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 7895909108658213191704) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337364) (lf 1044942872669356052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8120901657) (lf 114248139087094465260372026)) (node (node (lf 5704491029) (lf 909835981346619425) (lf 5704491029) (lf 5704491029)) (node (lf 4228309039) (lf 9224443983734231646244) (lf 4228309039) (lf 4228309039)) (lf 106390194915959185433296928) (lf 3244303)) (node (node (lf 1315079681447624741) (lf 134149546344456) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128106595147973) (lf 108864805060676) (lf 128106595147973) (lf 128106595147973)) (lf 59930564993069) (lf 3539287)) (node (node (lf 11068532865974057410596) (lf 9002758783581515202574) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 52232104501263) (lf 64329148440629) (lf 878288798956634136))) (node (node (node (lf 1207006484530167821) (lf 6420178592157042720796) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135802102669479) (lf 1071967769371164692) (lf 135802102669479) (lf 135802102669479)) (lf 138003542139035) (lf 139105067245757)) (node (node (lf 12416393353) (lf 76974940848136) (lf 12416393353) (lf 12416393353)) (node (lf 401441) (lf 8707773021182350671910) (lf 401441) (lf 401441)) (lf 15638241477) (lf 3227941)) (node (node (lf 161631833538599) (lf 1098955282677137420) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769480) (lf 134153707094086) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080994217999302828) (lf 3211625)) (node (node (lf 61026184060943) (lf 8707754993589701623822) (lf 61026184060943) (lf 61026184060943)) (lf 8781650092566125265038) (lf 66528440148023) (lf 981891932693938220)))) (node (node (node (node (lf 11074084997) (lf 6198790635077291409424) (lf 11074084997) (lf 11074084997)) (node (lf 7583703085) (lf 10334978068) (lf 7583703085) (lf 7583703085)) (lf 64327672045637) (lf 1144050110474928310)) (node (node (lf 1216014783430770703) (lf 9530515470) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622837) (lf 1126030756914511892) (lf 16711622837) (lf 16711622837)) (lf 14832853197) (lf 9445881518900173848766)) (node (node (lf 103914386186381) (lf 7453223270889304653832) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311429) (lf 1062958370958917682) (lf 125907840311429) (lf 125907840311429)) (lf 1908841) (lf 3350935)) (node (node (lf 128104447402149) (lf 108861046964236) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 137454523727976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144046262788341966) (lf 3277173))) (node (node (node (lf 1122313) (lf 7379454313390888255504) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 108856349179924) (lf 3959873587) (lf 3959873587)) (lf 14967038151) (lf 9445854497302006923448)) (node (node (lf 79724190736521) (lf 107756703334433) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 9002893903664964468772) (lf 8389107765) (lf 8389107765)) (lf 14967070927) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 1098953083654127624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466154191170060422) (lf 16778215474) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579047833768) (lf 3195211)) (node (node (lf 8560118005452542083208) (lf 1098956382188765198) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8707854107422429315212) (lf 9445818464107210014928) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 9297861658262689251352) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925860) (lf 1107993268392067092) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564384921) (lf 139654890217690)) (node (node (lf 12282224793) (lf 1062960569982205985) (lf 12282224793) (lf 12282224793)) (node (lf 12819325087) (lf 11140481062) (lf 12819325087) (lf 12819325087)) (lf 1810649) (lf 3490065)) (node (node (lf 95119098552453) (lf 9224434961141814099976) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 129755526299716) (lf 119310502125705) (lf 119310502125705)) (lf 13429788193594314408012) (lf 3440993)) (node (node (lf 15906250925) (lf 909805195020877838) (lf 15906250925) (lf 15906250925)) (lf 114912858300559) (lf 68727329169461) (lf 1135014318682636312))) (node (node (node (lf 112710479126669) (lf 7822131141761518780444) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577454263) (lf 15570108436) (lf 16577454263) (lf 16577454263)) (lf 138003407790235) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 8559928836122088685576) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 129753513033766) (lf 1564849) (lf 1564849)) (lf 15906676901) (lf 3162407)) (node (node (lf 1035927981531660455) (lf 7231871351402665394188) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829174317131) (lf 9224416980828165046342) (lf 58829174317131) (lf 58829174317131)) (lf 69826572574827) (lf 3359083)) (node (node (lf 11879702695) (lf 8781559984283183562766) (lf 11879702695) (lf 11879702695)) (lf 5436448841) (lf 69826975031351) (lf 927848737702264884)))) (node (node (node (node (lf 13221798021) (lf 7526956208386795044880) (lf 13221798021) (lf 13221798021)) (node (lf 11879702673) (lf 11006148628) (lf 11879702673) (lf 11879702673)) (lf 134705007206597) (lf 113643749955258445950812216)) (node (node (lf 113810124972175) (lf 108856349040660) (lf 113810124972175) (lf 113810124972175)) (node (lf 9150418326558640242840) (lf 909811792090644506) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16980353237) (lf 1056881)) (node (node (lf 990895282853224602) (lf 7453232278088559411208) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8412670170696942895236) (lf 1126008766681628722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621357445551554600) (lf 3195205)) (node (node (lf 128105521160359) (lf 134149814779916) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793849541) (lf 137454792163436) (lf 121509793849541) (lf 121509793849541)) (lf 1144045712428351662) (lf 3252619))) (node (node (node (lf 1188989886728896521) (lf 7600869285471334072336) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1482805) (lf 129749620244500) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 69827377979451)) (node (node (lf 7674638256168252850316) (lf 1318962) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107357) (lf 9224281854147646013476) (lf 12685107357) (lf 12685107357)) (lf 17114587351) (lf 3326217)) (node (node (lf 270361) (lf 108860778528776) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 1071986461069115442) (lf 48933166964805) (lf 48933166964805)) (lf 7315742795) (lf 3375437)) (node (node (lf 12483674284) (lf 8559982882616152113166) (lf 12483674284) (lf 12483674284)) (lf 61028331806795) (lf 9445818463007429755056) (lf 3506557))) (node (node (node (lf 7379454317793297612932) (lf 6641539518842936737816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675520925860) (lf 1044943972181000212) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711885001) (lf 139654822838458)) (node (node (lf 100066162573446) (lf 1099005860212703265) (lf 100066162573446) (lf 100066162573446)) (node (lf 17114325175) (lf 1125991174495420454) (lf 17114325175) (lf 17114325175)) (lf 942187) (lf 3490073)) (node (node (lf 1026919682631073957) (lf 76969169551372) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119310502109321) (lf 137452107808836) (lf 119310502109321) (lf 119310502109321)) (lf 139104396091597) (lf 3539297)) (node (node (lf 12684992653) (lf 1071934784022134798) (lf 12684992653) (lf 12684992653)) (lf 131406606491851) (lf 139104664330421) (lf 954870333855924252))) (node (node (node (lf 112711552966797) (lf 9150395800859894513704) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 16509747220) (lf 3825655861) (lf 3825655861)) (lf 1126020867820175514) (lf 69827243729007)) (node (node (lf 120409073885339) (lf 747672307484491784) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 137450094542886) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9003074085041038983332) (lf 3326247)) (node (node (lf 1384489) (lf 8707610877302113878028) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972619) (lf 130855440597066) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 13503584177088541573198) (lf 3309933)) (node (node (lf 11745419407) (lf 129751902421006) (lf 11745419407) (lf 11745419407)) (lf 14027448521) (lf 13798732086116386258998) (lf 1144021519816441908)))) (node (node (node (node (lf 11208302727) (lf 9150269686876188377104) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 891803990382395412) (lf 16174686381) (lf 16174686381)) (lf 134155184283844) (lf 136905775554745)) (node (node (lf 927828394321764486) (lf 2105364) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685107355) (lf 747687701452734500) (lf 12685107355) (lf 12685107355)) (lf 16980353181) (lf 2105585)) (node (node (lf 10551960982613844549658) (lf 9224119709167897591816) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 179225630408775) (lf 1071967769371164722) (lf 179225630408775) (lf 179225630408775)) (lf 132506789388457) (lf 3342661)) (node (node (lf 101716168319113) (lf 747675606019375118) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849485) (lf 135256305746036) (lf 121509793849485) (lf 121509793849485)) (lf 111225898279995991730552880) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 6641530511643681980440) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412517) (lf 137447141163028) (lf 64324987412517) (lf 64324987412517)) (lf 5973401625) (lf 69827243696219)) (node (node (lf 417813) (lf 13154394180) (lf 417813) (lf 417813)) (node (lf 16980091061) (lf 134151425392676) (lf 16980091061) (lf 16980091061)) (lf 17114587295) (lf 3293453)) (node (node (lf 1319065) (lf 9224281838754483224584) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 1099009158747635762) (lf 57729259970569) (lf 57729259970569)) (lf 13355992209000642732106) (lf 3539285)) (node (node (lf 1417261) (lf 7231871352502177021966) (lf 1417261) (lf 1417261)) (lf 43435743043599) (lf 8255365235) (lf 878288798419763216))) (node (node (node (lf 42334217707533) (lf 8855148807692109463576) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 1126008766681628692) (lf 65424633258023) (lf 65424633258023)) (lf 1794139) (lf 114852675792889672658288700)) (node (node (lf 117659959279750) (lf 1126034055449444385) (lf 117659959279750) (lf 117659959279750)) (node (lf 516129) (lf 8707745999584586399782) (lf 516129) (lf 516129)) (lf 1892547) (lf 3522845)) (node (node (lf 1368103) (lf 9395404812) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 8781560015069509140550) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 130307497500845) (lf 3260771)) (node (node (lf 130303739076749) (lf 9224254820455253835790) (lf 130303739076749) (lf 130303739076749)) (lf 8781650092566125297862) (lf 1117027413064843444) (lf 954870333990141982))) (node (node (node (lf 918828892453732493) (lf 9372026965513663807564) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639541) (lf 1099005860212703252) (lf 8120639541) (lf 8120639541)) (lf 6241869901) (lf 140204578824415)) (node (node (lf 981886983952629915) (lf 9126969352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 909834881834975282) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3440941)) (node (node (lf 57727112241189) (lf 909804095509250060) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593516738) (lf 8781695125257353756746) (lf 119860593516738) (lf 119860593516738)) (lf 140203907735783) (lf 3309935)) (node (node (lf 16040452239) (lf 137448483930126) (lf 16040452239) (lf 16040452239)) (lf 16174948557) (lf 136905775440087) (lf 1135017070347386952))))) (node (node (node (node (node (lf 1597575) (lf 1135024766928781398) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 9224443971639603740686) (lf 3288719405) (lf 3288719405)) (lf 1744981) (lf 1144050661371723958)) (node (node (lf 1215997190170869775) (lf 738668406630522894) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622839) (lf 1126029657402867732) (lf 16711622839) (lf 16711622839)) (lf 6241755165) (lf 9445881521099734106302)) (node (node (lf 85837127663781805736280084) (lf 1107960283042840584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178126521466949) (lf 909835981346619442) (lf 178126521466949) (lf 178126521466949)) (lf 16577781927) (lf 3522871)) (node (node (lf 97318121824421) (lf 1107962482066341900) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 130857453863016) (lf 44535388872717) (lf 44535388872717)) (lf 140203773452463) (lf 3506545))) (node (node (node (lf 1368199) (lf 7822131135164449013776) (lf 1368199) (lf 1368199)) (node (lf 63225610018867) (lf 1098969576328445972) (lf 63225610018867) (lf 63225610018867)) (lf 1540295950055702615) (lf 136905641238713)) (node (node (lf 82209907429036952849072140) (lf 1125990074983677985) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 1071946878650040356) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8523604055) (lf 3449251)) (node (node (lf 12819095695) (lf 1044909887320375304) (lf 12819095695) (lf 12819095695)) (node (lf 8486466157489772093634) (lf 15972810802) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9150666052579048063144) (lf 3342663)) (node (node (lf 6789194545579406164104) (lf 9529622542) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8117504253868195217548) (lf 132507192074417) (lf 3244411))) (node (node (node (lf 110512261111941) (lf 8043483061248158040088) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702591025317) (lf 1062957271447273492) (lf 134702591025317) (lf 134702591025317)) (lf 14564384981) (lf 140204713140443)) (node (node (lf 5704687637) (lf 1044943972181000225) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 882796790993535014) (lf 4228309023) (lf 4228309023)) (lf 1827037) (lf 3293455)) (node (node (lf 160531650773029) (lf 135249057988616) (lf 160531650773029) (lf 160531650773029)) (node (lf 110514274869385) (lf 111063828348996) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930637) (lf 3318163)) (node (node (lf 11068532865974057410572) (lf 9224119712466432475150) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 61028197523471) (lf 68727597867093) (lf 918841536568459288))) (node (node (node (lf 86321394720901) (lf 6641539521041959993372) (lf 86321394720901) (lf 86321394720901)) (node (lf 16577405111) (lf 1098989367538040852) (lf 16577405111) (lf 16577405111)) (lf 138003676356811) (lf 139104664527037)) (node (node (lf 14563877001) (lf 9224002615577585745928) (lf 14563877001) (lf 14563877001)) (node (lf 96718788214909369626001440) (lf 8781559997477323096102) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638241445) (lf 3260709)) (node (node (lf 100617059377319) (lf 1107962482066096140) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443753096) (lf 135253218738246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135039063399170220) (lf 3228009)) (node (node (lf 61026049777679) (lf 9224263827654508593166) (lf 61026049777679) (lf 61026049777679)) (lf 8781650092016033906830) (lf 69826975260759) (lf 954870335063883822)))) (node (node (node (node (lf 13221568645) (lf 6346364587667236257808) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 1062934181702746132) (lf 7583703057) (lf 7583703057)) (lf 64327135043605) (lf 2039929)) (node (node (lf 96216999387271) (lf 1062927584633036814) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524441) (lf 1126035154961088532) (lf 12416524441) (lf 12416524441)) (lf 16980353243) (lf 1056895)) (node (node (lf 121506572230797) (lf 90169080578056) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167502018) (lf 1071965570347876402) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642281) (lf 3522881)) (node (node (lf 97318121824393) (lf 127552744914956) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 130857722298476) (lf 114912724082885) (lf 114912724082885)) (lf 1144046262788341934) (lf 3309941))) (node (node (node (lf 40134926016521) (lf 8855193839290336739344) (lf 40134926016521) (lf 40134926016521)) (node (lf 7717969971) (lf 111055640870932) (lf 7717969971) (lf 7717969971)) (lf 16577716439) (lf 9445854496202495295672)) (node (node (lf 97316510998665) (lf 111055640870945) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107741) (lf 108862657576996) (lf 8389107741) (lf 8389107741)) (lf 17114587355) (lf 3178761)) (node (node (lf 1318945) (lf 1107960283043086344) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1071984262045827122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150666052578913616040) (lf 3244363)) (node (node (lf 8560118009301034123400) (lf 1107963581577723918) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8707854109071898083468) (lf 9445818464107210014896) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 9371648634557661675544) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134153036562613) (lf 1126007667169984532) (lf 134153036562613) (lf 134153036562613)) (lf 14564368585) (lf 139654890217658)) (node (node (lf 14429708441) (lf 1098989367538040865) (lf 14429708441) (lf 14429708441)) (node (lf 17114325179) (lf 1044926379994791974) (lf 17114325179) (lf 17114325179)) (lf 1810641) (lf 3375385)) (node (node (lf 125905424130181) (lf 9224443968341068857352) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147913) (lf 130855037943876) (lf 128106595147913) (lf 128106595147913)) (lf 13429788193594314407980) (lf 3473761)) (node (node (lf 12684992677) (lf 9529868302) (lf 12684992677) (lf 12684992677)) (lf 122609439695047) (lf 13724918087124272185396) (lf 878288799225069596))) (node (node (node (lf 112711552868493) (lf 9297969746852769595420) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577388711) (lf 15838576660) (lf 16577388711) (lf 16577388711)) (lf 1126021967399051466) (lf 9445872513899808129212)) (node (node (lf 2080612379) (lf 8707502788712033533960) (lf 2080612379) (lf 2080612379)) (node (lf 1548473) (lf 130853024677926) (lf 1548473) (lf 1548473)) (lf 16443547845) (lf 3211559)) (node (node (lf 1035923583082487942) (lf 7305658327697637818380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1486237360290627659) (lf 8781713137456840015942) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 62129856929871) (lf 3178861)) (node (node (lf 11879702671) (lf 9002920913168100835342) (lf 11879702671) (lf 11879702671)) (lf 7583965257) (lf 13798732086666477846614) (lf 954870335466537012)))) (node (node (node (node (lf 882795696314450053) (lf 7822104113566684741648) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16174686383) (lf 1044925280483049492) (lf 16174686383) (lf 16174686383)) (lf 120960776315076) (lf 113643749955257345633878072)) (node (node (lf 113811198713999) (lf 270356) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 10335174682) (lf 1531963) (lf 1531963)) (lf 14832803997) (lf 2105599)) (node (node (lf 8117414157133615939724) (lf 91268592222216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172895966150788) (lf 13556596786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621361843598065704) (lf 3227973)) (node (node (lf 128104447402121) (lf 135249326424076) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 134156391448686) (lf 130305886871749) (lf 130305886871749)) (lf 1974385) (lf 3277175))) (node (node (node (lf 1188989886728962057) (lf 5829873772398985314328) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 31339638579237) (lf 130849266090004) (lf 31339638579237) (lf 31339638579237)) (lf 5973401685) (lf 68727732068411)) (node (node (lf 7674638256168252850312) (lf 1056818) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091067) (lf 127554355527716) (lf 16980091067) (lf 16980091067)) (lf 14967038111) (lf 3178765)) (node (node (lf 270353) (lf 111059801817096) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 1099008059235991602) (lf 57729259987013) (lf 57729259987013)) (lf 8255299691) (lf 3391821)) (node (node (lf 1425580) (lf 90169483231246) (lf 1425580) (lf 1425580)) (lf 61028331806791) (lf 7986913395) (lf 3359103))) (node (node (node (lf 7379454317793767399558) (lf 6862900447727854010392) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 1062958370958917652) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 2072701)) (node (node (lf 117658348617862) (lf 1071986461069115425) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819226783) (lf 7453367402570055188518) (lf 12819226783) (lf 12819226783)) (lf 23757471850) (lf 3522841)) (node (node (lf 1026915284316102788) (lf 882782497342128140) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595131529) (lf 111063962566726) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091565) (lf 3162467)) (node (node (lf 15906349229) (lf 1098956382189010958) (lf 15906349229) (lf 15906349229)) (lf 122609439694991) (lf 1135043461982748884) (lf 963877533110681628))) (node (node (node (lf 774704907479523460) (lf 9297969753449839362088) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655833) (lf 16778215444) (lf 3825655833) (lf 3825655833)) (lf 1126021967331803290) (lf 115457138711701987074490430)) (node (node (lf 120409073901723) (lf 74770146295816) (lf 120409073901723) (lf 120409073901723)) (node (lf 1614019) (lf 8781713119864653971494) (lf 1614019) (lf 1614019)) (lf 16040927463) (lf 3424553)) (node (node (lf 26940786663461) (lf 9224119711366920847372) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 134153975529546) (lf 120410416455883) (lf 120410416455883)) (lf 13503584177088541573166) (lf 3211631)) (node (node (lf 16040452263) (lf 130851414065166) (lf 16040452263) (lf 16040452263)) (lf 16174948559) (lf 140204444672231) (lf 927848737836482614)))) (node (node (node (node (lf 13355786375) (lf 9297843639466133225488) (lf 13355786375) (lf 13355786375)) (node (lf 16174686377) (lf 909818389160312852) (lf 16174686377) (lf 16174686377)) (lf 1761367) (lf 136905775456473)) (node (node (lf 927837190414786694) (lf 882795691481792545) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16845873339) (lf 91270471270436) (lf 16845873339) (lf 16845873339)) (lf 1826911) (lf 3219847)) (node (node (lf 10671579279) (lf 882780298319118344) (lf 10671579279) (lf 10671579279)) (node (lf 179226167279687) (lf 1098989367538040882) (lf 179226167279687) (lf 179226167279687)) (lf 136905372803273) (lf 3162439)) (node (node (lf 128105521160357) (lf 78068681179150) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 137455329034356) (lf 130305886871693) (lf 130305886871693)) (lf 111225898279994892218925104) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 7379400274593406222360) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412501) (lf 891820483057057812) (lf 64324987412501) (lf 64324987412501)) (lf 8120901717) (lf 69827243630651)) (node (node (lf 417819) (lf 1062957271447273505) (lf 417819) (lf 417819)) (node (lf 12684992669) (lf 135250937036836) (lf 12684992669) (lf 12684992669)) (lf 761889) (lf 3326221)) (node (node (lf 1319057) (lf 127552476479496) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485877768) (lf 1126030756914511922) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941613) (lf 3359063)) (node (node (lf 26941055082509) (lf 7305658328797149446158) (lf 26941055082509) (lf 26941055082509)) (lf 61029271330891) (lf 7986896947) (lf 878294295977984016))) (node (node (node (lf 1206988891270283277) (lf 9150296712871999160344) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 65425170161703) (lf 13556596756) (lf 65425170161703) (lf 65425170161703)) (lf 67626072629275) (lf 114852675792886373586534460)) (node (node (lf 1253401) (lf 630578715964833800) (lf 1253401) (lf 1253401)) (node (lf 499745) (lf 108862791794726) (lf 499745) (lf 499745)) (lf 15436906690) (lf 3473695)) (node (node (lf 30239724216359) (lf 1044912086343385100) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 127556637229126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127393965) (lf 3309923)) (node (node (lf 130304812884109) (lf 7453376396575170412558) (lf 130304812884109) (lf 130304812884109)) (lf 8191291231262545068174) (lf 1135041811574325428) (lf 981891931754414110))) (node (node (node (lf 918828892453707908) (lf 891789696731193356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639513) (lf 1108013059601661972) (lf 8120639513) (lf 8120639513)) (lf 6241820749) (lf 140204578824383)) (node (node (lf 119859250954395) (lf 1044909887320129544) (lf 119859250954395) (lf 119859250954395)) (node (lf 46734412161093) (lf 13153894450) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3457325)) (node (node (lf 57727112241161) (lf 9395650572) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 8781713139655863271498) (lf 1679437) (lf 1679437)) (lf 132507192058063) (lf 3408241)) (node (node (lf 105015105872015) (lf 8781695092272004923406) (lf 105015105872015) (lf 105015105872015)) (lf 14027432081) (lf 136905775440055) (lf 954875284275494988))))) (node (node (node (node (node (lf 13020217476) (lf 5756068777307456864272) (lf 13020217476) (lf 13020217476)) (node (lf 3288719377) (lf 9076897040647423164430) (lf 3288719377) (lf 3288719377)) (lf 64327403610181) (lf 1144050661371592886)) (node (node (lf 1216014782356914191) (lf 882783596853862414) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622761) (lf 1099009158747635732) (lf 12416622761) (lf 12416622761)) (lf 8389369885) (lf 9445881521099733975230)) (node (node (lf 85837127663781805736280076) (lf 1125974681820758024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 13288128562) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3359035)) (node (node (lf 101716168335525) (lf 1125976880844259340) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 134155988795496) (lf 59928551661581) (lf 59928551661581)) (lf 131407143362735) (lf 3178869))) (node (node (node (lf 1630343) (lf 6641584550441164013584) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 1125991174495322132) (lf 3959857203) (lf 3959857203)) (lf 14564384967) (lf 136905641107641)) (node (node (lf 82209907429036952849072136) (lf 882796790993436705) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548349) (lf 1125990074983792676) (lf 1548349) (lf 1548349)) (lf 6376054815) (lf 3482023)) (node (node (lf 14966579343) (lf 1062924286098292744) (lf 14966579343) (lf 14966579343)) (node (lf 7896134315035445444742) (lf 16375513138) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8855486620552901755048) (lf 3490121)) (node (node (lf 8560118009301034123428) (lf 1062927584632930318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8707800064226900869260) (lf 132507057856721) (lf 3309947))) (node (node (node (lf 92919001391241) (lf 8855139800492854706200) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702859460773) (lf 1071964470836232212) (lf 134702859460773) (lf 134702859460773)) (lf 14564384969) (lf 139105067032763)) (node (node (lf 46731190542357) (lf 1062958370958917665) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 891803990382493734) (lf 12819325111) (lf 12819325111)) (lf 1827033) (lf 3326223)) (node (node (lf 160532187643941) (lf 137448081276936) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035271) (lf 8560199085085080240196) (lf 128107132035271) (lf 128107132035271)) (lf 62129722466349) (lf 3375457)) (node (node (lf 11879686309) (lf 882783596854001678) (lf 11879686309) (lf 11879686309)) (lf 114912858300615) (lf 68727597867061) (lf 927848735823216664))) (node (node (node (lf 95117487743109) (lf 7379409283991684235292) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819292327) (lf 1107996566926999572) (lf 12819292327) (lf 12819292327)) (lf 122610245001371) (lf 9445872513900345131228)) (node (node (lf 14564139161) (lf 7453124191697502322696) (lf 14564139161) (lf 14564139161)) (node (lf 1564861) (lf 9224281855247157641254) (lf 1564861) (lf 1564861)) (lf 16443613413) (lf 3309861)) (node (node (lf 127005338427527) (lf 90169349013516) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 137452242026566) (lf 1663051) (lf 1663051)) (lf 1135037413527748780) (lf 3309929)) (node (node (lf 61027123585039) (lf 111060204470286) (lf 61027123585039) (lf 61027123585039)) (lf 5436465229) (lf 69826975260727) (lf 981891932828155950)))) (node (node (node (node (lf 11074117765) (lf 6641512492847125954576) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 1071941381091704852) (lf 11879702701) (lf 11879702701)) (lf 12544308438262711230484) (lf 66528440393833)) (node (node (lf 113809185431687) (lf 1062927586042937358) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622825) (lf 91269800181786) (lf 16711622825) (lf 16711622825)) (lf 14832853149) (lf 1056893)) (node (node (lf 846764701413228684) (lf 9002749773083725561864) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7822338331541218279556) (lf 1098987168514752562) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129453998121) (lf 3547567)) (node (node (lf 128104984289447) (lf 129751768203276) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 134156257230956) (lf 130306155323595) (lf 130306155323595)) (lf 1080995317645164718) (lf 3342709))) (node (node (node (lf 1188972293469110281) (lf 9297915697060171284496) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7718002739) (lf 409620) (lf 7718002739) (lf 7718002739)) (lf 16577650887) (lf 2056315)) (node (node (lf 114908697043081) (lf 111059332055090) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107381) (lf 111061680865316) (lf 12685107381) (lf 12685107381)) (lf 14967070879) (lf 3211529)) (node (node (lf 270367) (lf 1125974681821003784) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 1099005860212703282) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 3293515)) (node (node (lf 8560118009301034107016) (lf 1125977980355641358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1695823) (lf 9445818464107209818288) (lf 3441021))) (node (node (node (lf 7379382255801213173892) (lf 6198817661073102192664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134152768102564) (lf 909835981346619412) (lf 134152768102564) (lf 134152768102564)) (lf 16711885013) (lf 1144052860663316666)) (node (node (lf 14429905049) (lf 16375513121) (lf 14429905049) (lf 14429905049)) (node (lf 12819292335) (lf 1062940778772709414) (lf 12819292335) (lf 12819292335)) (lf 1777873) (lf 3408153)) (node (node (lf 125905692565637) (lf 78074720927756) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035269) (lf 134153572876356) (lf 128107132035269) (lf 128107132035269)) (lf 13429734148749316948012) (lf 3490145)) (node (node (lf 11611185293) (lf 1044913185855258638) (lf 11611185293) (lf 11611185293)) (lf 131405532717255) (lf 13724936101522781667380) (lf 900827138327379996))) (node (node (node (lf 95118293049477) (lf 9150539909450900865052) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311014) (lf 15972810772) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 999920078253801626) (lf 9445872510601273245884)) (node (node (lf 102815008792731) (lf 9224011622776840503304) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 134151559610406) (lf 1548465) (lf 1548465)) (lf 16443547813) (lf 3227943)) (node (node (lf 1035927981128999046) (lf 7453232280287582666764) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1486246156383649867) (lf 127556905664586) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 69826572574799) (lf 3195245)) (node (node (lf 16040468655) (lf 9224281842053018107918) (lf 16040468655) (lf 16040468655)) (lf 7583965201) (lf 13798732086666477846582) (lf 981891933230809140)))) (node (node (node (node (lf 9597689991) (lf 8043465042451602014224) (lf 9597689991) (lf 9597689991)) (node (lf 11879686313) (lf 1125990074983677972) (lf 11879686313) (lf 11879686313)) (lf 134155184308437) (lf 136905775554793)) (node (node (lf 113811198828687) (lf 1318932) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924949019) (lf 1125984577425653786) (lf 67623924949019) (lf 67623924949019)) (lf 16980353229) (lf 2105597)) (node (node (lf 990895282853224588) (lf 8707610875103090622472) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630279) (lf 1044946171204288562) (lf 1630279) (lf 1630279)) (lf 136905372803303) (lf 3260741)) (node (node (lf 97318121808009) (lf 137448349712396) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 135255903092846) (lf 112713566560397) (lf 112713566560397)) (lf 62129856946281) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 6198808653873847435288) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538661834789) (lf 134148203626516) (lf 33538661834789) (lf 33538661834789)) (lf 5973401673) (lf 68727732002875)) (node (node (lf 7674638256168252833928) (lf 2105394) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058221) (lf 129753378816036) (lf 12685058221) (lf 12685058221)) (lf 17114587343) (lf 3195149)) (node (node (lf 1319071) (lf 8707773004689676255240) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 1108015258624950322) (lf 40136939708425) (lf 40136939708425)) (lf 7449960523) (lf 3391829)) (node (node (lf 1523884) (lf 9002749776382260445198) (lf 1523884) (lf 1523884)) (lf 44535523106831) (lf 8255348851) (lf 3383707))) (node (node (node (lf 7379454317793767399556) (lf 7379409281792660979736) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 65424767508519) (lf 1071965570347876372) (lf 65424767508519) (lf 65424767508519)) (lf 16711884953) (lf 68727732084845)) (node (node (lf 117659959279768) (lf 1099008059235991585) (lf 117659959279768) (lf 117659959279768)) (node (lf 17114325167) (lf 107763280150566) (lf 17114325167) (lf 17114325167)) (lf 1892581) (lf 3391773)) (node (node (lf 1026919682362613892) (lf 891789696731086860) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107132035209) (lf 8560199086184591867974) (lf 128107132035209) (lf 128107132035209)) (lf 132507057627309) (lf 3195235)) (node (node (lf 15906218125) (lf 1125977980355887118) (lf 15906218125) (lf 15906218125)) (lf 131405532717199) (lf 1135043461982748852) (lf 1135014318951071772))) (node (node (node (lf 918820095555379332) (lf 9298077846437966217268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639543) (lf 1062977062656868372) (lf 8120639543) (lf 8120639543)) (lf 1810525) (lf 140204578889967)) (node (node (lf 102265185861787) (lf 882780298318872584) (lf 102265185861787) (lf 102265185861787)) (node (lf 1630403) (lf 9224443984833743274022) (lf 1630403) (lf 1630403)) (lf 16577798375) (lf 3375405)) (node (node (lf 31338833174565) (lf 882782497342373900) (lf 31338833174565) (lf 31338833174565)) (node (lf 113263389532354) (lf 135253487173706) (lf 113263389532354) (lf 113263389532354)) (lf 13503521126143666798638) (lf 3244399)) (node (node (lf 12819226767) (lf 134149948997646) (lf 12819226767) (lf 12819226767)) (lf 14027448465) (lf 140204444672215) (lf 954870335600754742)))) (node (node (node (node (lf 1171591) (lf 5829873768000938803216) (lf 1171591) (lf 1171591)) (node (lf 16174686353) (lf 11140382740) (lf 16174686353) (lf 16174686353)) (lf 65426915254343) (lf 136905775456441)) (node (node (lf 927837191354310790) (lf 891802890870751265) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819325083) (lf 909817289648783396) (lf 12819325083) (lf 12819325083)) (lf 6376087639) (lf 3252619)) (node (node (lf 12819095707) (lf 891787497708077064) (lf 12819095707) (lf 12819095707)) (node (lf 179226167328839) (lf 1126010965704917042) (lf 179226167328839) (lf 179226167328839)) (lf 136905372803241) (lf 3211591)) (node (node (lf 128104447385737) (lf 882783596853755918) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 137455463252086) (lf 130306155323589) (lf 130306155323589)) (lf 132507192107241) (lf 3506553))) (node (node (node (lf 92918464454789) (lf 7526974227183351070744) (lf 92918464454789) (lf 92918464454789)) (node (lf 64325524299813) (lf 909834881834975252) (lf 64325524299813) (lf 64325524299813)) (lf 5973385241) (lf 114248139091603013227069498)) (node (node (lf 1946361877) (lf 1071964470836232225) (lf 1946361877) (lf 1946361877)) (node (lf 16980091053) (lf 137449960325156) (lf 16980091053) (lf 16980091053)) (lf 729121) (lf 3162383)) (node (node (lf 1351717) (lf 129751499767816) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 1126034055449444402) (lf 114912455614661) (lf 114912455614661)) (lf 68726792478797) (lf 3424599)) (node (node (lf 33538124849165) (lf 7453232281387094294542) (lf 33538124849165) (lf 33538124849165)) (lf 61028197556239) (lf 8255332403) (lf 981891930814890000))) (node (node (node (lf 1207006483456327693) (lf 9297870665461944008728) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11437512784544570728498) (lf 1044946171204288532) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 138003542139083) (lf 139105067245805)) (node (node (lf 10330573028833030774804) (lf 630578717978099720) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 466977) (lf 9224263840848648126502) (lf 466977) (lf 466977)) (lf 15906709733) (lf 3178789)) (node (node (lf 161631296618535) (lf 1062926485121302540) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560226109437932765320) (lf 129755660517446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135039063399366860) (lf 3342691)) (node (node (lf 8707709976289488437388) (lf 108861181181966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8781587041621250719886) (lf 2023543) (lf 954870334661230632))) (node (node (node (lf 1171471) (lf 1062926485121409036) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 1126027458379579412) (lf 12416639157) (lf 12416639157)) (lf 8389369941) (lf 140204310388959)) (node (node (lf 119859250970779) (lf 1062924286098046984) (lf 119859250970779) (lf 119859250970779)) (node (lf 1459212463857270853) (lf 1044942872669356082) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16040911047) (lf 3359023)) (node (node (lf 57727112224777) (lf 1044912086343630860) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 9224434997425697816650) (lf 59928551710789) (lf 59928551710789)) (lf 140203907735759) (lf 3441009)) (node (node (lf 131403384938639) (lf 9003056021156922195982) (lf 131403384938639) (lf 131403384938639)) (lf 16174948553) (lf 136905775308983) (lf 1135020368882270286))))))
set_option maxRecDepth 524288 in
private def p24517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b634d85ac8b571a6c2d5430f85ea0c3a18ac2f506290c3617a830c86570bdc195432785ee0c9a194c2f7065103a609d80e886f30be41bc466f8d2e19ba316c6990c591a2e34a868a8c571a6431546298d3218a2095c13702551a2634a86888d0f1a5434346858d2a1a12341c6950d0519b634b866c8cd71a5c33546698d2e19a2333c6970ccd0d8609e83608e1b0bd463346f58f361bd2172c2e509861d4c3864cdd823a026a5d2c17b02c11dde3bb8b9f0b7e2ca23bbc5bd0b762caa1f2c4d5174a1dda1efc3e509920f7a66dc37f0601336629b836e8dff1edc37f4cd78636335638f86e08f4f1b7c0a247558eaa13521bdc2f906f603d404f472f801a0d8a321c6430f4e1cba669c1d7036d3346628831c807f06bc01f8098999f07cc64e4ccd804a036a665c1f3004205c2664c2a30371314e629831a998f31441804cc581460222661c2f909b9050e11d81429983095420e8c9a8d8f1c2c3634c07980e058a362c7450d892fae00d8bea997f05f40b047958ef21e5265ec00b197700740034cb98036001a5e5c37f17951bb60b186ed0f461b840a44cb780ce077a620c1490dbf135462086de996b14bc3ad4cb3863e15dc5f3ccb10e411d662db85350cae2f9c3208bfd0eb1329e653872099631e4c3bb47a58a6a16ec33987a4995f2e8c3894cad8e220c12655c37d0abd32a629c845d06e51e96321869f8d3e1e925d5c5351755328e00f8ca2994f1e4c3bb8578994b1c8c18f4ca3823a036a38cc745066a1c64180475b8eb61352650c00d17c1327e5ee8160993b007c08e809e8eeb1e8c3ba4c9b97e2058a64ccbdd02c51d7e3af84d48eaf1d5c26a4c97883a0c7a64ac11d01fd324e0048be09923136c26b801106212ea619a830080af13545d4831a80ab015c0008054991f0af408b4c8d843202ca3bdc5370aee0dbc5e0877a991712b43454c89896610c21b0c403043e02d21afc35f099e0d82643c2c10cd930be1f88c2e990b00240884c8387f2122c268459b8d26166a640c4010165174e2e984930cd5045e09c811681af036c06b8019051203a2633c00d09c6319a63fc4e9062131f6274831498f7111c25883f309a131e600f80988de71bcc0b04c7783e606e2364c3430d911b5e36b830298eb002c0034c73801e001a638c4f50a490386063848101c11b2e3c287510d951ece270874d89ee13721a2c2f7001a0d14188465d890e0ab432e81050db31ecc3a886d88e7313e41b2470589ce1582369c4ed09b91b3e01c8006862713c418940e182660382364c4e30a451aa6099879f0d521b4a355c6a90e711a9e35587048557171c15540a5898602943a681098d4e1b22070c0e10d9e04223c8c7a30f2131be27785d6988b31141814c6d89de055a369c6d301bd31ae012800698d3318c1804c6786aa0c42632c30518c731140a34c618036317e00480068efb2ea426a46f98efa1be25e4c4d517920dba62ec021000d1e0618086d7988a0512367c6d70f5a1b3a296c6a70f0114ae29684d70a55316e0058bae98b3067c0aa4c57804e001a62ac31d18a70c0c628cbb30e390aae155865c989f1e5c3d5c7ad0f5531361828c4b8e3631265f28148988f2fd40b04c458dce1ba63a287188d471ba435183049887141c26e46d58d561b52388c4d50e2231063d08754987f13f42c54c3d89fe0cb261dc11d01f130e60af8bef80661bac356c7a10d591bce3798bef063930de013832c984f09040a4432d85ee0cb23dacc2702110d761f980070f320bd41ae47378e6e130a33ac4c30cea1ed43a34c3582720acc16382f298530bd41f984ab186230a42688375089a0c52619c30709220e922d9c69b0b6530c6244848b062930be1ba83dc985b165c2bb4c2987e630a426841a5834a06bc27d817098570bd41894c2986820f723ccc2f70646001a3a9c6ab0ea51a963528798984f130c36b87ad0e911cde3a487ad0e6d1d3e354874f0985309626383dc8f6b1edc3da4c2388a618aa610c4e30625307e42f85c710b9307627d84dc9837137c26e4c19856e085c1794c17892e19ba60ac029000d304e1dd8b428f4f1d143d34bdb89aa2f6c0af4c118116303e3618720981b2e8c3954c0b89fe1372604c4fd09b9301e0458c058dde1b0e3c986c298070be41bd4c018cee13f430547078f6e1c1a5ffc6170c110c9617b83248ceb1a3433a477d8f5a1df25fec7930f492fee27784dc8e7b1edc39e476d8f421db25f6cbed06351c8e3a2872297f3057c5fbc14717eb2f3437546a38d461c6a5dccbb906352fce35186f297e31bcc18f8bef8d461c92360c7a30d812fb639187450de12fae006800697d300345d74bc5978a1352396c7930e592f9e29784d497cb1a8c3744be385f200441cb831497c300640034bdf8686148a5eec4d517b71bb43d1875697b30e542af4bd782f6051a5eac1e502c52f4e19a831a97a300440034bcf87062f2a380cba30e012f363d086de8d6b1e8435a4bcb8a661a86350837097932e943964bc78156005c04e4bc58eba2f041b94bc3976a0c025e0c7450e5d1a8639784d50d421d725dfc023000d2ef61dc837317770c7c5dcc71f0e552ede1b88305176b1ca45d9c7a10e212ec600f8006975f005c0034bad86fe0c125d5c4d5063e2ea63ab871f8f461c7a34fc69f174f1d6426a469d8d3a1bb40b14ba58f261d625d1c7a30dd9) (q (ReplayFast.packedGroup 6 0x386e15f855d0cd9386622b829101d1385e0be85151b72058270ac44708aa0362709c009022d22de01388b69c2313940a94e0f86a214a2706c4db09b21492705c1f51b4934961d08d249c1306d416481b69c0f13d42cf858e9c0b01f403b82190169380e2cf85629ad30e6c1bb4c838326098c0b7489b913635a263dc89b190530d644d8c7a9853226c614470f91361c3a268c89b18690bce44d84d084a3226c179424f84a20bb41274e018b6216ac10a8dff839606d26fec89b036a05b40b881cb05020bca2f5c5eb0af137ee1be8ddd875e0dda2a6c54d0a9606ec6ee4df98dd21e32624c5cf18921e3a631cc63060533ae2898ceb0a9d37de1cb870c9beb0f44601476599621d926f9c7570ec2345a6f8c0ab009d33a615181b68be31d843c8851519d217c23cec52d0f3937be0be815e9bdb004c0aa4deb8eda1ca26f4c5331791379e5e681468b8b171c2e28c649bcb0e045e443e5990a16ec1f24de3805205ba6f0c6e90605377e1bf83010dd214cc26a4d299a521542287c50f028937761be8ddb836e0de414a845b0c8137663b1854e9baf2f745ea4dd58d8a022a6e9c39706ed37461dd8bb89b9f00a41954dcd839e003c0aa4dcb8036002c0c480529b8b002c6e24dc9804e0ca236ec75d0ea9042608486dc9b8f05ec0af4dc5831205526e1c013000d370612081469b7f13a426e4dbd82f605146ddcbf502bd36e65f987689b6f139c26e4db58546334a6d9c33500ad36c608b80f89b5f14d426a4c4b98960c026d6c723063536ae0dd81449b530df41804da783ca057a6d2c1d70369368e2dc87548f571eac3a44da18e220c0a6cfc37508d922de217832c913722dc05d889a8ad715ac26a4d9d988e05126cdc7570ec214526ccc3b90a6e2ee65dc836e9b2f1acc3924d95831236423c0c3350f01364e1ce83769b23006c0b64cc7866a331a628cc510635331e663831a9b1f13ac26e4d8d8b121a2a6c5c2850c55362604b8d809b0f004c1884d85842a16ba6c1c02902e1360616a812a9aff012c14680e8864b113422283249afb165c6bdcd290a9d35e619785269aef027c04d8d75842602da6b9c3b906dd1cc635e87309ae3096c0b04d6f89ea1372675c1bb19d535b617782f1049935ae56380bb143526ce4d980bd139d35a615b820f05e5359e53780bb1649359627f83289ac729446b0c0bb160d357e05d8a6a9abb183c28a4d5b87060dfc4bb4d5987060dfc4b54d57843616ba6aac0bb1481354e00184dc9aa32e9c26a872d0e461dc26a3c4fb1a8d112e069844b0861353e35286149a9b0ce418d4d4b87760dba6a4c3f50651351e0c5816c99b70cec66d4d45850e06b26a1c19d1a8309146364d3f89f20ca2681c3551a0534b61bf8d2c9a7b00240594d3b8ca6192c15a866e9a7300240294d37850a18a269ac32f02e61e023b8c3bb0ee134ce05d895a8ee31dc418d441f8666107c18e4d3183c2058a643c3af190d34be2718343062134b667c84d5075e1ba46434783865e1e0a695c28f0c5134a63b687549a4f068c3144d2580220c42691c4ed062134865d983009a3f13ec68f4ca589aa0eec6524d1f832609840b74d1d87722f2268dc3fb0b5d34661fa85ae9a2f165c2894d1589c21372689c3550ea53446012816c9a1f00a467e4d0d8602018435e871a9a17009c196832b075e0cbc3d64d09867e0ca2683c4f906860ca2682c1790289340e006875299fb13e467e4d0187720c7a67fc3af1939095e12e825705c933f61a1832a99f71df418e4cf986fe2f2267bc71119b533d6224862899e70bd427184dc976b2ed41b74cf182fa2f6a677c17917b533b619a831c99d705cc0aa4ce984aa05cc0b74ce78c1e17325ddc3bb17760dba672c11d18f1338e122818718d91de6278877899c30ff405a47978f2e1eac32d4cdf8706323e05180608f071e0c1944c8d82fe0512645c17302d9321e1948c73865e0c0260cc2bf0cdd19863308650978707842ca858e8f6f07fc64e47b586fe1eb65e1836e8f471c543b185508f430bd4369479b8c1e1d5c3c885f08f2719542ca854a8f1713c418a4787804e0bdc6394783875e0dba3bcc01302b11dc61b7832f06fa0c423a8c2f718ad1d161c1836e8bdb19c42f6474187760c7a348c1310f69038621f80e08cbb04c432e42ab8d220aaa387c287183118563488614820f04c4083410582620412309c6910c2502a609a80a88b3b1a4c2ce40df8266037a32dc68f0cb5196634786588b331a4c2cc46db8e1e1b6a393c7510e811c2e3a887268d7b1c2c35e46b38e161aca35dc7450d751ac63a286b08dfb1e0c37e473f8f361cfa39ac7ad0e6914ee3db853a8ed71de43c547638f261dc235cc7930d711d863d187628d5f1e8c357475d8f421e1a3a5c7a10ec114ee3b5853a89ab1d7426a44c38e96130a3a4c74909851d1e3a384c2990b19cc29a857899030bd45e8411b825e046a053c135014d30be09c8c84984701bc6474697895630ba34ac6951915174e34b85d28d331a646114c7f8d2e321a63ec13d1919319e09e8c808627004c1894c3385ea31fa618c2f518f9308617a8c30982f0fe4619475385ea308234dc697182d02de09e80b6816304f405840b5827a02d2089c13902250c4617a8310816704f4059411182720442087c139021d045609c811486ef0be41bb45b18d3616c22d7c69b0b5d) (ReplayFast.packedGroup 6 0x19aa0f4c1e90dee07120edc00f03b605524f0c9e113fa0ee44f44f6585e20bbc124469787ee02d40598009000e01f400e86969ec7135c1c6831107e60dda3a4cc1b0cdd1cd602d81c487171d2439a838a9ec31d543ae85ce8be3183c2f84f5f89ea33ca1f2c53507c93d762cf84f50b193d6e1eb8c029eb308342cc45f38ce617ca7abc39d06f13d562de8ba69ea71a2460486869ea3138430b85229e1f138430b85248aeb1dd42ba478182f61e02654c5311e1d1e7e33786508f2f1e7c30a473f8f2e1852261c4c30e7e1092321c02502dd0a5e29b829708ba32a433986429dcf3b9c1794f4f841e077a330c48b0cc10d9679f836490cf04c409a812f103e01244334f4d866a33ea7a5c1f302d93d260788f47891e045269cc0b31a7202d27a2c0731d2102de10c80b69e87104420982f29e830e541bc4c7b83f606e261ecc3d18f6359279fc32b07e60cb279ecc27048213542a0c5410b9d3cee15b82489e7331f41fb84030b213cde1bc83f118053cd632f86509e671d843704f3187ea16c2797c4bb0d0d3cb60fb81ed04a13cae2ea828b0bb91ce626384c9065a1ce41934e9b89d63a6a728c2c702b239446364f2986020dac18d4f278a5e1d52792c009175d3c8e70e84ab06f13c8627b8cf28b0b197c27386510c9a137416b85850d293c7e1508eaf0ca53c7627c834309c6149a78dc1c102892fd65fa81629e3307846424c3f8cee30fa78bc50103ea163a78ac13d026e3c4e01183d1013536ee0bc8dbb1a093c4630b85d69e1f195c2db8d288cb70ab432d4f0d89c2185c2944f0b97662f3418180c9028d3c261ce85650c8e0de2759c3f71d653c1e143827f02dd3c1600781db02b13c0e64a8f0181ee3bfe24781169dfb0d3400e83289df7137c6b74d0d870234325e9c3c517a535ce29b8d729df3084410a8e0c8b3708341f7859a8aff0bdc17c857f07ea0f6a77bc4d90baa176c15d828704a13bd616a84bb0b021a2a779c2f705f212c41ee84cf08613bc617a82f7099613341ad4eef85ee111c2184eed85ee0be41f983dc9dd70bd417b84c9098e0d6a0b2c281042205940d6461384fa184a774c01901b532461cb8c909dcf1134222832a9dcb123c23845d38576174a771c6e90ecd3b861e883769a933a046a485b09c6f085471e8e811c6d3b7e74085b10806014276ec4fb0a4d3b6e28284dc9db30f5c1bb4ed78d5a00ca76ac02504ce05c2769c40101693b4625583e29d9f05bc167827f113539d627881569b97006c0058dcb05120a0c73a81569d9b073c0db4dcb809a319c6e5436586ca0caa4e4c9c91d973b2c1df83c516093b2e58d83bb16193b2616c84bb02553b1e246866c9d8b0fdc05b4ec3830e0a24141815102a6000473a4ec18cda177273cc1c71cf138460f581b11c213afe0db81b9039a071c750c1f104a127264e989c90772272a73cc1cd09f6062c27281b11a8e05ac00082c702ae09fc1284e11831613940da81b71cf238440f8827f1d413ade0e78eb69d7b0fd471e81b5038e07442d94ebb83a213ac2b14eb989ca1d3275bc1b5036e38246e64eb589fa13dc7004eb3842602540594eb1895a19243434eaf85ae0b340dc431388a6113c1894e47859e391a6c6c2d71b193a5600984f11d293ab615a81b68f171e2c1bb4eab89520bcc223844506253aa661a84b106261114179478b802613c43c583791b0e1134255848907e60bca753c37718060ca41968c7b895231ea752c5970a9d3a8e1c083009d2707442758566896b12d46c04dcd801e073c6e68e851d260562750c2af04a13a7e32b85ce9d3b07840da4e9b80023a560db81b502aa056474682af1d293a4e1578e92976b0e045da83049d330a8c07e4e97836e06d474ac2c91d2708441284e918932045a747c495022d3a360ac828702a93a2e005819b02a93a26005819b02ad3a1e19d83009d0b073c0078dcd050e056271bc0291c6d3a0e05180329d030ffc2d84e7d8016062473e41ff804214040ff817095ff2c2419b8afe9cff12441794e7d82aa0adc0ab4e7b885e036273cc18b09f60554000816e9cef07340db4e7589ae05ba1d5c3f107c10e9e1d584cd074d39ce302860b089218b2738c4b70d111ace359871a8d7f1ab435f410b83a6042c03d4e6f866e0c026c6c4b71b1939b614680d29cd7006c0c881689b07141c6c14e399c72145272ac1f30042140472a8c769cd306e415881b49ccf07ac10d81b49ccb07d40da4e63832a364263dc44718f539861df83729cbf0a8c07f4e5d83aa396e14e81b69cb3075c669807b056603cc0894e578a0e00a40dc8e5582da394e0da82c71ca30a047264e4f837239340da46ff83ea140471782cb036a00940b8816d04c2393237bc6ff0ded393610b82b104a1392e20683029c9305a4723c2c70371390e0108e42827704f409d801b001606240264e45827a04dc721c1f3013122de28188b69c8315842b182bb1c7f125c3354e3d87ea160c10a85b09c770cd4289831b1c731c8c3b34e378a0e0ca271ac4d70ace38ce2b08e3187f616c2717c1f5037138b625882f29c5713f433b86028d6f018401986af0d6d32de10c8cb69c532e8c38f831d0bc60582713c0b71c4b084c0da4e238bfe34da710c4490c55171e27a8d1484f709ec2e386128417082c2cc460189660b4c30086869c3f06e40da82b10432077a70ec39506ed))) (q (ReplayFast.packedGroup 6 0x160c2d7488d85ae1a22444c2150a55199e24686668a7f07d473441d983ba0764128441f8956382c72c83f707c501ee03d89b5111a27dc01489a5083e14fc26f8889111e279a444c8890dae364c4fa83c70a6a23b44fd48ef83760a540db48ed83ae334c7008f08911b01ec4da89df111a279c28c89f309be27c419a83030dd21354447c5371c1627d2446c9df13ee269420f888d0a7f09044f9852f0a7e27d4182871b17ca223a475cbcd17661d740a383030a221732447cc2703763992372c1f502d91b5e1e78c03187a0dda2a6c28f0c5901ee7ac807a8a8714d44d7438b8c1e19cc2f742ff866e0c0a03dc07b05fe26d44fa89f713ce14dc20f89a485ff01ec4da82ff13ea27dc4d2838b083f09043ad84d50ebe21cc3b586e917ca27cc2e68303083e37022a0c0270692109c195438b8a5e0e2c4f9441f8a22137c4f8438b89be364c1e38f57073a334c0eb8da51c02382410085651e120bbc37b42ff93be27d41c5852f05fe27ca1c5c4d50dd20c0c19b854285ff0e746c98f5709560f8c26683f71cb107a6244849106f101ee7ac81e9136a01ec4fc89c113ee279c28c89f309be27c40bd89a5048237042a68ce683d307a44ef888913a107a64da807b1eb207a212ec3c907220dda11fc71d063907a64e0838b09be223420f81e913fe05ec19a83030e261d8475041e989be08fc29e85690a8214e40f48a0319a60a8c4d941e982f60cd46b481e911dd08fe4f48c3f11dd07a636b82ff047e09740f4454189aa1d5c37487610606150419b86e4911b137c6c983af18a60cdc19a86e5884223aa2a0c17b066a357220fca07140227b46b4438b93ee27041c5841f137e14644e5823b0a81107e26a86e906060cdc20f842111d9107e28c86e510e50e2e4fc838b083e1084476833702f20c0c36b871303762e8c3c6c1b503c2057a241c33718a9108626c8c92883f10843748305083e090429f44218dce1e3479e89a4883f0c1429f823b13390e2e1b3875b09aa32b43b587230dd226c420f830308420cc45fb88730b9e223c446848307152fde11d8241133927b612089ac93c705e4682815f13bb06ec74e49d1879e0ddc6018027187926c639186e91ea101ee03d89b51382137c6d289f703c226c243ac60d1c55106e00e834d065501ee17d84f310ea01ec4da8f59083614644dfc9d10176269a20dc4d713ba27b44df89cb0476106c4e1c42f11cf009c195441b865e0d34631817911cd106620d84cb083126de151865290eb01ec43a84df13c6270c4f689b713fe05ec19a8bf7187f07846d24bf797b6057c37887230dd23ca24f1c8751382137c6d281e1136a26c64f889cd02f6371c11d8bf691df0cd46e38caf060521d603d89e710ea14cc4f9487589aa1ba44f9837f1cde150e26c8c9311d1150629f83050e361c5c5f2876b0a82052229fc5430a7e3122439c75b0ebe32b43b58be50b9e15240a446e58476272a2e2c6570aa115363b586e48a3314cc1bf8cac80f726c44e689b513ee08ec4e082fb00f619dc72d8f6d1a7613cc4ef845f079e3bf43378377187e23a41be851b0a3205e443985c510e901ee4fb89b505f601ec279807b0f1227344e0823b0a9a103447788b713bd23be1e789a08a9b15341e783771dfa0df41828c650e2e05e43b588ed1d3e23ba2a6c9e513c6195c2a64d6982f60cd463149b1938226c44da82fb00f613cc4fb807b139a08ec7b883771ad20e443c4837706fa08ec3af84d517ca2fcc374814702920c040b981bb065e06d40f0816304aa22247b9867f0b020bcc30e852a9ee7135c2c585190c093dc603d8789075e135c3af84d517ca2fcc3918149063e06ec20e81b503c216240b182550c1526c633b8d3b139a11ac05e89b08f1327ec29889f28a9b173c3c687890f1e1ba43b18bfd17ca0c142a68547029101ee102807a9a773d5c69d4f6d99a6364c6d281d70b063c2269dcd3b06f11a5e19b817918c501ee1ce8cd31b4a3d5c0eb869700f60b2407982a49cb7074c72d4f6987360bca7acc9a5081a27da34bc2ef05620acc03dc4d906f20ddc34b807a9a770e6c69d4f51863e37ec1824205839207bc0da41e9840a07a22f8c5b50be135f62978d7c9be714bc6f94cf98a6633e239ac4911ed908261048734852f16f414b4dcb8312372a728c4ef1ca13aae17a8eaa9b9b0b246e64ea985ea3aa2673c5b519cd3d2e27a8f68861f0fc41874f4589fa36da791c3951e4539260f88e489c4f02dc7134e579cae360a707c4e31c1d37c60048df08cbb1a3c32e4f0f87de3d6274dc4f71ea1395627b8f0e8cb7121c32d41ab80423d2a0d4c1ab05e206a2641c1d11d35184e221861283ff39540ff46ff89ee320a09bc1370dfd27f601289fc83b713ac0ed4f2f857a3d122bfc4b70afd3bf627c8efc9e0b13ac7824eb185b23cba6e7c5071b9d0c4e17a83129c4711247114d2589d2349270dc2cd1d6135fe24b8e1a88ab11546bf4d8789e2361a68fc0251a3d308e24a8c2298ff126c63f4ea1866a38a428a436b86760c0a17fc33502c21bc45d187230dd21d5c18d836b05fd06160b78171030e06147504f6f87ee02ca7b6c415099e0eb27b5c2bf092619b2621c2f718853da62cf8524848f13bc1238152861f133426783f306220c3c2f9c4ed082d11d62dd85f288e711d426284729ecf32c437749fd8a0a09b40b846f7891a) (q (ReplayFast.packedGroup 6 0x14040b6503d9d7a163281dc1ef04a140e62738c429f9f00a47228fce8c97197c3255037867605fc7415035991a016c019503382f6367268ec34d0a5107f61ff8d56832713ec0d580211c8a07f40c98d1c9ca700847228e52831713940c549e989f606544f4501b89f6406a818c19f0016055a817c4f71dfa0d347ef502d800600140c54b598a5e2d62815c2f918b93c560118f149fff3ffc81250298cbe159a616c59f0a452f9e6168be70635409e0e8865f0ac1409638f8ba3063635e40af501b9c8a07cc63b81ab036a0a840c98e4c9f070cd44ee87230dd23e0a73ec1bb00c504ee73e813b031237140e3901aa0470744674502183460a4a383c7070531407e19a817b0de54076222860883fb09a40fe8170a037392412850198a52281610e85ae93df281429b89eea02f0cd46f089dc831713ec0c550158c2e175220fc41f1ead277637386f113b9404e5f989dc954b2a9429a8aa695a32b4c29a8ad0936f26dc66450119b1a194a559c65f0abd2ac655985351561403e29b8539167940360ea900b853606da804c65f1e6a193471a82eb0d29401e2cf85269fdb197c7f64d7982e635e2802c2d90d153fb62ee85d703d23fb2801c1d7073a158a800c6650bb111d629a84749fff16542bb4fd38cbe3f4c79a4ffd8cbe17727fdc25b17a93fe60f08e0692e70e044b94ba183a2399255fcaaf0a722afa5bfc48d0abd2df65be85390a6e2e825becb7f0a6a2df27fbc5350a72298a483c9070a7223e27fac3c7079a3fc41794f8184663e042ed4fa98a063ea27f9c49508293fc61cc846106f13fbe513853914393fb622784149fd716f457846e38dc605127f4c1bb03c236f27f3cdab03653f962978b809fc7185c7ed85d7092610527f0c3490c46148a7d5cfab0c053e261198f889fbf185c74d8529043a3462675c52f19d511d63ad879508e9351e09d8d4699d7165c6754fdd83ea395a7edc6170bb53f661d788b68e4f1c9c3814fd78c2e180a7b5c45d06e13c1e2ed8f6b0bad3b3e1288f2d053e06ca6cac29b03a606ca6a3ce7d1b2a06246e2816f02ae083c1678f0704a1062e6a3818b02ae3b3c0aa4fd59e0e226a7d4c6090c063ea41964fd38c960b343454fd1892e0eb209cceb7039e04e27e7c1f31cad38862ee85d5051638826d4c32f1b512a362de85bf15193f363b385129f972ca42da8b26955b2ab42728b5c9f9316e455684ef16c53f1e26b842f0c1139c616b85891ce1275613089d48a1f0e1c0e0850e9f8b0abc1264fc39e122e4a7e0c52f17313efe159810e9f7b14bc6164fbb95de139c5754f518a5e3d427dcc5370ebd3ede1bf85330f053e360bf8f8c958314cc56046db8db61cea3c1c6e917821e0c1804fb588d63d5a7d9c53709a93ec6235837893f307ac4fc49dd82f627724dbcd8d08d626da771cee31eed27e60f889f89f5f0afc326477b877e1dea7d6ce2b08ca117c62a48899112106a715cc031c560de278ac3d11e2a3a9a7d5c6091f530b4c7384fa794da13a45204f518b2e3d427d2c2a103712b062978ae491a329942738a608e6f103c46888cf0e6d2aae2988a6895532aa427384e915552aa655484ed15812e3e7d28abb09d62e3a7d2c4ef09ce2ada5c3cfa5157613945c34fa589de138455a48eb881a23aa64bc3af192d3e8e53884e114d53e8633b86529f3f111c0294f9d99d20a8c664846b1e9e0afc3284b3584822cd27cdc1c1184d3e467c887549f33043c7cbc2b30d3f0af40db469b89de13ac2358ce905460de40e6869a8c831a7c320437b98f607ec1eb837a9f2b086c2d94f93870e2ea2608cc1106353e465d98ba890e7103412085b710e52e762dc85bf17393e3e2358c029f1b08e40a34f8b8b7e2e62628c33718a13e2632a8c8a9f0f2bf42df8b529f0b2c842df8b8a9bbb0df46ee831a9f070c6c6fd8ba89f03183428a4f7f87ae31ec0fd8c030c92164a4eec14513ba371a7bec171050205b27bdc0ab00e93de60e78ce89eef05ec68b4e5389ae07cc66581ab1ca631da628cc511cdd3dd60f989fc954705b40b88281035d2a6e551817d15353dce19b831a9a6b34d4026450f89aa2e9c3aa86e90ec62f3428783008dc71b8c2a74f71939a16fc4fd4f6d97ca37027b4c40d171d376626284cd07b51c566ec87149ecf0cdc6294f518aee3d9c6e34f3d82f605fc48a4f098a6214d45c6469b8d361942287c50f0a9d3a8619a8bcd17661d2c0a28ba90a8e144a74fc4450829388e03a80790932044a6c8c1c9036d22260148efd032a36440b78e23111139b6197841d1b9d315662a82f3078e0dda6fccdf90b9938b660183770952122c2384e2b879a3152670c07519c201f220fc39d083e364a09ec33b0279382e388836a827b05fc6314139827204f403a4d3b86ee12ac2384d1d831e094220fc4ab1c16107c26683e299ef0adc15781b68c83195c3204c8b829215462a886e38ec61b8a03dc24f1eb201ea632c2c704a131561c88f6898930acc0894c3d97ca0784645814697ef191c15a866a940f14cc19b8cf6940714bc1bf8d1c9403300c79b8e2c93ff00941308e6d02dd27e6128826313a927b633b864a93d3006c0b749d5832205ba439c53110e526fe03b82bd00f10a5e1dc8296936707d40b8488f8a5e1352444c3211112223a4d8c26d02dd26ae10980b491db2fdc4d5823913a9223e190852b07ea) (ReplayFast.packedGroup 6 0x14f40998037026204bc41a82b3026a202417182df05ba04b412a802b00b202ac05680691b4a1344632885103c20a044298f05038a213c37d81410dea22140c08163180a0212032c133006e04c4097883500720acc032849b18fe0a8c0894065826600dc098812f106a00e4159885f00ca09ec748885884f700dc01c812f0266217c0328131106a0acc09a8809025a09ec428821920d21344632800b1d120a144258e5109e2235c4418387118109ee1be8037007204bc099885f00ca04c441a82b3026a20243e1812d037615240da887f04263acc2688c6506ee0a1414088531096232c42788d704f60e040a084ef155101960998131025e20d41598135101204b403280ad00d601a42688c6510b22144140885302a215244278141114109ee43f8381117a00343678310807300dc0978133007204c441a827b18fe217c42a8e47026a202409681b7007606ec15e806920d20a1413f828100162174744884b109e31b473a84e511ae220c46d88c111a618dc31a83870a1a35ea13dc039006e391c09a812f026620240988835025a06dc01d81bb057a01a4834828504fe0a040058e89109e31b473a8495026604bc42e862f026220d425f84bd05be0b7409a885f1096194439f888311823d1c2888d0d1f3a233201cc2c1026a00dc0978133101204b409888351c8e06e41098855097e12f416f82dd0a7a334c0db803b050a09fc140885d109e09ec317829910be212c39f850b0a22143442b885b008200e42c08ede84f704bc099885310ba04c441a84bf097a0b7c16d885f10960aac3d786a50c2a09ec28685df10b6160434242db857a126c08b42c1826a00dc0978133101204b409888351c8e215426084bf05c60b7c43082c10a7a334c0db803b057a0744142827f05022174429884f05b618cc24d85550cd6216c2e0850d0b3a1e7430a4633825e04cc140884f050a217413f84bf097a0b7c16e885f109618cc39f88a502f6098445442db826604c40978835057a14f442a84bd05ba0b6c317829910be193c1558f470f5203ac3834299826604c40978835057a14f426082e305ba0b6c24d8555022a216c075850d0b3a1c2414c42c1826604bc01b8861025a04c441a81351012391c42a81b700760af4834828504fe0a040058c6d0582193424ac49b0cdd0b060998131025e20d463f885f109618cc46d41118a8a18e446c40438432389201dc1b9036e084c15e8250806f032c1418131025e00dc00c803b20f2010c3e680068093100c785404786322312021c495008602b403484d1036d010e088811705661a7a01dc7031846125470982b3036d00de09a812f006e010c01e8821026a04bc4128703001a00ec7cb8e12807704d4097849910460bf445c4037825e00ec09a8825006e1f6c003403b8582011c3dd8c2b009200ec83c47bb9172225420688ce808f011c160c4d917c1011e0988135025e211402382b905821772023d07b20ee218c3dd8047022e126c2ee4047826204d4097881f10ce21ac4348865008e0bf46368891113a08e445547bb826204d409787bb108b207c3e688448f770a0c096907b110e094416784d121021eea443c1c9015a01e23ddc86319a604d409785dd093631fc00c8113000e33a483487ba90c704b483d9077050604c409a812f049241f483f825118ca0b3c16990811dfe207c3e6886710d621a44318047175e0bf40aa8f39110e229c0f288bea103073c0d94eff821e3bfc07f507f838e065c0aa507d84ce3814128507ba0ee00640988135025e41ec00387cd00d61eea83dd043026204bc1d3907907fa0e9424c84970f9a2ebc63e8f0b0ac141e609a812f0f76001a83bc2f509da30ac01d8006a0eb0af412882170432013260fc5071a8d212e099812f183e214a422c037000d1c0e0998131026a04bc41a803d103d18c60998131108a212c318884c84ef05ec19a8cc70636314c38e872508fa2f343a58bf3028e14540b082a904ee10f42e48223018a1aae12187030d56103a632c27f18c9190e1368642a0e713e426e5071891212b41794bf982f22fe281dc1f92075399e2808e670b193b9e77383e29ceb004c73a496f95c62b541c3896ea0df0fd42c18d84a0d741ac2394d578aae355a384c52d0e111a7e34f80f6a0db2b5c50f840d15dd41ae238848b06ed41a610c806903bd419e2c9859109ea16ca832c02102d13c2e10f80b29c0b071c0f581b4811f1ab40bc8f0b006901de03b83f7011e3812616c4df1859418e2b1855f057e4186249866aa0bf122422284a905e5417622486190c4d416e1c083708c4f189c22b80d901aa0b44137505984fe0a142eb505789620f8273fcc2b0622111473f5055866a3ca2829c0f7095e03f2828c3970621413e20e860a9c57083c7154cc583ca3312826c4b907c526de4db8f8ea097140c5fd4fed89ce3fb2817cf3709320eb27efc4f71fbd27e628289f880f7016403d502d89c240ba09dc01b02753e7634d8f9c9113141c4444d478036351a7f0c4f91fc1372e1788dcaa02b13948164f1189c23c424eac01913a93d2e2709014936714044d94e4589be3d2a6f8c0171be1150627c8540883713e420d49c38a06270a0ffc1ff00423912824c0090156005c028504783c20222822c2f9177d38ae07f82d50401315662a84671c553156715846118a9410e17c8006a0830bdc5df503f83ea)))) (q (q (ReplayFast.packedGroup 6 0x20e651180bb159d0116136842f00891c066168eed1c0d1a7e14d869e8aeb14d46eb40458a060bdc6e780291bc6001c022857506ca1484304457588a61822118c5970aea1d5a0c8c25b02c61c04118418d831a06441284837906a2424487823d11e120d641a892b048223d241ac23b0472240a1a7c3f1069e0c42412c34d003a0142411ccf9156d09ee13d8fd4904309ec81d481f84f639fa042c27b0109207613d8a00903709ec838481984f6417a40bc27b18c9205613d89d0902709ec773481184f63152407c27b2029062e13d818a901b09ec7ee480b84f63fd2404c27b1d9d201e13d8eb68fb709ec4fc47cd84f63eb20ecc27b03b11f2613d8f42830b09ec0c247c784f63bda3e2c27b1d7d1f0e13d8c828f8309ec79647b984f639e23d8c27b1c211ebe13d8e4e8f5309ec74b479d84f639323ccc27b1d551e5e13d8dcc8f1709ec754477f84f63a523a2c27b1d4d1cfe13d8e568e1f09ec3c5470b84f637f2384c27b11351c1e13d8c3481af09ec06b470384f630a237ec27b0e1d0bce13d82f284a309ec12846fb871a0dda37ac39509d2000470e879906211b5e13d839509d230c4186800106860d0419f8f230dae3d04179848d0abe159c10d8e808d9f01b405b46a589a62ed2351c11d1946035414180e88d0b0bd42768eda8c7313c46f646358a6213520d9c00d036518ce27c8cf28123002c048461589ce40a2294c4df0a5116762c185628077074401d456f8a5e2f9a2a4c5031b6d144629987448a1b14cc5be44d183ca0f92260cbcd1b8112fe1be8d86897b05e45f78160893705e40a34495880a314a13dc27b11650da60059042867b13a42b342e3872a30ca16fc4fb19e50b760af80a317dd0b6e0448c0502bd0b060bc815e855705f46f9429986861d4a13dc0bb112d071617b8c0a8387309c20686a283670be45d7418385ee30520c0c0271cf504c62729030825f085c0d6412d8922105a08ac4e30a510446189862a81df0e045db40d19d660152059c4531a6d02462728c58810b111424982f280d70aec3354065803e0362024c01901a5011e20a8d23082d010e1f883a5074e125c2b0403b89d6055201cc06918f900de01b8133026204d401c80430076201c02380ab00c9011e0248131026604d401b803b100e1f04021803901a2210c00c8c93000e00340058041107a021403583fd07ee20fc1bb8841064e011a042c131026604d440380f5053632dc0428eb3036902160988133107a210c4208c03064e0c641d3887d118e230c1c1883e80d702cc63e8213036501260988133026a00dc01d88070f8200e402480ab015a0452024c039026204cc09a80370076201c3e0804305a20194764812b0092045400c884d0972211c10c8213000e21042b788390b22002c46a88810382228a032c131026604d440387c10122316c70f4047863221f44638383118500ee01c82d1008e0194035803b010a043c04882b3037100ee0328047007200dc096806b1f7e00ea035c03900ca011c1688037026602ac056806b0256045425784b905f21f143e487c706d22322032c047007200dc09680ef00ca00ec03481b680770b440dc82130122319c00c8053050200ea032c039008e04b416880ef0372024410980090166133470982ed0075011e01c804700ca04440048f98822300dc09981350f722f82042c12b098a30ba032c0ef036d011e01c82d1006e04b4023800900c9011e021803905a200dc096804700cb0064026828120e9011e0998135057a3d2440b800b1c263d3c0ef810f1e5e126c664821b01de204c40e881902222042021c037026604d401c82d10086334c0dc81b703aa083c096825105020a14023806504fe00640268117001a308c24d85d90f762052032c09118fa133408b4047841e04cc0988135100e02446338019008d010e01c8037026604c409a804303ae02140328806810b03bc7cc406580720b4402181cb025a07541288281050a31940e88037026604c43e0883b109220dc03280d1022a005c0498007026204cc4208843098212fc16f802b008220f419385110632224c19e889f04821c2c3cb4065826204cc01c82d10086072c09681d504a20a0401b82850f82075c5f0800100820474023c1310266212441b883d0a2203440248f6f108614ac4208327008d010e29e803905a200dc17182df05ba04cc098812d005606d40218065012202143e08839022a4034632825110760a141408849106e05040e186fb0dea060c288818110790456168812b0032132469e8006810b024416880ef0566134409582850502006413084c5099234e41008e131c8a3bac00340658a7a00dc25e82e305be0b740998131025a04d40158807101a03bc15984d118ca0a14140880f1036202c0a081c30df61bf437a87b103060aac286881d1032126c2a98e1300f20452021c133026204d410981ed100e03bc09584c5189100e601b8133026a04bc404803900ca010c042853d026600dc098812f106a0acc09a88090f8604b42688c65050a0a04429885d109e09ec42881b1038a04cc097885d10a614f425f84bd05be0a6442f884b0556313c30a42998a7a04cc098812f106a130425f82e305be126c2aa811510b633242ce866b0efe17046a7427b826604bc09a88090f860b8c16f82dd005605040e186fb0dea060c0e2c51110ae060602086ce810b) (q (ReplayFast.packedGroup 6 0x704625455b865a053418582fb047e02ec2ad8a6d0c23137c535455b827e14f429784f30eaa1d7c5e68bf30ab6009c012893313c62b722add0430717294400a854110210cb60a6823f09b202ec0158019192629c48218a6b12b622cc2dc88c50016137c5098a6d0a5e0cb20a6c30b05f608fc26b80bb0a16053434d84f30a7a233446788d70ab60e2c00c8a510e8a202c1a5c4270696239a1c5c2fb09ae184401388b30a6a1d543ab8bcd0f22051c0b9817f1e7a05bc538804504aa0e2c4a2461192662d8c455817f028e318c3708bcd080e1abc3b08755006600d428a85130a6a1844787852d01bd22ce4598a5091af08fc05d88d58b7229c22adca751f62156c67448d3867605fc63448cf8d3620da466c30b05f608fc285869b09e6053405d833511921b9c4668b9d0872231a466cf8f1f620ebc1be8cc691970df47d844398a7a135c509843911f600640a3817302f6287c68889d5201a392445148c98e461ba418d8dfb060123062358e988d370c2c11f84d909ae02ec6c788c114e2294453685b9066a231c298869b14e922ae19a88aa918f1d5c7c8871f1bb9230626c84d71b1e0c2c11f80bb0f0e009c40a9043001629c45378a6d12b623ec2dc8f27070e0cec69045c9808a29ca0a6c2290446172482188c511821c4c3748ba309aa32fc821823f09b2135c05d8a71143e08ec5098d8f029a29b40b7853104da26dc53a48c5847e02ec538823b11f6002c50948c18b92410c185833b11820c02461c17f0d5a2f3481a48c1847e136426b80bb14e208ec5098d8f001e29b41c3895a8b93088c185823f017600640128a7111f6287c19d8cbf1c2e1bc42e48de0917f14c449f48bd97520c04455c33b12650c2e05d830b09e22902185c0bb06163e9a1b8c14708721b7a185c0bb142602ec5208371047e02ec2718a6b14e216e411d88ab143e00948218c810616256c7d881c114ea14c462048ab82f6051c3708bcd17461d546e3853103c2332453a437186e21b4605d8a5c887305fc19c81470dc21c7c3578761063a0c6c01a80330a26145421c827d01be15b4787852d8a5a1b42454c0bb14d90dc66aa8371017613a453648a79fb229ca1b8c8a706e22f34299823f0176368c53848a78176290427888378176284a36ec3bb1bd10dc6299823f01761b74114823b14920dc40dd81c10282258c64081b5004a07845ed8a2486e308ec11f80bb09c629ec09f853309b20dc46468a2517d620da36ec4d9017605240a381bb03821b742718955192606dc0da8e0911ee0a6c0bc8a191a3e228e0f582508dbb04fc29e823f017613cc26c86dd02f605fc4518c811926009447948a389b225445f588dc8dbb13644ae8c811926009447e81791441143e36e85cc865b0704620423f89ce02ec536832d083a138427784ed09b202ec05e88a71426282c520850f12b6324c47d833b047e2944213842f102229cc4548a5c8a1f02f405d8a13083a07041c388ab14a210bc53985bd0a1e35f445188b3902a29ba455c33519a23e4a454c5bd1bbd08fe19d817f1d4208fa453c4e11abd020e0af80830065229660989d886e305ec81983710289228e299852f0a622a645b78aaf16e62de46648ce903c207d40dd8dbd15c10dc65e6822d0ea90cb627784e709da170405d80bd1426282c7d18a6d14820cb41b88a5d06fe14cc2d58a51066a331c6e883af0772269443dca6f0d0707ec64e45ab89ae342a1b8c0bb09ae0de4601837d075e331c5288027102a0cac537832f0a5e0c0438986e90ec21dd426a8f771f7a16f450f81e113fa29ca196c4ed017629042738a6d0b823e8c05e8a0b09de284c26c845b06e22974235846708c229d42df8531065a0e1c4ad8c9311f605fc19d8df314de20545288ea10ea90cb62738a6d14ea14c42768a410b823e8c27084d71f222944013832d102a3cfc195837510aa3ea453786830b5629cc339859710f50dc605d837f0a660dc4394872d17663d541808ba914e60cbc4e18a508be717cc20a48a184263b4a3edc21d090f0a0412842ad80361f6a083c487055a041a44fc2a5059206d244ec669057e3ab244dc2d70d0d225e271829917be3c74000828f19ea33f2397c3150e5e0c32449c44705e51b2e15a82508b370be4256846c814f166c36580a69123001425c84b101a9221e2698bba910b136426d85270a460844441c28f04a1220615886998542094228ec51d0d311d4e1a887528dab1b5406f487f87f20bca367c3fd0d9d0fbe22b82910c51029e1f780a690fb0abc16482508dc714dc0e083830b2e1b8a435c1f5037214044d982c70e1521a62cf858a90cf165c71d47039c3a13a47a0870305c521960e387a902a1218e23582a30ca121867028251053e1f12191c32307e60d8a42fc00110bb0ddc42dc70306f12166092811d012e06e473482a485b70f140f282da90af13d426f900690ab114c1f982f290a704740694851953605e40bf8acc909f28440be8a14909b2444425c0bb11e521260bd88f2908f2bfc19c833b15f121160bd89249087051c1148756908331140a4483f817629c241eca6504722c723cecb4b1ed229b236cc6d90472090459746d994f608ec518465b8cb608e459a465b946608ec541420d8db2196a053c20d014d04de0fa81370a0206e40da816d1daa27fc3ce473989561ce241dc01f023a0352351c01f0d45) (ReplayFast.packedGroup 6 0x243e22b82910c5516be6b68152841b284c538823b145d041e10681068807100c10f85b309ea16ba481c447089230b23c7c24119ce05ec7b6878e91e71cac38f8d0091cf0e3417948db866a392a183cdd320a22f8c1f9830691b3139c7fe48d79c320362434c4f510d11bee1e386fa91a73c8c3e483cb1c39207e7b2873c8533004c14c47b789ae176a216cc2b1d360fec3e4434f8c2e1824214842d05e50ca6271832b06520d3c271881e822f0acc08b463587ee1eda2b7c5b70c6905ae282818704c605aa196c533065904e61e2856e811b073c09c81b509b20234003436186c202d41fe8562811b33a472d8e23011a084c67080b5099a044a40bcc9d192e328a3a3c4cf1849046e29b8e60821316ec6d740a98152042408d473d855e205a211c7470e7a108a467c4ab07e20bca466c1c71d5e0942462c21105e20bac3d7481f8962207a1a2c4e3001a106c68183451dfa111424884b1069e0bca190c61709c213dc7d583211fbd203e272880f183922ce17b90729157113c80e48a389ee3f5a183c7c9060e11941bc487987760c6a320c5310b6e190243bc2a3136e11ac7d048439b4a400c71e8d92904703fc07c82b31d2120461c38e6e8f6f02544d547918b6a183c6cd43cf89fe0f3c3a2475d877e14dc1c0836e8eb309fc0dc81b71c8e1c2239bc1d1007606dc0da81591d1a084443e469b8b7a16e45cd466790423322332ce8d104206d2308c33919ae32322f8cce91fd2332203dc22d045201ea2e7c17b047f1d5c3aa8ba3179a08fc0b044f387021eb2250c0bd087302ec50544018dc2210a1d8c5630ace19943ed43719c2a0d92018c0bb017a00c4505430b9b2e00d211fc223028d08ae1c38cac82cb014c026840106b5042e0bd825b00f7311c0a34031847e02ec0188791061600c403d8165021608ac01384d701760dc437086e717461d841d88a1f02f23edc53684df14d60cec6e38cbf03c2145412a825b1b4a18347e38994876302ec185803100f6009c085816504560dc45e686e1027e08fc406873f03e207ac1d8843904a207540e98a6d132626442dc8f2688730bec022802709ae098468f8de309e629ac14681d7067603644c98995083a17c21d8c07b101a02ec0188027021605941b88be5047e33a45ce8fb914dd0dc626b8147029205cc0bc81bb06e2287a115c02709ae0e04469822b0dce1ba45e08783060214cc29c832f1b92270c1d7836d08b60ec45c984df17150ec666482a3202108ae26b8147029205cc0bc81bb038208ac1b8c16f04c20bf60db81b5053e0a6c451422b95d2137c575410b82ca01ec0138031061608fc26c84d7017629c447d85b91926256c1c0822b0292312c373832f0f0637244e185330a7229b40858a7484570e040dd8ce914ea14e4115410b99d233241518d8d0ab2193203dc10b0176297405d807b14a20c2c17d823f006204fc28584f301760bf45d48cc70e261c6c1d783bb07722e8c5f2837114e216e421c8f9086e30c2c17d823f006204fc28584f30a7a088c11d8ba513ee2e543db8fba85fb00c411f80bb0f220c2c17d823f006204fc28584f30a7a136405d88d50702092c47d8c9312b5092e0bf837080f70c2c05d807b06fe1844454407b847e02ec46a80bb0c2202ec5368031027e0c2c11f80bb0a66076c5e58cf90eaa32b425083af07760ee41d88bcd176611e418083330e6e08ec0a481c1049621ec03d424b93221a0c4a741db81762942018c0bb0062284c2728a6a8063042c185803103b60bf47e441db8176076c2758a128457135c11541db8616059401880bb03b629b2115cbc90eaa0ebc5d98c731b91076e299871114a2009c115416582161b42018c24b02160c2c11f80bb11ae297428582fb09b2135c2d580310a7205942e783bb198e0e040ed8d8f131e3de45c941db89e62afc6da896682cb059455c8abf054631ea0b2c4d909ae363c53640318b560cd428584d90eaa1d5c7a68f910d5a1c7c20e838106360ebc1dd85cf003e04745d88c9d194620ec04d80dd014200f40188165127e24340ed88e28b9f27cc27589b48b5714cc1bf8f90865b0dfc6e8424b849602ec528830b0216092c196823f017616ac2dc8b75171e0ee41bf8cc68b570cd41c58a5c87233e4c5d98f2687170ee46d68fb2865b2e1c55685b9065a2abc55a83b909be208a196c4d909ae363c2728b8314062dba125c10b061602ec013824b05fb08fc26985bd0b722dd45c78b9b06fe10bc2d5424b89b2135c52e8a131f66363c3748a6d0457135c1bf8c8719f105361c3869a8217053405d8a6b065a0c2c11f80bb09be1394085822b049629c450985b904760bf419b88c90dce18d40a48a75037633a217ec2fb09b223ec64983ad12b63ec41c381c1195229d2125c4df115108ae26f80bb14da02ec11f846106f20df4538839b09ca137c4ad8a13038232a47ce8a748217137c05d8a6d01763cdc235830b065a0e441bb823f173a137c1e485c514ea29bc53884d511921d543ae83f70cce116c27287590cae08ac11385cf05fa0e2c43b8879021609fc12545c59e123f047e14391847e2e7405d837d072229d426f80bb0716156e2988a6c8717139426f823f01761d543b68a7112b629b450981c10b890cb605d88b3065a053418580bb0ab62ab4013904314d60bec272838a8f2308ec538455b847e02ec46a855a8d37))) (q (q (ReplayFast.packedGroup 6 0x41636d810495733b842458df4956f07443bc48f391e635ca53dc88f078a36b2195c4f91e7e29ec1954ab588c2300a556c0bd017228ba38ac3870e2a0c02554cdef178621fa54dccaf1d0d2a661cc838f05e52a0e520883581762bf239dc73b106910ae1cc842a90ff05f4289442b9b9230dc215887e94f70d24179470194ea02ec595467f8cfe2084340c61f0346391233fcf5d0cfe1a04776870104a20a3c42b40a7814e153a3cdc395118e3d0418a8c2111a6105a16dc0a305b51e463c88e6d0f3529262fc8f891e951ade05186b6825b30ac09683109107085c44144719db23d6c1eb848b193a110409384708a1b14345be85311fc923665a188d916c507a60f4844d05e51c260f681f70e1221f40db41518016071c0a842318b7619cc1184a258962026a50ac5bb0a721d7a508cdff04a1281626c800b1971274616986028f4714cc5d6837f0f45101e2038333060526ce37386f113c526c600490428d970b243654441803e027a06fc44101bd264e0e981b692c70afc2ae8f4e81d30a24074442389460c6421b84229207137c70148f1873a3b6246cc40d14a1235e19d8e82919f3cdc1bc839905e523360f4844d10d70f54179486587a60bca118c52f04611176595845d1629213e26f84e1111121263ba857690372f9480948059d5e1a223ffd0190a451fee44f81b68f270dfc5d68301080a0cbc3c945ef9ae2096c0b985ef0c1a14aa3e7c23b0f9d1f5e2eb85dd089e362a3bdc1e50ef51f562d28c708fa7113440d4547874e0ea42d984911a2508262a382088fa306e472d87c08b4309b4666439f85e610541cf85a10abd1f3e0bf81468f970be47a9470189b61c020c8c5bd03211d2624687488f5713847f1479b8b6a1e6a1a7c4f7069d1cde29b8bbc8dab10fc36a46a9839a2332046c00f01191a5617888648a7f14fc435469185f23022347c4f512051a3647885f4812712e4049455387f6154a33cc4eb0e6d19860058c1e8cb313a45ec450d86ce1432328c1eb1ccd18be27a8c2c8c4f00448284613801641fa2fec021203517ee0058d468bf313847ed45f787b227422fac48b119d162e2468bf68aff13ec73144bb8976401223ac5bb08e915ee30b84e10baa0aec7ed44b38c1212cc302451d83d637fa216ce3713650da600e8368865313e41944115862213dc2168e9b0c2e13245028114895f0704682447f84263824100446f835e06a41408d8288bf09242ed4443896212cc2c544338cde063a1b0ca2f081a2bf213ec44304f90b8622880d884fb09f4354861285b30a0406c42a799aa051210fcbdd1749063e16b82c90c9904ae25782cb01ea04aa083c017013d040632884ad0c9903c64be8101145d03864248963109d035e26584cf0749031e10d85b0806f197c46c84e70baa0a2c01b82b703960944150864d03720b5c384403789ce197c2ea88d9051614f42e0862f0c2a15841fd80d705f2000c17b82f5000a15ec0c7845f0afe12ec16c821f0ca219841d282f308de0164219845708a61864075883b01e2036434a80750b460d84128802b006e0a9c23f81070ff6200c3ff88050f96038424084a307d2031c170869088ff1f4c3eb87d50f9e1f44347847f0cb2128c1f487aa843f063c30a80d705f2117c16c84bb09ce197c2b085d507f60bdc2bd800505ea000c46c828b055e09442d485a3043a087c28b900500a217e446b445f8cbe1934325848b095e03d4237418f89ce197c2ea86150ac20fec06b82f70af6001426d88d907f6197c06d80d508ae063c326845f0e79063e14582d30bf214746c5818f0b3e1a2a2bdc4490af6192c2fb8c888af7122c25482f28a2f114c1ad40d789ce197c2b085d501ae145c60d40d78c2a15ec325848b11b2197c273856107f6175414585f50c4e18ac17985fd0bf612bc06b462789ce197c2ea85f50c2a15ec46c864d0cf2000430c84490c2a139c32f856107f6380428086268cf311241578561051609240aa8993043a140439e8251035a0b2c77445f58af6236432f864d055e139c2ea828b0cf115ee30a84e70cbe15841fd85d511b217d424584ad05e6188c30c857b09b917d630a84e70cbe15841fd828b1e6a0abc16682510b52168c34685f51fa51a36263868c93270fec700467997f609222fac5f509b915ee273865f0ac2386c2bd9008831f139c32f84c9031e12b4326873d0396158422fc5a30b5238020c7c28b09ce131c3258f3505a619e439e8d8b04de16a40c78526878f12ac22f83c705e51e661e28baa8f273d2c3c98e9a8f1714bc75245218e1e0e341c987990f16300a134c9c309f2009c13689b10a42264a131c26904c60942500c0092081231e1ca84e905c6113418a481387f6355a37ac3831af90f3e78a86f50df63d047918e1d0dae0f3c2448812832f0cd44634151832e05423cbc4eb19a61e5c6d249f9889e1d4a367c1fb036a1b3c04e49d1804635924dac2ed03a60bf24d9c0290a0e05b24d5c21b1ca9264e21785030c11225e27c834309c6148c7f0861d089e225a4c7c3c51b4e07943778cb10aed0ca61a18328897f0cbc25f47058cbe1c121d8c4e70761259e0e08cde92c705e40bf8a208e7705fc36c46d5819209e420786d50e7523c626384cb1b3d024e17b82f901260f722a9c4970aa51a3633c867b0c560bc42d846758d1a19d22a9c5530745212647e884911e1) (ReplayFast.packedGroup 6 0x11246648ce90bd6083c10082cf05ae273422d8b2502361cdc27b904e88930fcc556843902b60a8c6648ce915c217ac10781d304020b5c58382f709f22b3c3a4864c87e734740388aad0872137c224859f11660c5c4e682a3199233a46da900d03c207e466d832f07e60f74434835d0b3e137c1dd8c110c52046439580ff08b61914655836c87e700dc32f8c170abd0f761f983dd08d212e472f4449939a22cc69184f71e42112457e4d23964a056c08d85eb854633247158ce8823714dc22d811b0bd62ca2345c2f51941040632f82a319920404326818f0d1522ce26f88b3160d348678080fe831f197c0c74d1d80e22c52660c4f71981344e28184dc99b30efc66c45eb8bd61caa60eca51183a256a660c617114633043024345868a2c1a3a3c8211f4a0942337c6771f421934246866e86bb13dc26f8efb1aa60d72224cb250a6e07941dd815b09be354c618872b1ae61d741be897d03ae112403c462989be0eec38f8629065e21e2314c4f5062e215c317859f051e18a481287471ff119f642b862f118a0a3c72e8251104219f47ae4bd58a661d7a2f5c1e507761c7c5d187750e8217ac5ea4c238a66308a685c4f71e1934260e4825099fb13a41864825878a079461843e180123bf420d8825096202bc1f04cf5875e14422b3c15b02f2159a66fc50318513376197803299b7215c441862e99af40dc3598e8699a30ce40be8c3890ff005c36745898ece21fa038c589199a01c46684cd5848228ba2c4caad19a2056c2c484a102b6162454a4cd192c633362508ccb955a2a52038c2f91f6211ac5d88071187516262358f8f0546332478f8d910ca61624100445986020c14197840508b123067d888c100e633a265dc1791b391b3e00f86ce99733b5c38e43cf879e2a224b1cfb1199233a44b18862995f0ce443f46cf87ae1b3c76c4ca79cba09443e08dfe993f0e5470e8f410c8e3cc42af4c978a063c52570c1b9036e083c10082e715c12a261e68a88992305f446b4c87866e2322641c4f91e292a264738acc950f16e44fb49858b4e0f8a43ac8750a29260e4c287b3130527e654387b3151120764a7838713e5020e0bc8f73066e020a224c47f03690f3e27c84cf099620541e7881d089227e263ec52f0ebd31ce7ab839d1b26334c6d281d70c8e1592466c00d0e05216e46684d7192200441cb885b1ba5233626b8c9117c6374c7b188cc879b0f34636c465180531a6013874498cf02ec4d24c6583821e2a631c019136131660fd81b498ab36ac0db4c4f8e463532626c3390715312e0bf86e298930cec7718cda988f0794642408f866e3dcc047871c84cf06ac66581f304c2099c3d749fd83e2063245bc0290d92343c68383f5096220341f040db93fa09b401288b701b612e46c44c458d9630f62cf8560986f1e943aa8295179a3f9a444c1950afe22241a68efd09c241bc293470b8e3e3dca372c02503e63b54734870a8b1b065468e451b80520bdc0fa86e50b1a146c26e4c358a6634b2619cef91bfd1f3e3e485d48dbf1b7c3e74a498b7222165f28fb88f47008c1944551838215440a242a782f60a9a33fc4df11650a9e19a83b9063609dc153435d9cba001426f88b30cee167c4348f5d03f607e40f78747110a19fc1ae4793877231423b7c5330e261dbc3c9465586fe14cc52484050f46313432a82331e2130c63ba8ffe985f0df4386489782fa327a364cf1d0d92225c6954c2d90ae349c3174c2985ea36fa612c3810f05308e1bf8d4a983f0ebc6f24c1d80122fb25d4c381175110e621c8a948ca305e464f446f8ca211ba25ac0d3096a036260ac75f0eaa36845f2874b080a3e040a34c13828e08cc2fc46438a0a190a605c195069a215a059c85701663912257c2f50f65115e36f84ae86cb140c217802703020d9422b8608874b125c1d24bf7878a2fda602c57b049217e25fdcd5d1e66051a549ccd5029128265048a9286d70dac6578dee97ef14d41f28c3d0ebd2fc6277880697df13844594a09817628225f6c2f719752f9e19d8b2e97c334041dc8ca697bf0be43d94bdd82da361472a4bd984da27a22f6c62f10d218342f6413983ca04e2196c33506592f2e1df8cf895530ebc5544bc3865e36625dec3791e6e3f425bdc1b70256300a5b4c61d06b2148a4f0c9e1177a2dec1dd8b68977b0f141df8b56976f20fc59348938952224a5dac3b91bc92e965f8816083d30fcc0f44b8786722fb46f744bf9afa12fc6f9490d970e34ba35fc6bf0111159e48a893d02f6243206dc42f01b515962b38ba50ac92ebe177820090cb0f244324bab87ea38725d2c4df1c7916b627486591e8216b42b1486b89d2418a37bc3cb10d518ae2b1855f0b5b0afc37b44c59e6238742d64417898a131c20b428b972a18ac176828b1d812e563db8b950ba92e6e00f8cdc864f008c1934b2f8b2e2cba336cd7f0cda0aec3bc4b95857619b23e5ceaf0f952e3e24c8c4893f333f440e800113f12e1e0008cfc96fb1de47468fc486b70fe41ad4b6f8f5e06d473482eb03bd2cd60089042867f1334267833e965f37bc6dc887e867f105c19f8c2b061a00041f88d0895ff2e445cb85971711207627c834309c61ffa224c6fb08920bcc254881c95c33d3c0dc430789da00441834acf89f23452473c39311cd2b361bb83c706f12afe40583768db71b5c37d88191e81)) (q (ReplayFast.packedGroup 6 0xd3477e805513d12aee2dc8b9d15de01bc55d4995932a1dda55ec5370a662cca3bdc5970ef50f8629c853717310f6629b85331719034620d834d1dfa0f644f481950afe033c1f080d0932b265455e85bd1541265603789951fd62b2a4cac36d003a0bdc283903915620dfc7db8773132a16f45908b250f16317c0e0897c932b007417b8b89172e1e2c62f81c113292ac659185bd17212a6e5a885bd15f90a0e41d8ca30506391c13749739ab225ca02ac1950afe033c02a489b953632fa42ecae30a6e2bd2427c85d156117c62f88ae50a6a2b9a2c6ce07113621a204ac84f0b19015604a8054913f06d40db82c9175e227a542c52f0455292605c8a08874b0e942b04a1d817a2822500cac9135f02ec50e49ab817a2b2249cc0bb135d247e05d8a6891d71cfc3a281e1075e0f92459c25b0ae9224e0139042825f055c0978158808707443cb80431d7522260e881b490d714e4542485b86ce216a42ec5370a722b0a42dc53913dd1f4e2998539167104f6120813c8f2307841f2411b8702046a0b6c0290a0e05c40b6825502e61e423e8cac5017628622fbc3810bed1e6e2788b7c88470fa4211454787f6151a07cc2fb01f1159e09f85668a3713ec28d431190ba0c423a4c4d717291d061ca886a8b5b0e542d64739848223aa39bc4e90f351bb627b8b688d9313e4364466d892e19b234ac2ef0d291a76254873880ef000403b467189ce409a09dca0502750f6627d83d88cdf004442d464589123a7a19ec395067918a617b85488bef14e47b5409387ee024a037c13f00dd045627081148be314e429b8af68b1b13e42c643d99816222205bc3811d0d019e03785e6808313fc17b8bbf07b217dc0fd80230b1e02740da83ff0082019c05b45e7906e2a8225dccc909410d1630d85da80df12ec1a2806f1abd15ae05d8a5289770d142f884a0868b01bc1a2446381ca0d6a1f9c5b5110a37021f7c2b103bd0cae22d82a3192907f61f78e4482371e0c26a40a98a6e14cc4a4409789761932037cccd19d206ec66481e100de025c05d8dbb11f5025e0378ccd19d206ec05482a318f601c404b86d1017629c4537820d1492052204bccc9045233a40dd81e1012e1b4405d8a4114da1954539825b0b7a046c0b141c39a1607f472a40978546197c01b8f35065619341ab87d280df3334054806f045233a40dd8cc903c2025a037cccd19d206ec66481e100de025e6dd892280df01bc6668ce9037602a41518071162a025c57e8c7b01f228bc0e1834787722c920e1cc53065e0d1c593897d0702070a1a3c7d10346412207cc361164d025e57e8071015233340378b15012e03e466482a3192a19142318e9e865733240fb82a318f6329c08081a31a1503e61518c7b199200dc59281e10a6e0ee4322841d1a022f8464d8cb30e3a1c8c338856b176633042f38bad166d025e6668ce90376332405482a3080a00dc08e8c9516461a7c07b846306fe1f047a78e1301c60fca037cccd19d206ec66481e101520a8c314866f05ee008c003801500de03e407e80f708c6025c1958d3f068e224a337cdbb123d18a666680a9054633243148b068c8b047441d869f01c61f02314cefd1402025c34f8f028b4b05e411fc07b047d048605d88fa81f311a409080f88b0b124420a455f94ba129e05d8b14889316940ef43f3802e02ac69a8df086db1a6c7e543298a6e14cc5b6422985ea2fa20c7c9390a5e24da0bac0110651050e0d089aa82372fcc5ea40a98152046c556843905ea332467481e1037636ec65088e88237046c556843902ea050c05482f5023601c4556843909c602ec0c7874d05ea33246748ca103c206ec6dd8944831f29740c781e11991063e1dd825b02c6301c37886eb02322f045e682a319d203fc0dd845b06da0df4682870d11f5050e08d8aad087205d405482f50236138c0a185bd20e6063a0a1c0a909c60fcc17a811b155a10e48398143031f138c17a874d16c9050e27182f520e6096c2ef82f50546332467481e10376058c3758bf3179a2f546508b5f126616140bc814316c502a60548c67023502a608d8d55155a10e408d80a902eb17c46af40a9831e046c556843907e633246748db5037602ec05481491a0a08a40ba8331877633e4536417580b21122054c1e100b21b84373871f0d822e8c2af83bb1b76057c0b188790e820224045817504b20cc425380a88abf29b4528853306fe13e401387828893307447d43f380e21b4408d418f823602ec0c742d78dd6057a0c7c07114ba2ab421c818f0be229aa0c7c11b155a10e401883f307762ab421c8cc903c233a4151815b1482063c5708a6d05ae33e41eec5bd14e5063e0388aad08723324674820f03760a8c18b8449031e093c10687eb07be0f7433e418f82b600dc0c784050402314c197867c889307843a68a730b0a096c10686ec87e7332467481e10376294417b8acf0e9a0834539814904b62fd208dc11b068b2ab421c85f11641046e55684391a3a0fcc08d82a3199233a40f08345139a06ec1dd82d716522c8c2998dbb124611247af8afd06fe352c5dd872b0bd21a72224c53319f22f246178afc85af19dc66082d6868b33240f08ce9054613d45918b070a66112417b8b290b8e2c9c2da8cef12460d1400e8c3515f911260dd8f2105ae2fbc32a8af885af19dc7d7866e82373474556843902b6) (ReplayFast.packedGroup 6 0x1b7c498444b8f1637ac6b943f78772144219ec1450e760522063c33d018e19621edc405006e03e2184c0bd08b90a961f08b790a6a2dca14bccc716410a161848aa084cf141455d8b288357136c13341a5851e0a14832403f874a2dca01ecfcf034a00fc0ff85e71eea00f421c8d67035605cc0ff86e50a1a07cc15280bb14a229d452e829714e50a963bb8b2b1652117461b41a588960f6a01ecf7503e6008426d8c771cd2317415282e905d60b1c7248125007a069201fc1f3004240ac0dc82671cd213ec15282e905d63924165803e87b707cc0ff8021199e04746ec809907ee0f6c26384ab09620c8405586a2975b2e645a9894707723dca5cbc0ab001201325cac2f91b6d21264248756972302f45054b89817629ba5b6c4ed16d9188e270862296fb2e7459585b7164d2ad655a83ad06ed2db6208830c96d30654685835717b91ffe267861d06a21ffa59bcb211f222bf2385c33516411bf66d987570e1624f2129cdb314d506be14381af0dfa094c10e87049363006c4d8469d87061dea1e7c2f517d50ab61e782ac885b00a4283842d043a3522213c4e71db50c261d28aae8047008c1e88df51dc238b483583270d3a0c248224321864203fa1a0c341084e373a187c0111ba60c3c1f1442f885e3272227c44f0c052bfe19b8ac38702366255dc8c902112aa609282a4944b0fdc7134a11a01a23ba3c8c7910f5d134619b84d0932b07843d748ef8a3a228223fcf5703ae0e746d2847f1cb11ebe68f84fb1daa1ebc68848cba0d6300a225c1f31cd206d463b844b1c8e09841528251023a0864721444b84ce13ec0f98e69036a31dc7ba902b08964194152821705d20b2c01e81ae9143347c27d834c874300441d08d2503ae36944508078918f22c425048b79c3a3c8c2d68bab07c522d617382ef040239a2320c64111de32a23e7c4ed0c321f3a458c8c112c5112e66783d5089522161bb8c0308ce239a024c015000d00f600c80491dd2039401e8a25086120de7d8846b10451e0e46583008ee73e3c7d883af06fa3142225c01f023a112c6514771866e29ea2fac77d1ee50ff61fe85f517351be660780888d431b0c36087210e561dc234dc41108261f2437b8c6c8c47188c3ff4663878a311a330c33914f517262e48cd28c67208450845659b2636941ce81d70ac9159e19c85668b93364c1ce8da51eae075c2d2c58b0ac9159e554831a80af0ce402b44d191921352217cd7517350aae19c82aa82730cd409c441b8dee0c8e54c837685c7000470e88c706460b8a1dec3c509a10ece1e281e5170d0dc628189c3085e09b41b8420982fe0cec6468e870066144c10486f91e1d0e960c9883686430a6c6d8419383260c8405d88fb00de0ef42d242ad89c613e417b85fd1db62fbc45b4193855a18cc0c9436f8b3e0e94481425783ae240a0c9c2ad09f20bdc1b782570ace16e420d83b3064212840c181f30326365400a441b97de27da12bc2570bfd0dbe15684f905ee0dbc20d85679a2a2aea20dc269076713e417b8d150d350dbe1b785fe855b0ab4037841b171614e41d9441b855a0c842b3807b80f601bc57a85ce877b14e453a43b38642159c11f42ad8bfe20341d982ad077a16e405d868514e10ef602283b2855b0ef420d8fcf0559106e1de841b06dd108e2df8946876717fc40683b30a0e17247e78423077917263d0869a8847106c156c9f113ea0ab44d2441b805202ec640895b14de028c7dc83bf0d8e106c04443b3876617fa204c38119ad0ece1de85070052203412b85bd07662a6c5c88b8915fe0cec7db817f1f99095e12b836f864212841b78d54877b0c8409043b385ee36dc34d436f824200a428380bb06de30d4536436f8a0e02ec406900d0a3a1cfc0f081f104a20ecc1b78ac30702335c68f8b8486df0efc1b743b38e7e07844068db514de29d41df83e50b910dbe4ff81191baa3eca156c8851f19095e05d8fcf1349025659b8b1500ab198c5708b3700aa2ab421c8afd154201bc5958539003a0bdc62f897d070228bc04a8b211dfa0ebc1b7872917660c1407c8b690eee379204acaa100de2cac29c897d07020bdc0bd80950f061b9c78d8dc1164636dc5934095954205ec0378b2b0a7225f41c088b5116213fc2818b25012a2ca46f28fb90d42135465683bd07662f9423c86e90812051475181bf037a108c12b847480ab198c02a40958eee025c1b64055966e2b2c57e8055140a198202acb37003a0bdc02a8c5f12f9015659b80551f9e273202ac381166e2a842838aad152a00744068b250a6e0efc3c1877300aa2ca404a82ad164231945914055966e2c9429b85df00aa26525b4c2f70c521384604902c966f0c843684ae584722972567cacf1ff50c863318320959f303466c4663801a2fb2190c01d05ee31d400e82f71aaa317c567866306422b9457ac53915cf02ec53a4ae5817629ac4ad8c1f1df90c8617b87771f0a2e7477e84e10c5230241904ae389f229aa331cacf0cc602ec5098a7502f614e411f4acf959e2b8617b8cbc959f019c33149e98f8206e2331cacf0bfd025e1518cc919d204047a7869f0cc6025a2ffc0bb143d106e0f0873e812b106c4f485ff01292b3e0188c42958720344c842ada01a0ab439f41819386190c136804b030126564ca8de481a3298c29a8a6880ab0154068434d84a207c476a40558836))))) (q (q (q (ReplayFast.packedGroup 6 0x14146db8a6d01e60dc44ad42278eee13546a886bb002229bc4ad8967189a29b45088a6a83e300b405d824b071600f41dd83670062333418b8ce919920a8c14281f103ea0f7c47d839b0a0a3b6c00287f904f6089c3f5439b999207d404b8101148210240ba8ab10ef90e2e29b828502120f82142cccd199207d4537424b999a02ec016803d050a092c084803107160e6c22e850519862de45b98b450b7e053222ec77709aa1c8c22e8b7309a22d3222ec3c502ea0c6c5a98b5106720f944ca8b48873724d44a08931128e0be41e285bf1db61bf43c88944871702ec18b812114ba01dc342895b0eee028c26a87230d8a0e2c1e28a6e87170c6c044833903c21ebc5354285850a042405d8b890a6a29d2142c0bb049722c452e40db917e251a016c02d18cd021e19b838a805b00f406d80bb010e20fc2dc802d02da0424537416d8a6e1354391817511f500b62dc823b077624c40128137169a14dc3aa875f09aa0a145e686c70e4613ec0a3887902e600b48238d10810f02ec0438a5c829b1df40ba40db85ea0dc441f80870176297401e83bb017604844ad80f3014629b428e80b1021200f41dd823b062e0f7c1278832810f319c41f823b0736021c666803d0176290406d88fb066e2e742e4814d0b8a29bc36f8a7b02d905364da850108dd036e05d8b9d11f60cdc0a6824b02da036c5c68a11170905b60b6842d972628445c5414d829a29ec06d899087373334188c9631f6a3ec41cd846b1cb60a8c3cf4087807a33340908317085a2e74187845d13ee1e244f989fb00ee08ec36f8657129e27c40e084e30292322c5f2837d18fa0c444fa8001010d117601e8317199a10b418788a9007a3334090842d107e2e7411d831700ee02ec018895b038205243738be50d7631f4647837d0622000409b8a6e885b3ec41cb8962861f0c3c45b440987760cdc3da43bf89be158c4818984869b16d451c430f8a021c0c70e85ad0002168c2cf858315450ab60bf886684d3140461441eb85f2060628084dc82eb0f147b9416d990e36ba078cc87111d00f62f3803d01e22c1a084c025026d03ce288873112cd03c601e81da80ef0be41cb8dd317d62cd4078837900ee12ac0798e2f061d03c617c83971ba62fac59a837900ee12ac77240ed83820e1c03040db804a021e28081f5207e14fc7be8b6e80bf27541a6403d88ba27340f581810a361174014803d162a017c0ba80f1101a2c941df826916521ddc5e583e5187e2c8a02fc09508ba248c58a85390052141c01e897d01b603c461282ad162a0e0405183bf0eba0424395872916521b0435a86ff010e323c02f80ed03760bf421c40db812a248c58a850705ee203406d84af0eee306c0b68b2283d7060428d845d0052141c40a8b2511d609a459441818a36117401482f7007a060404a8b21162a248c29c81eb101a10b459283bf17a203c419d87ad06fa0dfc59181d70ac6139c5be80f91c1507ae04a845d12462c544be82ad1642102457e817f0a0e1b8c6148b22830300a428382f7102a2c84592873f0e8a14d447581e1075e2ca40c08b3507e62bf459181eb18c2248a0c0c50700521d141d7873f03c225f42588181124512c605184b101122bf4361868516fa2e9a28dc03d08ba2caa258d03701461afa22ec45d02cd07ae19d817f03d51176283803119850fce42184e70b910f36298852f12990dc60088c6a869714043d04341872a3ec219ec8371e6e4132142c5b908b904f62358fb1205e03f206dc0290a0e138c6878d07067e415a01ec4b1160e12c401e89cd01b6025409e8b15050a0ab64068b24850b2fbc57e80290a0e0bdc1b8836d1796306c591413d81b6025457e828516422c54491833b101a28bc5928537077e1eb41bf8b2320720f6c09e8b2683d73ef43b28d1681b722c41e6873f1b0200a4283874501b636341a5873f03d607c401490430a0e27fc1288e5b002905b64b386bd17a900f625885e70a0e1e841568341012a2c9c5908b15007a07d419e8b29185205b41e3c533164500f628387a1164e0bdc0148bd1055a2c9401e83c71646337c59443c79642248c0bf83f3145d0d061a08a8886970f34283834b0f9a2b3454c83c68963231c25843c78e7e07ac0f8850700521d141a589d5078e09445de829d0c9d12c60ed816781760e9452e40978f4214043428cc9012e059c640446f804a08140fa88a115450dc61348370867b00a433b81f5207e146c23742a1877232120d2c0bb14b505a62ca8edc821f1c4474340f1968a0e9457e403d964a248c4be8c4b164100867e781ff0bce00f40f981b5037631dc1508cc91cd23dd472985fd004214746d28ca702d206941b6833d0ad62ca45908b270c1e2bf454a810f01f21064078886e867b08a464f833d17ca12845928fb9162900860f9803d035631740ff85e7036a06ec73485fd004232dc04e83af096215ac351cb21160e2c94591832915fa0cd42cb852f18be1c544be456b83e612ea1ecc3d916e614bc5b844b1804207cc01e81b51cd206ac62e8cb7013a0ebc2fe85e70376332411484a106532c844918611160d06be5378a6b1afa29b20b4c1af03e631dc1508e691eea394c2fe865f02d106be0f98c770542329c0d28e691ca617f432f90590bae06bc832418f86522d645ad40a98152063a0c6c56b161105a6010818d02d2207c3eb445d9692) (q (ReplayFast.packedGroup 6 0x14b42cc4409950e2732200ccc905ea30242f58201184210ca1fec8810d52119432942dd82fa0ce416e439b86720e6a1f2c8210b2506660e381990b5d0f865938b2b0c822c8a1efc4c707aa221203bc07716290f6e38481b4879f3e2c592439f9c0e12dc7ae439b814632e443c438b83c2205a07fc29f023e03fa1b9c3d3104216421b8c1e519e10d2e410866503720d060e3829f04a10cf627b87fe8663133c31143118a6e2ed2187c2fb12e50c1e009879a85bf133c1fe42ad898e1f3a0c9c017172d04fe09f819285171b9400842859b96004213dc26d153901561b3805484db008400842698a6a30da133c5bd0bdd04d626b828a814b04d405242638be60e7a129c3af0e89092e298822a8117205436b86db072a1d0448684c501160bbc830422f83ca2f9a080c1710201089e14d899283e314c42684195898e0f4c44241818032410a0bac2f91df505c61e9859f09be391442b845310aa2a645bf88ce82df3dcc05186f88203300c2c684ad10d1031e7038f5d07a63abc343409789920eb2045c6591756031a008c0110bcd017e2d98f16807b16fc4cb4011802227340088c668037216c4f7853513d50046008801b026e022c0088175007a403428e816f0eee04041b6403d82e200f418b805f1392022c04b801115fa2c9458a853709aa36cc3918b21063613ec0ca857f09be0cbc0f085270b2a212202fc17502e2022c04b8011007a2bf480688b10a3a017c4508b2516561c2c1334175999605c6008801b026e02f421c80bb011600440b8900d07ba14740b7c50502dd05c601e808b030202f421c86d1077605d480688ef017629bc29b825282df098c00d816f13fa05c20f3c5b9169d06060c0803103d506060ba808b007a147405d84a114de22c480688a1078a29d453585bf0a6a36ca0bac0971aa905a61dd8510811705d4269809702d200f4008801b03022bf45918b1507760cb41bf8b21110e352c0ca857f083a1cac81f81e10d821dd459285790116179408c85a11651060600d8137164a0f14591801b026e0be418b8aad13622a544be88b103821ddc5ec86a282eb025c0b48011007a2bf4591801b026e2c941e2852f14f632d45d38db3065e1dac6588b2109f606542bf81e10aee1654293852b09c2183459380f919aa17320b4c169012e00440c085bf0b7a006c01e8317017a02ec018822d045e10e409b83df03ce07c41dd83dd044e2df45c9832d02ea2e2a113cedb05461fe20f8cb7716e63b6c13683c50fe9079e5a288a515363b6c13687f4830316f417c80bb00623b6c539416982d2025c01e80bb14820cc452e41698022006c09b8097002200f425088b10b8a0be43aa876d179a006c05d803118be29bc5368a4112b60f1453d81c11e360e1c129832f02e605a42a7417589f62da20a6ca2d0a7228ea079cb1d0a722cfa078d00f04f5025e1e7801080ef16fc5bc402d94ce3d145324011805a2734084803d005a004403b809712460eec57e833701e2403c279900f07763dcc2fa87210e5a32c4592897d16560dcc31d8c3f0af103c61dd833707b6314a04bc10900ee00440168ccd007a248c04b8afd066e03c40ba80f30a0a2e5458a40f38eee03ca078c0f116fa03ce0a68b24812f00f4079809682eb0c5c01b81f1092903ce0788b250a6a2caa078c337062e07c47b9871d17661e0c58a4097807a0c5c57d8b010a6a107c4b18b0280ef004401e802d00ee248c591853308122bf203bc10900ee0044016803d01e2248c04b8afd162a0a14592877705f22c8c3d982ad1641025e1428923012e248c26a87231ee62bf2078c02d199a22c458a4077802200b4666803d02ea2df403b8afd16461dc459240978a1a025c29a85311665025e5818b3901e22cf203bc91d1256249c497887311e9004601e802d199a01dc0f3801109da0bd40c082f51246109c17a84ed012e1ddc1258b24812f3b6c080401180ee0d2c01e81e700ee00b46668685157a0eec04b877712462c8c59280f3044e00444be41e7807a00b403b81e704d2248c58a84ed062e0e547918e1d075e0f8c5d5856303760b7c3088b2084f72c6c29a8b1e83cf079c01e802d00ee042434289230b8a09ec142c3c5164909ee3bb805716422c9459487911655079e03b802d199a00f418b834b03cd07c61d78f8f1d95079e58a830708d60cf47c74077807a00b4666807703e2248c5be81e7049609a4592424b989a284459041e7924600f41dd82f503cd089e6268d5109c62c820f8c03d00ee0eec0168ccd03e20c5c674851d201a06ec450832883e300f403b83bb05ea00b449181e7964603cc1b8897c80ef00b4666803d062e01dc0f3830f1629079e1a08b1483c71d4c4734077821200f4016892303c62c8c5be807705be2c8203bc317067205fc58a8a7b00ee2cf459d89810a62195c3aa88c30aa1078e0168ccd02eb0c4458a402d805a319a0b6c339168d00b605d802d199a00f4125838b03e204241dd80bb044e05b40f18a6f03ce10240ba871f0eae10042df817f0859079e2828f87194a3134136841d17fe2d220f1c505128224c44a385bf0f3209b437e841d17fd05b61dd877709aa32945e48bc50e4611ec24f8879175a10dc1f5816d1ee60ce45a688b911762d445a4802507ca13ec0f18bf682db25040b6893083c708d411b81e703c60b92113c3bb006202ec17a8121044e) (ReplayFast.packedGroup 6 0x1b145d889a3078a3312125c5b900260bd402a85331aa21612117ca2d1456254c51a8abd07060ee43a6834d1791081600981cd062a07440dd8055040a298447f8a8114aa29dc51985b91899081612585b9045e081452b89570dea294a117c22f11f108162dc80130a662e9c6a8872d04ba08141c18bcf1ae6116c05e89a91876283a12ec8dd07ee2402125ca2d1456254c51a844b146108be52f8a6302fa12fa102c961189a257205acf5f0169079e2998aaa816b01540dd81d114da015400982f514ba29444ad88fb14d60e0c195858480ab056c02a822f001e073c4038e09036a135c05a881502a33c541008d6d0d2902d61178807016a00c459340b580aa08bc0e7880702b6139417c8e09036a02d40a881e10efe17240f3879d16962e0c1b5893e82a33c941008d6d02a1079e117880709ca02d40e781b503c21dfc0f380bb164a248c58382ab1641079e2dc8b251246109c0f38b21066e2cba05ac22f00aa318c02a822f039e06d40fd820504ba3b3440384e50efe172400780b519c201e45c7837d11822df405d8b070aa22cda117c05502b6092c40a822f081313ac0e881b5036e0db40f68f151bea320c2c58e34845f08bc5db436d836a06dc1648201042216ba117c0550496205417c822f09ca06642d58577025a02ec4be8afd16460d845428b24825b139409686c8845f01541258685017620544be8afd16460d845928a8506d20db41178c9708111a161258055102a0c5c278870f0efe0f1c1be81bb017619ee5908b231afa2c922d5ceb906d9092e12580ee868714c40cb424b80aa056c1a184e50332092c2d981d10f8606d40db8091059214641008835081a02ec58389231ece0ebc1bb8c03199a0e3c07a8d7685af0c145d982d68a33139417c8d6e84970d0c28c840d09ca015417c824b0e9a0db405d897d16462a14592853f90ee3332125c40d16fa02ec125437b90fe0dea125c97d1646092c595451980aa02ec57e8b230e1e1dfc1c9837d0376306428c434386860f8605d8b2086870f841a1451999522cac05c88631529134e29a8cf087c335842068055066a314c1d780bb1806116c1bb837d199a3e3c1f081d10cf206d400581e106d6248a1a1c83500aa16cc3bf870f072630640dd837d01760d0a1a3c3c309850d0e5918ca91656218c666432b82fa0ce435b4055894e01545db40ef81762c9a02ac0ef0f2e0d0c02a832b081a146405d8787161501565be842700aa02321a1c0ef039e1e5c195834301760c5c29f8b23012216ac59043438b722df41a38806865720d407784f1100d03be2538bb7068603bc329832b09d607441e380bb09a519de005867889a70d8433b432b8ca60d0c07780bb06c20cac1b081e706da109c7ec86a481df0d0c26981d10ca602ec1b080ef0cef2bf4666838119d232b429c8b2a89a70d0c32980bb06c203bc195cafd07022c8c2998cac81df0d8426981e716fa1a940778ccd07760caa329c0bb12f90d0e2538bb701760bd400983430a17315c5834495960e015449143c786da11ec213434381760d0c1e38401802619e21e3c5b5002613c417a83c70b890d0e1a18b2905ea10021e3c3c71aa1100675c8b2086872ca4285801309e20bd40ad8343199a17145d88679098a1a2c6a885510ca610021a1c01309e20bd44be849506862c8c34e85c48687004c27881d1156e0c1c126ce8d1cee093219ec1fb19fd04b6009833d068604b2335c6d1145919963298d448cb303f4666465385e235b409744879c8e121a225c3830895193e27780130ef239d4097828f1e0d18be7ac881d1959105e52e811b12b50eae2ad8a748753250c49f8ca9128d0cfe26a8197190e23f2192c38111350a6627c84f1067e004c3d18343053234bc096841709220c4c19283a90c5e0eaa322ca750b6e29c218ace8f1d220c52311c5b70cae14c47b04615881a16dc65645f3817616122f7c0bb176226821a9c31518560d4c47341c3833e070c048415d8fbe1fdc0ae87e48bd7035c30a45e58032410c52e442f87ae3b647ad82df085d115670c862f08aa39122e6c67b04c517165d889cc889f13f44f686770912191422784148b670e5438745859762269206bc0d70b09150612d88a6885713e42a08abf101610aa2d8c0bb12b1168e05c8a968b3316641bb457f8afe300a2d0c711102116661c7842e8aff119c2c64579930e14e44bd45779a32346c1bb43cd879a252c29a8948885b05f421643fb86ee419c1fd85908ad70e046284551965614c4591453f960e2c8c4918a071629147647184d11315146e40a889e868320841a041258f8209440928440898b073480544b78fa62c642988b1e89633904035c5b11c6213340358e92895b1f041a044418882289463c434183720d040da44ab960e16fc5b3449f8cd61582237c027023508be5908b23164a08bc491442d8676235c3598ea28843226c12a8364868f073c0da81e1093e13bc23783470842248a1a3c36d02fa2e1c2168346893f1394590449586da3024592447b85ee344a237cb150b722dd2116c22d11350a5e1dc8381052d0cae195840883cf079c57e44658702331c628892486e314bc1b8416f878a05ba09ec2a30279117644089e88867047400f80d2885b0cd427e8677085a09546008605083a183471c8cec885b058437986eb083a1d2c43a4427960e16e45b1441f81be))) (q (ReplayFast.packedGroup 6 0x10040874115821e021c02a8953145607442008a29040a0e0451d8539022a331c5dc8a31066e024447a411587760ee44ce8c591469043e043866b02d2021c5368115029602540ac8087021e13e429982f71a6629040cf846e821f14cc6998383024229040878a6a829704540098750822b021c536811502b2076c043895b0706021c0ac895b033a0154520819911f6002c0a58a6f03860f74501414b829633320ccc533066e16846cc819f09420664537419d92b60e0c5208a6b066a0cb46638d99134a12841d7887a821f08b40874115810e29b40ac81db033a0564043801305ea0154277895b0706045453985f309422b3c0a58a6e822b0bd46048a6f178604520cfc5bd1d7229ca0cec15903b60564043801300aa34cc1c1819d014234cc1c1801305ea01542778a6b033e29bc6048a730b7a1b742f9419f8a66015427783b90ef62f244d285bf016a29d20cec533010e004c17a8a6b11f60ce46e885f282b328bc043c087094d05462778245033a054a05bc4f91b6d021e04380b717de015205bc3e1010e1e1c0a88087012a074433c8013036a078405d89231bde1bc4374897d016e2bf20a8c0bb010e1e1c043809505ee0c5c0a8897d0a1612545908b23002614cc1c1810f15f905460a882f7062e01542778b210eee248c0e28b25199a142c5918cc9002607845f38a9a82a30154277847a825f13bc0ac8151025d05a65f88054810f01545f880bb160e02ec043413185da06b4123412d801604b2043cb15017604c4043805502d2067c0e88205201e093414b83811f222c840488b2515860cdc4914297a01e074402a85c11302261c1dc8db312fe024446f8f730e4232c433c81b5000607841508982849b07444be8381079e0ee414b8c510122248a0cfc169010e04c402a81d118b20814021819f12fa0e04126829880870744277859f12060dbc02184c907f23a6c2c642999662273c29c8dd1066e19e40058924849b0e046638f91077608be29c89d6833f067c4be420583a217ac01b419f8702074462c8055139a1ddc1dd8cc701723d145908a950333000c0a54169810e2bf20aac24502a3186c783413181762c8c043897d1ab604c457e8b250772280c6b98c51052e1a94394892301861ad473e8090826301542778afd199a04c459084f51aa6052e6a184c5068104c61968cc7067a2732043c0bb010e004c33c8b22810f02ec04340b5816a071c4628154825b184c05080b5816a03a60e6845c816b0f6c0ac40a183363502043cb070a7a004c02a84ef014202d43098086816b02844be84a70a66004c17a805509de248c05a8b25077208142e240b5802601546a184ef01722a54262834a81431a2c4be84a7070614cc00982f51642248c19c8dd10b89021e0cf81310e1a340c1aa85d10a8e14aa02ac15b010e028440a8055001e073c4038e09036a135c0a84055816a056c04380a1025a01544ad8a4101d229b2096c815081103a6043805501420da447d8a2f11aa2054537815b0a7a0e1c2978755021e2ecc5358027060213940cc8c8309f2410c197857706da052c29340b5810e028440a831700aa13c4387877f0b660f1c1be8813037604b40d740a1814208bc36880b501d2021c02a822f11aa025453688fb148207443e18ccd19d206d453a81e10a7233c45718416816b03a4043805502b602d453640e9810e015411788d5012a256c52e88fb070614cc074829909f229040438055045e2354013841681d314cc53588970a8237a205ac1d109d602540098299156e199431c4087810e028602a80a1100d021e05a805514a201540b4808701d2063e005818081d3015451780e9010e063c12640e980aa021c0c780e9145e16e41838a4111f629d426885190a6a29ba183c055031e290453688fb14d6321c0e8817d0de21e32074c0e9010e002c1b380550bc90976309800b036a06dc745887d02b103a6043818f00aa03a44ad8387148103a602a8087031e28bc074824d80aa290447d8773094103a602a818f145e16e429e889d14ea15bc2988657195219043918ba70eae06ec22d876317fa2e8c0da81b71bb6300c79b854b03c20a541d683af1ce21a4c0b18bdb0c7e11dc265849906360c7c12d8173094a10dc1f68153098603a4318418f80aa05a42d9805514da16cc38783930efe30640dd837d00aa32a45178a7510c612820b4c83f146d021e043805514e1021e02a8a51010e01540c78a5d001605a402a867914d905a611785b900aa14cc26a8bc102d2256c1c18d7314dd05a629984d5178214f402a895b148233342888169075e1a0c317422f80aa28ba0c7c68b010f021c05ac055014300c4517408780aa063c0508a5100aa297402a80b50b7208bc02a80870497290419b8ac314dd021e4b0808712a908be46e88f706222402050c05514a202840c7805514ba316402a895b11f601544d283bb0ad629020c7c0a1060e1de4009824c816b28b44a98a3511ea2bfc51440a183a2015405a81bb145e063c5308a4511fe257c52a8381066e314468683af0776028405e89a7173628320c7ca5114ba16e447d8a07148102d60e8805505ea004c05a818f14c223fc4af8a8114aa14dc1dc8bb1134e08163508cc4831f02d4102805500260bd40e8822f0b72092c52b8a4f12ae063c5d383830e5a33642f7424b8b72004c17a80550496256447c8a63111e) (q (ReplayFast.packedGroup 6 0x381c224858e816b000c2f340a7870e029c076409f820a103a048c2f90b8d021e14487aa80ab167c27a868f088610c2021c2b31ef5008e12a838a800701545f8800305f20154277815b004607440da81b703c20a5416480870086043c40a904b016a0244100821102a608cc04f819114e5043e0218003004607440db8295036a078402a84ef04ba1dfc17c85c102b6043c5ef81510142027c5208111116a1ea40a98233032229644fc8965120a05bc4d6411180aa008c0e8810f036a06dc0a887c105363332087c04300aa000c011815b03a206d40f084ef04ba027c08781db1a6604844d280a319a229aa087c08709de074412e812f0b3204747f88ebd06420dd475d40b782d228f204fc0bb00870154001802302b6021c021809f016b20540e881b5036e0b243e184ef09f2320c0a887450a3622d410087a9101616a41a48526813f01540018023010e0be4021904b0eee20540e881b503c213bc12e892316422cac2698b24812313bc0e8825d036e37d4770812f01ea0e3c7138f128087015400180230086021e0e8877f036e06d43388fed042a091443e4043804601540e881b5036e0784277825d008602440a8809f010e02860f78c44813f008c0e881b5036e015404881510086078427781ed0f821c2436582471d2615840b9851f06fa400420282d68123015401181d1036a0784277825d160e02444be892316420b744e6409182b6015401181d1036a13bc12e87c3025e07b48068809048a054c146828110a5021e583897d12462c940b789cc8087008c0e8877f15f9008e0438ae1010e015400182f92096024408880870086015400182f92096205401183dd14e629d453788b31349021e050811114da010c0438111013e000c04881db151a000c53a81f111f502860c78002813f000c0c781110006015427786910bbe021c17c85c10f66027c52a8a8111fe29dc19b817d11921bc43b38def195e14542b8827d06163dca04fc111010e000c02a84ef0d220be43d9809f05f604c400180a1033a14bc19f81da8143295c5458a790b7e0d0a04fc2fb000628cc51588f5146228d44238c870229021e088809f1482000c088805502b6004c05a870f0efe021c3bb837d1e5e06ec0e381cd027a06ba04fc09f02222904001805509de09740e6800b0142184c1288e470d52148438783150c0e186408788e6813f0444001805509de1a4405b8cc302b604a4009809f0e1e1dfc7b18f2f024504a60888a40816f000c17c80550f6613bc348815b016e28a45228a3d148e23dc5218a4d0b7e0aaa011cee1026a008c3368128826b3c546418ee115721cd41d684cf026904562cb8588822302ec02140b58efe071c387801305f213bc26e80b50a12350c1fe8138816b1dfc0e681c70e1e0e4c1c6801309de1d1c1228d41051e176c20887c910ca31b2043c77f039a1c3c1c9838d0026021c6a186a90229021e3bf870f071a3e5404381cd07260be427784dd0c9e091408886a906e61f243a4409f8efe07340e3870f07260e347908013016a02dc33680a1055a094404f88e6808701540218bef00aa13bc0018043029605540c08195102a0da459289cd16422c8c1b88922832b205478a83d1190637d47708ab906fa1cd41d684cf07f204d41938e210c8e06dc0dd867a8303000c0aa815981221dda0aac05509de000c02185031985052e0018013062e0be4285404380060be402a80430f660244583800305f2015402187b30eee052c4be8afd0aa22c8c0c785a11245052e02a80030efe1c3c79781cd038e010c009813d9a86094409c810f821e333209cc38d0f92078a08ac4f507ca0f4c43287c90ea5010e0018115008604c609e8ccc825b13bc09640438086000c02a84ef02b604c42848cc282632c1c08a804302622bf45928b21164604e44e64131822a000c02a8ccd026206d40db81f703da0a6c12882450c3631bc7638bbc826313bc0e68155095904be0da87fb03da04c208ac0550086056c08a85090f4104a63bf81cd0e1e0e341ef84ad0f92239c12283130bb10456001877f0e1e3cbc1c680550086045405a8123999a03ee1518f8f08d6413407d40b58e1e0e3400984ef0d3602d41228344822b000c02a801302b6060405b410f88ce048c14f80fa813f005c37b81290f82027a05bc70f071a19b4156877f039a071c290801309de04bc1b1824518561aa412885d11c8e181a021cb0700060154277869100860244001805509de1a443bb8afd164215440cb4043800601542778691008602464db8ccc80870154001870f0cda010c66640878efe0734387838d002613bc05086a906e61f241a940438efe0734387838d002613bc1a5819505d209146a087c911061762001c0870cd6000c3cb810e8007043c02a800305ee02dc0018095021e021c02a8629080228bc02180410122096c699812114d60c9452040918332292a021c0870006015404a810f0802081451781d1036a07840cf4003822a076c043810f03a2000c048811500aa052c10280431a66092c0904003810e29440438055021e052c0e8811509de0564001800b036a07840d68c0918b205a40cc825b1a6604841928a6a835b045402a810f029608140e88159036a0784005819f810e06740908a6b054a33c20cec5bf14e906664b28a7d120a10b44d6416992aa290c4cf82dd11ed056633c810e8297) (ReplayFast.packedGroup 6 0x44440a85e70022035c06280db12663e0c614893081af24f406b81750221035e45f804a80b333dc124404b80221c02020c26d0022041402085f101e2066448f801101e202ec7fb40219eba0b340108632808331640dd81fb1cd231ec020810504da004400f8107053e339464e811d04320ebc128805903be110434580e31076214c20e860104aa3d7406b812d027214e405d804a827309b44d78aaf0176297c527901f147d04b60968539153e2c5c5648b05203e2bea096caa716262b4c598817b1749035e08280110af209b400885b10a7206644ba405980b202ac06b4107820e02ec096413195a614e4564412d820e041400885a30a722922083c10504da00447f7814d03322872082c011020a04441bd8c7b03f639a45548106822304445c48b250223004429a8b2b002214d45734105820a14d40088946820b1b3c4a040d78022035c29c853311ca36944a540d7802224ec47085311b4a24da05cc011120d02ce29c891a811b079c4358a60809729a45138a17149a296c53f83810f01008626f818f0b3e068c0828c088023008413680210152061c00888890f86074427581f319d23b0c0a9827f09690046008802101523a14502808c802300840128011009604c2054ce050151012e17c8dc28043004401b80210096027601b8110809714fc008403ba07a027201bc00300e10086008802118e6258c09c400d801a2332010c1d119d204e2008c021006e0044001804b0016066c01d80b300062b2400189ae809700dc00880031099008601b80110006008405c89130a66012c48b40b9800619dc096866701ae02e400189aa8173000c29980b901ad04b600184c501ae26ac29980b881af2a442998a088043004401b80208153035c3e240378212004401b80a901d3250429b893481af0a7434c40a9940a04ec4038284806f004401b8e0503fe394c0f98c77036a074407480a91cd61cf474440378022000c0108c59039e074401b89130a66245a01bc12d000608a462d83a7035e106483687fd061e25ba010c003038619dc0e34011806e019c06b801100422802008c0d70022280206bc53701ae00440e285e681af14dc0108aec806f019c01b404b9cba18cc17587468033006413284b4806f073402581ad03c604e4664900d054636d40f6865f006e139c0b7864d01ae113c6908ef5156507b60e6809503de07b456541ef839a35aa0f6c1cd19d206ec50085e715de2ba411d81490dc21b9c38f86e90d16415456b41e3839a078c2998a0083c7073441c41ad839a06b448841cd83fe00420d6c1ad03f612ea0d6c0111095012e0d6804b109a012c037890b033224220e3c9130a6e2462025c1ad0bce01bc50081ad0096179c29b81c580de2bb20e1cac110b906be56d853315a9012e02581ad8bfa0042025c04b00ce067e50080b38a6620e2025c04b00ab167c26f803715661c1433e81d7182d012e33f84f506ba015414580b301ca012c61640b38032035406c82d10166068c137404b809607f205cc0b91445066657a81978006019a0cac71913b9064661e8e3f1205063e1cf86871eb906060138c8080f705ec03d417d96d614e45ab416f806e104c32f841104c61734234864a82d30f4c2338c02818b140406281548217245479e839a801b003439b40c5816a05a408580c50cde25f40b7810b13ba1ac400b817b02d2031427f8b070d16248c19c8033014627320b7c16909ea2c820b4c4f51abe13f4062810b0296096c2de800300e202ec10f903314ea14c40dd8a6d036a161c70e410b89fa042c0a5ca73027b02ec594410b89ea042c05a8d5f00de096c2de80bb14ba29d429c821e821713d40018b21162a2a840338b2b10362852062ca8309ea03146af8b20818b052c0b4806f09fa1ddc0b4814b09ea13f427f813d018a05f4037810b0302206c0b7418196ce14e45aa416f8ed21c6c0bd833517520c0c28a8b77080a38a4370816e8217206c3af40c582d2052c40d875f09fa13fc0a5816900de135c7c1881b16ca2d9c38d853116be042c062830506fa0ddc2be8563037640cc12d8b06818b0314528410b82162c1a0bec06f02fa2d945b3898b10361d7c50a853116aa0fcc5af417d82f6135c19a8c151f060cd40bd901710361014392871b0ed23ca428a816f16ee38a4370416f97ae05ec11985150c1a1eda0b4c0b50295041e1eb810682ab17fc565415190ee04e20a5c501143e140405d8aca802f07ec63d801708e104f6280813d0006287c280813d00062bbc28084f509fa13fc09e814b000641b456e8af115d2236c38b876b19ce08f4565414b80061f4209eca83027a052c5db815101762a820a8c4ff09fa054427a83e082a30904206878f1ad22d920a5ca7109fe13f427a8a6b142629cc528817b066a08345fd413d8a021f442808a1f0a0213fc6b5906d15de13f427a850115e209ec57485b50c1e09046fc88da813b06d42c8821b07f5005e3678ed907ae3d6c0fd8c591efe005c3248591013a155c2014139959602f4547413586f23b441bb412f9a760de2043c7b30c2e30cc27384f71aa6334c0eb8da51c1208047bd82b304a2068c685819306b2021a094c50305ee1b4a091c599023a0ebc78c8440822b36942b2839d1eae364c2468e5908fe02ac31a411195da14bc575410f95da14d4579408b8df6022c79187c90dad041630f8e0c81db)))) (q (q (ReplayFast.packedGroup 6 0x6d40fd803b002200ac06b80f3014603841d0857881c32c0c29c8afa817306d40fd81e10076004401580b91872035c07083a101d203ce11789ca81d30044051887912f503864e3887915f5035e0da81fb0076004406d80d1138e028c4bb40d38262034456240b9862e0044423833901a202de5988539162d02760da8ce9036e0a7c044801f0082027405b81b501a207ec1788011005600ec06d80b102d220547f882f904da02e41af80bb005606a44cd89511432038451080a3067620aa05cc1b503f60784674803b201a137c2cf84f50322240c31287b30b1a148c1d7868d065e0c8405d81191336304450d40b7836a33a40db829f0112007c04e80d102d220540fd803b01b63fc417c80410bce15a40f0900d002200ac5fc89b3047208dc39186e9016e137c2cf84f50322115448186250f661634291837d15320ebc383832f08b20c6c51e40b7802205e40af86eb0e962f3401580b9016d034601d84e9072a167470e40b98dd21ac401d853d0022321c1048a52813b01040448ce9036a06dc14f801f013a14e40fd85e703c2004405c89b30d621ba400885e702f2057c375874b179a2fe411b823b047200ec29e802b134620f446880d1147e0e844ac80a302ce293c7af8cd114bd03460088569007614f41048a5f0b3e13d448186251b52148a05cc04104da027429c89ae813b179c1368011036a0784674810117f208e453a401f85e20784020826d007600440158201003e047404e80d1017214dc0698ff1022a166437b83af07a2039c06a8433083a09540808c9b0349034e020826d0022213c2f88bf9047229a205cc0d1013a01041368af7017206645c040d1813a010413680110a6a02e442785f117f208e47fb40b9823a007c020826d007600440158ff1022a166437b8aed075e0f4407385e701aa10cc0bc841d04aa2e945b0409d823a007c020826d0076004401580f115a22a947f881150b3205e437b83af07a2057c07386ef01aa10cc658841d085209545d28b111626048c5864089836e0a7c0da81e119d20104136803b201a004441087c104a2179c1018211042a084c05c8115013a2b445fc89b302f21b1405980d10a6a261c05180890ada20b2068c6c50d62004401d853d1302028c044802f105a00cc1f480c104f2107a059c9d30a6a275a04ec03b008209b480681b5104233a40f087c10bce06dc14f82510422085410980b9022a004404e8bf901a208e4059854313e902ce00880b3136503464c88535132d02e600885f101e22fe40cc823901a102ce008817902be1bac5e68d050d8a1ac45fc8235047200ec29e80a30446022425e802f105a0fa406f856d0a5a082a020c03b008202cc0e882fc8167010401d8003201a07441a0809d99d2043a025c2f51b8501060208187013a00ec00181d119d2012a04ec041030e0a04146809d102a00ec2d9843300061f0c0e880d3036e2dec09583af06f20df43e8801118a235aa04ec03b00820a041468433030e0bc41748201111101ae64e8ec519c9010617682f1007613ac3e181d1111233a40a9824504fe0a24720885301a6010404e8ba1114201aa04ec00300973fbc05d8130808300ec0e884eb020e2dec2c1836c807700ec020804b04da02a40c38ccd19920a8c2358f8f0c864042046c38716bd01c626784c911ce1c3a025c041009600ec0a8803b013a0102025c003007601c4020c55101760eaa01dc3d90212067c0cb804a80230104008803b009712dc05d808c80830044020853900960664595404b80820044025853900763fbc05d8ad280830104025803b1592004402fc0bb1fdd010605980b9000604442b480410bce017c29e803b01ae06d40f08095115e22b44e58b05162e371c37886eb0e462f343a580e902f6405c19a814504ee0654676843508fa144c1e183b70e9e1e1410540d78076000c0eb81bb016602e402085e700be025445788ad13962c1458b897b01ae03a63458afa81af206c3b489dd0e4640cc0bd8335202e1e046768515063610d423e83850bc60d1a059c11100be004426f80d701d202cc0ea82b5187902ce41080b281d306dc0dc81d51041035e008803b0006044402f81a310ae391431284df05da06440dd8355065e02e42f38afb01e628b4120840d108102e601d86d0816700840dc40858c2e17e47888e9b096618241ab808480bf00ec02f8921017602e202fc05f002214e40cc892e80bf012c01d80110166244a025c03b04da012c0e884eb1b8a2e84074404b802200ec084850c8077004401d804b04da041c0e788071cca281406b403b8076012e0258154807700441368e05020e04b406b8e6503ea00ec0dc84c907a61ee402f412d8312281409d800b02ae0a1413f81f320c9041e7028ba103a213ac0da81b70f62041c365818702a60914258410789d607447198e92820302ec513403b839a140473281f503721ee401d8eaf0d5205ac34340d780220f32025c04b0a62035c59180bb01ae156c02540d781ae00340808afd0006179c0838f830202004408880d701422c82083c1010222205458341018202000c08880d7001a20542f380bb14a23e0c52041018022044406b80a11abd031e1bb85570b1d02860638681014206e47348020818f031c05081a3020102860fc84df0c66075405081b6820b21941bb40db902a0fcc6c9839d03ae0f4c1df40d78006) (q (ReplayFast.packedGroup 6 0xbdc26d800905e209940718061040218143048581085200645be80a31c1a0592051c2f105ea136414387c70bae124c74f401989b6002403082650c1210a40cb80e3003212cc0f084d9014e017c24684890145029e07181e1000a0024053809d0099029e07181e109b2002405782f3021a03f40d8807d0922125c051cf2b049e0a4c04ec173013300045ed40898b020802030c00505ea0bdc14782910c42187c0b2405f85f2136c236859b0952182a02ec7ed0ffa200c40085450cb5010e00487c103a6010c0db4055837239a40da82c71a1101263f787e102821f8a020c001193100ee00282cf05a20262017c4d909b617ec136402d902a0252013c00109a9007e0008756803700040e080a6802b278418d4011900e09b2000cccd0036000402088b08003017c00d801f005a015403080490002009c01780bb0022296c29a8a568023000417d803b003e006c00881d7008200ac00a8892805f007c00d805f005a015403080490002009c00881bb028a1b845d1815f0d5e00ec0eb80b303ca26045868c9108562cb2013c815037605143708ba302be07840dc829f0d5e00ec0eb900d005e009c4ef402f902a262a013c815002200ec64880a300660cbc66d8b5c8003012400f81bb00be01840138255007600b400d802f102a00045a1402f805e14d4024801b00760174586808b1601017601785351711012600d80550022007c0dd805f028a1b9c643802f0a6a359c01d801b005a007c0dd805f00c2009c12a8001002201540a286e7190e1b845d1815f03c206e414f87610e3e4034008803b018a031c2b383af06360cbc66d8b48805f0154016802f009224e4059402f8076007c0e5900d0036015403081bb00be05143708ba302be07840dc829f04a209c401382550dce1aec35781d7005a0d9c29e81e50a761b34399802f133200044c4402f807614f400880a3191e00bc01983eb0712017408180de80c3007c0dd801100be01540a286e70d761b84357803b03ae006c1b3804104da14f40878569102a018402489750a762b7c0518c8f00ba1ccc643803307d612141c440618036010400f81bb002209b402f802d0076075c02a81450dce043c40a86bb1ad6321c044837d072a0274030896a8113004400f81bb00be01540a286e7003600ac020826d00761b8408788151ad6321c7f881690112403405881b9053e18cc073871f06ee0de41d780f50c220c7c18d841d065e035466d82e315b102c6020826d005a006c00f81bb00be00ec0eb8055028a1b9c370810f102a3fc40b480890e3e02c404e84e91c3a0e547a083af0b0618ac5b6832f063635aa058c1f9003e06c401d900d003605a40dd801100be01540a286e10d5e075c016802b039602c4020826d016e06a466e8cda816f00ec41486370c7a20bc41885590f950276008809d190e26f4051896c813b26ec051896a81132a64082405b889a105202ac01100be006c020826d02fe05e402a805b0a6a0404568405b80be00440bc804104da006c0bf8aed00ab05cc0b48ae90076137c2cf885718e205c422983228093007c0dd801100be05143708ba30dce006c40a802d008209b401d89e5138a321c0b089db04aa000670e83951e821c0c1e484610002219470a8cfd10320b82016c01b00b6017c008802b008209b400f81bb007640340eb81cb1fe204942cc86f701ce10cc12a810f004f32ec008401b80aa007c01d81d700be01bc00d8579033216c200dc01b0076007c0e5900d00aa004402f8179037634143708ba302be07840dc829f03ae00ac03580b113661aec3588d9d00de010413680eb0a7a01240178033004e0cbc17a8cdb035202242e0802d01e60304647882700ba0df405f865d19fa174c417402d802205e46ce803b0332096c05d802c811300440bc86b1005e01bc127882704460302024c06f0022028c079819913cd009e00d803b003e072c0eb80110056015402f8179037634143708ba302be078403580b103720a7c4d986b100de4034020826d00660cbc66d81a90f7a02240138048811300444238199011205b45a0408980220cec19b817c803700ec00f81cb00aa004402f8179037634143708ba302be078401581d700d601bc078801b033202ec6d38ff71701017e02085e680ab01042f3804104da022402f804104da2804044804104da14dc576804104da007c09f8011007600ac02a81d7199207ec4b88add1382042c5744055807606ec8068cc903f607e402a8cdb065e270456e8aef10f208ec5494089808209b4565405b8076004401588f1085d007e020803b002240341368ce9036a06dc14f808905e2007c2f3809d00b6137c2cf84f5032230f448186250a4a148c24b837d02e60a0419783f9069e02dc09889b30d621ba4019830101ad02de01d890306fa00440da81e119d220542bf83af016e034c06b8c38816f00441808c510dd226cc563405b836a07ec2f3856903c209b401d8011005606a442880b905f6034405b80db102a0d7c423887100b626cc4dc80a312d1016e00886e9190e0c0402d8978816f00ec29e801102622fe44d9815f0d621ba43758bcd0e9634141548209016d034617d801101a204c44d986b100660cec05b40d18076004401580db102a02c41af8847105502e600881b503c2034c5fc89b30e461ac405c80d7005e030440a80d115f10306060814c81af) (ReplayFast.packedGroup 6 0x23445e406b84da004470281f300d503364ef894f11d227cc1c883391e4e27643a5876d0e1e004c06640e784da135c072cccd01b6033a071cb4916962d34330893081c3004c63540db85da009406d40df84da00a40678ccc8053141c01482ed01b709840c240d990ee03ea057c2f7015d035e01e897c81ab108c491400580060012069c5bb04d1034613682828137165404d40cf90c20a6c3e240cd86fa33aa065c1791089031e260804c8183379c02640bf95ca2c5204bc3d1012e37d205cc81b00a502de39e8758812f0ddc835848b012d015e1e280568167065c0598acb0166065c2ff40b3a04609b202fcafd162a2c841c0805e816305e403e40af8eee15245be40ad979a0132000c0010b4102ae000811a814f000430a40a38002147204ec00109a1015e000805681370004424409980022092049c001045502260008da0810b000461840818002143a03ec001047d01e6000865080eb000422b40738002416a036c0011bc901a6000898e80cf000427940618002173a02fc0011f2101760008d2880b7000465640558002376a029c0010ebd0146000875a809b00043aa404980022e9a023c0010a9d010e000857280830024649403b800217d201cc001188100be30b84f70c120b4c451401980123c9200ac4db13a21822004c4d9100e00140178154800b0054033803903f6010c00480e30009002605584db001200e4021826501c6018400c888d0c0900e60558bc710b231e2002c0ab005e00140c98df100323bbc06c804f007609ba00cc005024e224404d4015803200540cb877705ea0bdc01c80470176076c5398a41134a0eec12d8cf9008230fc53640478002065c3bb82f505ee136426d8afd160e1d5c4e683bb104a2f2467c8b2506fa095c591403985f2157a00ac001032e00643bb85e705ea0bdc17c84db001200e400a841d1de6012407180e5121e033c0668c890862017424e84a91dd601443ab871f174601340f0815d0b2606d40dd804711b205ec4f0831e80a3136402d845e809b179c17a82f705f2093c0b18dc70db21fb43f887d90fe61fa43f787eb0f7610f416285e108f227841f485690ce9012600282f505ee3e7c0b24015800200e400c81970eee179c00280090092038c06c80d5009a014c12a8eb101260cbc3ab8ba31a62136c2c980010eae1c7c17b82f9043e00540c640498072006401780050012015406c8ee901ca243c028805d0091015613782cf00a9017617a84d908323fcc20a8491092601f479d85d680930124124805b049d01262f3805d05aa09444c9822703a604ac21c80a70091017673481b905960942028c0e50072001400480ad01620224028404f800a038c16c4039800205cc00c81970eee011c0dd8e9d17b5006600c82e705d2092400c826b05d2136c01c804f1d5e39ca027c2f500ba00bc00c8197000a13647048f0720ba017c2ee8ff3009d017e0cb8c7f009d017600c81d71c1100e600c8e09003200e4027cccd023e0a7c07b4039832e0064135803903ae179c0398069009e1334247810d087201740dc82cb014e1fbc3df87e70fba0204476405d85ce19a417a841916fa136426d81e105aa07e46c28ee900ba107402f80991af2028a02fc2f505ee2362027c26b05ce017c07f81128073136426d86171e223c1c2aa80848033002400c804f007201d40368e6904a101d601c804f032e0bd426c82f90012027412882b705720aec03e8075049e02bc03c857a813b0064002800904ca038c06c841d036a00141438053065e06ec04e40a3800233ea04ec233032e179c0a4800105ee1b845e6871f0eaa0c74255406d84ca038c036407989223a7c20a83a31146131c61e868880db01848104039803200e40da405b89b2176c15d85d48073333401c81bb009e065c017800505ea0bdc17c84db0012016c12881a7057a0ac407b905301fa11b4265862d02ca032c066860880b70bd40cb8b7d000a0bdc26d800904ca038c0308609085205940b9804780021e9c2f34039809e001417a82f709b6002401c825104ca038c03086090852028c0b24039809e016c03680af0072065c017800505ea0bdc26c8009056e0afc0ee82b11e0e177482e8517008e122432c405b805e001417a82f70012016c12881a7137e0134231805080b7001426d800904ca038c030860901460132027c197000a0bd426c800905de0bc4056804f00f207640a1821700a23bc4124805b1d8101e600c81b4809f02b41778019032e001417a84d905f2136c004809d042e068410e807900ea126471f85610746132426783f107f215342c7804f0d1218140678602813b002400c80ad000a014402680e50113072417a82f705f2088403c807507fe12641ad85a9074500660cb800505ea0bdc26c82f90012006417780ad041e084410a804d00a201e403a80e506b612641fc8e55093e0e8a00cc089003207840cb85e705f2094411381d3132610e423982af014e027402440a7832e0be418440898032065c01784d916fa022410880a70c2e069a044c1971ee20be403b82f709560eec5be8019005e0014044905d0c2e02c41288227199902c600282f505ee0024056820f00a20d6c03c4089805e001417a82f709b2002404480a7015a083c026805108c601e2053c25113260ad415785d68113078426c84db0a4a330477c80888033065c017800505ea))) (q (q (ReplayFast.packedGroup 6 0x4c01b800d015e0174014813d003e014c3ba8073164a27340f28069010900a60008037002600340458a8300260034314805d000200dc05780f913860cbc044400d9ac60034000803700ba008e5928b2b16520ef44e6400d8026008c26f800d000200dc02b813506fa13dc5be88b7000e358c05d801f00e600a40538b010132271a014cb3b013227da011c001006e003400988b7000e00760218d62801b00040ad88b50026045400681b70372072c10082d51a42004c0008037003a008c09a84c7005100360098bdf09ce00040ad88b5006e001c01784cd099e0e3c1bb83af07ea158c0dd81cb003a0a7c1288045001a016425583cf01aa3dc41d98f8480b300e411c8328808b186c20a85db0466000401b8039008612aa017c013026a0e541be82f91b6e00040ad88b5006e00a4263880500460a7c30c8001000610a43038255103e09943db825108a237fc0f081630de21ba422c8a828053004c1cc839509ce00040018a99082a00a42ae8f2b00b21772014c00102b6004c08a8037113e00a42338822805312e45bd401d899a0e3c09740138026358c0008003005e179c01b805d008a01d400e80870052014a043cb7d1ee21ddc7c28b2303ca04a45f38f86803b000400185e7006e021c7b887771f0a2c8c06a81e50a063d4400e8252810f000400185e700a60216014800080eb000400185e7006e2cb41e780b8808b0174003802f008a359c000803700aa012465882f90f6604f4039806903ca2732034cc85075e01a2039c001006e2caa034c4f918d1011627c805d000e33cc00080030bce00dc022405d8176001a02acbef16f900be0098001000e000c2f38001006e35846418c9707a23b846fa877708b602ec026801f179a2e8c4f1802f0366006404b82df156900be0008037125a032c493892f125224940178230809716dc0634013999a004c00080030bce00dc17c8007001e010c3d980bb008b2c9c5918b2b10e62bf2021c001004a014c05d802990362c82012c001006e3e1c7c18f84801f000401b87770006179c17c8007009a012400f8bcd19622e8c4f180bb027a2c9459589230cc62734649800e8047000401b83e31195004e003802509da004c32980070176000400185e716462c940e08001006e3334345892302f226cc03a82db1b76367439180231ee1009600080030bce001c01280ef000200dc05d8b7d009a007c5e68ba31f36278c02240258002000c1278037113a001c2f38029048202ec5be804d0092007c0298bcd17fa2e8c40d814913c606ec0128043008b1a2c4934043836e195c311805501860e5c1c9811710d900a60778006804b261c5988df7125d004e31383971ba62f8c640885f07aa07a2007c11d0d3e348414a87a508b6208c1bc40078026001c00080030bce29ac5378a5d05f2009427b87b3000201bc3228a71003e2e8c0268bcd13c623ec5d98899112a000c517820d017a282c34580411482256c0a48147001e06ec0df81bd02ee00c453681b5085600440f08a5106fa02140b1840700b60f041da825908160b92012c0010006179c537800114e628bc12d806f14ea16ec001857508ea269420e80d11721004e00380010006179c037802514d629bc53a8a730b7600a452883b9003e1c7c18d8013145d00be0f080d2804b29bc02283b9000200941b380070006179c53584f700963e8c538805d1482024c47d8087065e342c74d81730b2a00bc03486e10dce2f344d287751782013400c804312b618ec03940878002000c2f380450772001c535802509ee012c538805d1482024c47d815b06362b0c38f895b0ede021c536402f8002000c2f384f7028a051c0dd82331e221eac2fc86ed06b2111445585531a160cc401783b0812705e47b98f670e3a10145e68c1280bb000400185e7004a01140038a6b09ee012c2578a708097000400185c10b6e013400f8bcd009629042718099134a08a447d8179041a051a025c5b7003e1c7c1dc8f73062223ec020895a808b000400185e714a200a609f8a2e804b000400185e700de29d2009c32f0b7e007c5d180510f2a0124658867304b6099c23a85950632010a007c04d179a07041c380930292172c02e400b803e2e8c0268bcd13c60002003c0010006179c0378007033a28ba003c001000602e42f34001813a0554000800701761b4401281371712012c5418013001e002c699812107021e4c6b18507005201140548a8d0155004e04e8155000e02ec012804b1506000436880a30cf2062c0c189a514da29ac19681da800f02cc056809d02aa000406684db0a0e13ec403855f1ace358c01283b9025a001c0098a8308ca25f2066c09d01ca0552059c10902a902b60aa802502aa135c04e84d9000e053c06d82fd1999028e0d58c5c813b09b40aa408d852a3152038c0ad184d01ae11d803880af0e3c2d3862b1e6d00461bc8377036a16940db400182aa09b4000810701663332000c0e703d6039c1368011101e0002008ccc30a0a0562000c0df04da039c008812d05f2015c5ae8b83127a263400080e11691015e06f826d01ce0044096805716c225044c8809d00a62d3435e870f0efe004c1be81bb2056323c4fa405784da037c0738011025a3334067806b019a0234387877f002601c41be8f2f0376338c06c83a91afa015c5af408d811a038c5a1408d804e1ba439180a317a6) (ReplayFast.packedGroup 5 0x1822015c02d1245007e00f8d63005600be40a800c80570004007817900de007c6b1802b05f600bc03b8b1500f2030411d825b04aa2dd45bb8bef06c900be007800b003e358c007813f000201bc01582fb015e1ddc5be8b2317de0dfc2108f84803f000400185e7006e0cdc0008179003e023c7b9803b18a21c74392847d0d5a2f345f98035093605140b0843f04ea170c15482250d55007e000803700660cdc01f830108fa007c370849b0b8605e436a80350d621ab4378871d0582058418e82c304e617a41128435094600ba019c3af066e000401b803f06020df41bb847d07ce05e438f86af17460c74041803500660b040b0841d086a128c06e8133040e095402184c3014a35c41c08b1480870194445403f82f20cdc389871b0dd21c7c3578ba317ca009c18e803502c2126c0a285c3086a128c06482750bd2089415484250e4e090a01bc3370002003c241869702f2022417f8c530e26128c3578ba3006a0b040b0843b04ea0b0c2f48225005f109412f86a70e850076001801d00fe248c5838aa1162a0064114806f12fa2bf43bb805f00da0c4401783af164a10e40628c5918f607ec14d80ec805f01443ca80270dd201243b1872d0d7201b41888ba90bee3a8c1d7801b17162e7c5cc832f063217b45c940298902027a011c1790181007600b800c80270184000400781620002002c2fb1ace004c02e8b0700ba003458a8007001e017400e83b900020a9c017806d0002023c0378b21124625f4014800500322c9c3d98022805f000400e8007001e0ee404782a700ba01bc001877716fa3e1449187b30012035c1c08ac30d4a23cc1978405083a342c0278c048053009c391831b065e014c5f28241081a01c40408dc1037618340b981b50a56078404d401d80ba2bf2009c001001e01bc0068095002602bc03b80551f0e3e141e780d5189204fc5914013801a02540078001003e014c5d18be513c624d409f8922802300fc592400f816a0002006c0010006179c6668013000e00340148011001e358a008c007002600340148001006e00747a08e1d1e460e541e58805005e16b40088eb51c0216a40ea8043083611846664043872a3d041a8861d19fa383c40c84870c0d00760038013001a00a40218bdf0039010e02e8007002600340008037008613dc5be8073164e009c374824106c20204025860d02e614a41978e4b1505010e000803716fa00a40268043161e2c2439c8af8805f38741e584e9072a0be46db8bdf11a63ad4186872f0ac6111c22981cb0f6e02dc3034029800200dc05780bb1bea116c64b8c83027a014c5f2807300022c9459087a502f60232006c0070002)) (q (ReplayFast.packedGroup 4 0xe946b180bb0026008403e817312b63a8c00a801b065e27c442b89f28043003c00080bb18b206ec01c806b046e06ec00183a51ac602f44ad80270dd21aec1c08ea300c6016c19980288033000403780030eee2df401e85bf074a01ec5c58d630c2e138400a807d1ee205cc62c8c7b1c8a1f541f74009803a000400b800f00de006406a877716fa16fc00487b300f62e2a00cc00f0002009c05d87231782004c0128021003223ea012c003074a358c43c8c2300fa0cbc0b98a6b10ae29b2010c04111d1007600b800f003a01040168d6305f60094009804d004e02ec36888c9065e1db45e68a6b000201bc050895b14da3c6c0b98031000201bc06280a10a4e16546998a6d03820e1c023401d8242005e00080030bce0004037802b1ac600cc00e8c5918f6005c0fd81bb056200d406a8b7d00ee006406b83810f022c840108655164500d60198c5918f60ac40fd800100de0314001802700a62f0440d803512462c8400c802112fa03b467a8b22804b00040378b7d00ee02440124033806600d6000802b1ac601bc4918b1516560be47c18b2101422c8c020897d03820e1c65485c7164d00ce0158d631246273400a804112f900561dd800100de031403683810d4a019c663877716fa221c202832f1f0a171c30b841d0af63a6c68580150fb6) (ReplayFast.packedGroup 3 0x51506001c00080031ac60bd4007806f0012002c5be84ed181200345928b1507721a2c4918f211366313c590400b801e001c005868b1245001e007800701761a2c47d40038002003c0378003005e025400883a500ee24d405f802280230004001802f012a0bd40078009162a248c0bc801309da12bc3148c0916422c8c00886e3030225f2009c00f000200bc04a892300de2df4005400982960024009868b0002000c550892300de1ddc00540138012003c05d85bd0d16002c47d40099506001600f80050002005c007801d00120064026876d004e1ba435d85690006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24517 : (runProg 6 (evenMask 217) (s24517,get4 s24517 0) p24517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h69 h74 h75 h85 h89 h105 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24517 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4660,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1199,Z7161,Z1199,Z1199⟩,(R u112 Z2074 112),Z3044⟩,⟨⟨Z308,Z6085,Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z7283 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2361 48),Z3255⟩,⟨⟨Z676,(R Z6760 u74 74),Z676,Z676⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7693 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2614 113),Z3555⟩,⟨⟨Z1010,(R Z6988 u89 89),Z1010,Z1010⟩,⟨Z1931,Z7814,Z1931,Z1931⟩,Z2822,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1250,(R Z7221 u74 74),Z1250,Z1250⟩,Z2206,Z3088⟩,⟨⟨Z353,Z6381,Z353,Z353⟩,⟨(R u85 Z1507 85),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2403 48),Z3326⟩,⟨⟨Z765,(R Z6831 u89 89),Z765,Z765⟩,⟨Z1796,(R (R (R Z7712 u41 41) u89 89) u105 105),Z1796,Z1796⟩,Z2674,Z3645⟩,⟨⟨Z1034,(R Z7044 u74 74),Z1034,Z1034⟩,⟨Z1969,Z7845,Z1969,Z1969⟩,Z2869,Z3866⟩⟩,⟨⟨⟨Z180,Z4913,Z180,Z180⟩,⟨Z1327,(R (R (R Z7250 u41 41) u74 74) u105 105),Z1327,Z1327⟩,(R u48 Z2260 48),Z3130⟩,⟨⟨(R u9 Z462 9),Z6557,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1561 96),Z7558,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2469 48),Z3384⟩,⟨⟨Z894,(R (R Z6865 u41 41) u105 105),Z894,Z894⟩,⟨Z1846,Z7733,Z1846,Z1846⟩,Z2743,Z3722⟩,⟨⟨Z1114,(R (R Z7100 u41 41) u105 105),Z1114,Z1114⟩,Z1994,Z2946,Z4052⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4936,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u75 Z1394 75),(R Z7267 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2330,Z3190⟩,⟨⟨Z591,Z6723,Z591,Z591⟩,⟨(R u32 Z1638 32),(R (R Z7605 u41 41) u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2550 113),Z3489⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6913 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1868,(R (R Z7778 u41 41) u105 105),Z1868,Z1868⟩,(R Z2782 u117 117),Z3793⟩,⟨⟨Z1148,Z7139,Z1148,Z1148⟩,Z2027,Z3006,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4734,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1215 32),(R Z7194 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2151,(R Z3049 u121 121)⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6142 u41 41) u105 105),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),(R Z7288 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2375 112),Z3261⟩,⟨⟨Z697,(R Z6795 u89 89),Z697,Z697⟩,⟨Z1751,(R Z7699 u89 89),Z1751,Z1751⟩,Z2626,Z3594⟩,⟨⟨Z1018,Z7000,Z1018,Z1018⟩,⟨Z1945,(R (R Z7821 u41 41) u105 105),Z1945,Z1945⟩,Z2833,Z3845⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4788,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u9 Z1264 9),(R (R Z7238 u74 74) u89 89),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u75 Z2225 75),Z3101⟩,⟨⟨Z379,Z6445,Z379,Z379⟩,⟨(R u32 Z1530 32),Z7526,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2428 112),Z3337⟩,⟨⟨Z770,(R Z6835 u89 89),Z770,Z770⟩,⟨Z1814,(R (R (R Z7716 u41 41) u89 89) u105 105),Z1814,Z1814⟩,Z2678,Z3661⟩,⟨⟨Z1038,(R Z7049 u74 74),Z1038,Z1038⟩,Z1974,Z2879,Z3873⟩⟩,⟨⟨⟨Z185,Z4918,Z185,Z185⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7254 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u112 Z2274 112),Z3147⟩,⟨⟨Z475,(R (R Z6601 u41 41) u105 105),Z475,Z475⟩,⟨(R u96 Z1600 96),(R Z7580 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2474 112),Z3395⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6874,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1852,(R (R Z7748 u41 41) u105 105),Z1852,Z1852⟩,Z2754,Z3759⟩,⟨⟨(R u85 Z1124 85),(R Z7119 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2006,Z2962,Z4104⟩⟩,⟨⟨⟨Z287,Z5064,Z287,Z287⟩,⟨Z1404,(R Z7271 u74 74),Z1404,Z1404⟩,Z2337,Z3206⟩,⟨⟨(R Z617 u74 74),(R (R Z6741 u41 41) u105 105),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1644 96),(R (R Z7612 u41 41) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2554 113),Z3496⟩,⟨⟨(R Z983 u81 81),(R Z6960 u89 89),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1873,Z7783,Z1873,Z1873⟩,Z2787,Z3800⟩,⟨⟨(R Z1172 u21 21),Z7146,(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u48 Z2035 48),Z3015,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4740,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1232 96),(R Z7202 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2176,Z3067⟩,⟨⟨Z334,(R Z6193 u74 74),Z334,Z334⟩,⟨(R u96 Z1458 96),Z7418,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2385 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z719 u74 74),(R Z6807 u89 89),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1761,(R Z7703 u89 89),Z1761,Z1761⟩,Z2648,Z3632⟩,⟨⟨Z1023,(R (R Z7018 u41 41) u105 105),Z1023,Z1023⟩,⟨Z1954,(R (R Z7825 u41 41) u105 105),Z1954,Z1954⟩,(R Z2837 u117 117),Z3852⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4798,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1276 u17 17),(R (R Z7242 u74 74) u89 89),(R Z1276 u17 17),(R Z1276 u17 17)⟩,(R Z2236 u105 105),Z3108⟩,⟨⟨Z400,(R (R (R Z6505 u41 41) u89 89) u105 105),Z400,Z400⟩,⟨(R u96 Z1547 96),Z7542,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2432 112),Z3357⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6841 u41 41) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,(R Z7722 u89 89),Z1819,Z1819⟩,(R u49 Z2686 49),Z3670⟩,⟨⟨(R u85 Z1070 85),(R (R Z7075 u41 41) u105 105),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z1978,Z2891,Z3877⟩⟩,⟨⟨⟨Z190,Z4922,Z190,Z190⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R Z7258 u41 41) u74 74) u105 105),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u112 Z2281 112),(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R u75 Z557 75),(R (R Z6643 u41 41) u105 105),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1604 96),(R Z7584 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2487 112),Z3436⟩,⟨⟨(R Z930 u81 81),(R Z6904 u74 74),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1858,(R (R Z7752 u41 41) u105 105),Z1858,Z1858⟩,(R Z2759 u50 50),Z3763⟩,⟨⟨(R u85 Z1128 85),(R Z7123 u89 89),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2016,Z2988,Z4160⟩⟩,⟨⟨⟨Z291,Z5317,Z291,Z291⟩,⟨Z1413,(R (R (R Z7275 u41 41) u74 74) u105 105),Z1413,Z1413⟩,(R Z2344 u105 105),Z3211⟩,⟨⟨Z648,(R Z6750 u74 74),Z648,Z648⟩,⟨(R u96 Z1652 96),(R (R Z7616 u41 41) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2558 113),Z3505⟩,⟨⟨(R Z988 u81 81),(R (R Z6964 u41 41) u105 105),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7798 u41 41) u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2797,Z3813⟩,⟨⟨(R u85 Z1185 85),(R (R Z7152 u41 41) u105 105),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u112 Z2058 112),(R Z3023 u51 51),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4747,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u96 Z1241 96),(R Z7217 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2186 u74 74) u105 105),Z3081⟩,⟨⟨(R Z347 u69 69),(R (R (R Z6207 u41 41) u74 74) u105 105),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1490 u21 21),(R (R Z7461 u41 41) u105 105),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2389 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z724,Z6814,Z724,Z724⟩,⟨Z1770,(R Z7707 u89 89),Z1770,Z1770⟩,Z2665,Z3639⟩,⟨⟨Z1028,Z7033,Z1028,Z1028⟩,⟨Z1958,(R (R Z7829 u41 41) u105 105),Z1958,Z1958⟩,Z2864,Z3860⟩⟩,⟨⟨⟨Z174,Z4906,Z174,Z174⟩,⟨Z1315,(R (R Z7246 u74 74) u89 89),Z1315,Z1315⟩,(R u48 Z2248 48),Z3115⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z6541 u41 41) u105 105),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1557 96),(R (R Z7548 u41 41) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2436 112),Z3375⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6859,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,(R Z7726 u89 89),Z1828,Z1828⟩,(R u49 Z2698 49),Z3713⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7096 u89 89),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z1989,(R u49 Z2902 49),Z3976⟩⟩,⟨⟨⟨Z247,Z4928,Z247,Z247⟩,⟨Z1371,(R Z7263 u74 74),Z1371,Z1371⟩,Z2292,Z3179⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z6685,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1608 96),Z7591,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2509 113),Z3456⟩,⟨⟨(R Z934 u81 81),(R Z6909 u74 74),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1864,Z7771,Z1864,Z1864⟩,Z2778,Z3769⟩,⟨⟨Z1137,(R (R Z7130 u41 41) u105 105),Z1137,Z1137⟩,Z2022,(R Z2995 u121 121),Z4204⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5678,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1425 32),(R Z7279 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2349 48),Z3249⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6756 u74 74),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7688 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2604 113),Z3528⟩,⟨⟨Z992,(R Z6983 u89 89),Z992,Z992⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7802 u41 41) u105 105),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R Z2813 u51 51),Z3823⟩,⟨⟨(R u85 Z1189 85),(R (R Z7156 u41 41) u105 105),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u112 Z2067 112),Z3032,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z7162,Z1201,Z1201⟩,(R u112 Z2076 112),(R Z3046 u121 121)⟩,⟨⟨Z310,Z6089,Z310,Z310⟩,⟨(R u96 Z1445 96),(R Z7284 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2362 48),Z3258⟩,⟨⟨Z689,(R Z6761 u74 74),Z689,Z689⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7696 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2615 113),Z3569⟩,⟨⟨Z1015,(R Z6989 u89 89),Z1015,Z1015⟩,⟨Z1934,(R (R Z7818 u41 41) u105 105),Z1934,Z1934⟩,Z2823,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4775,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u9 Z1257 9),(R Z7222 u74 74),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R (R Z2211 u11 11) u41 41),Z3092⟩,⟨⟨Z354,Z6385,Z354,Z354⟩,⟨(R u85 Z1512 85),(R Z7516 u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2406 48),Z3328⟩,⟨⟨Z766,(R (R (R Z6832 u41 41) u89 89) u105 105),Z766,Z766⟩,⟨Z1798,(R (R (R Z7713 u41 41) u89 89) u105 105),Z1798,Z1798⟩,Z2675,Z3649⟩,⟨⟨Z1035,(R Z7045 u74 74),Z1035,Z1035⟩,Z1971,Z2870,Z3868⟩⟩,⟨⟨⟨Z182,Z4915,Z182,Z182⟩,⟨Z1330,(R Z7251 u74 74),Z1330,Z1330⟩,(R u48 Z2261 48),Z3131⟩,⟨⟨(R u9 Z466 9),Z6569,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1577 32),Z7563,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2471 48),Z3385⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6866 u41 41) u105 105),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1847,(R (R Z7734 u41 41) u105 105),Z1847,Z1847⟩,Z2744,Z3724⟩,⟨⟨(R Z1117 u21 21),Z7104,(R Z1117 u21 21),(R Z1117 u21 21)⟩,Z1995,Z2956,Z4056⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5059,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1395,(R Z7268 u74 74),Z1395,Z1395⟩,Z2331,Z3191⟩,⟨⟨(R u75 Z599 75),(R (R Z6724 u41 41) u105 105),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1639 32),Z7607,(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u113 Z2551 113),Z3491⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6914 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1869,(R (R Z7779 u41 41) u105 105),Z1869,Z1869⟩,(R Z2783 u117 117),Z3794⟩,⟨⟨Z1158,Z7140,Z1158,Z1158⟩,Z2028,Z3009,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1216 32),(R (R (R Z7195 u41 41) u74 74) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2153,(R Z3051 u121 121)⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6143 u41 41) u105 105),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),(R Z7289 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2376 112),Z3262⟩,⟨⟨Z705,Z6798,Z705,Z705⟩,⟨Z1757,(R Z7700 u89 89),Z1757,Z1757⟩,Z2628,Z3613⟩,⟨⟨Z1019,(R (R Z7002 u41 41) u105 105),Z1019,Z1019⟩,⟨Z1948,(R (R Z7822 u41 41) u105 105),Z1948,Z1948⟩,(R Z2834 u117 117),Z3847⟩⟩,⟨⟨⟨Z141,Z4789,Z141,Z141⟩,⟨(R u9 Z1266 9),(R (R Z7239 u74 74) u89 89),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u75 Z2233 75),Z3103⟩,⟨⟨Z380,(R Z6493 u89 89),Z380,Z380⟩,⟨(R u32 Z1532 32),Z7528,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2429 112),Z3339⟩,⟨⟨Z774,(R Z6836 u89 89),Z774,Z774⟩,⟨Z1815,(R (R (R Z7717 u41 41) u89 89) u105 105),Z1815,Z1815⟩,Z2679,Z3663⟩,⟨⟨Z1039,(R Z7050 u74 74),Z1039,Z1039⟩,Z1975,Z2887,Z3874⟩⟩,⟨⟨⟨Z187,Z4919,Z187,Z187⟩,⟨(R Z1355 u89 89),(R Z7255 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2275 112),(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R u75 Z544 75),Z6609,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1601 96),(R (R (R Z7581 u41 41) u89 89) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2477 112),Z3397⟩,⟨⟨Z921,Z6877,Z921,Z921⟩,⟨Z1853,(R (R Z7749 u41 41) u105 105),Z1853,Z1853⟩,(R Z2755 u50 50),Z3760⟩,⟨⟨(R u85 Z1125 85),(R Z7120 u89 89),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2007,Z2965,Z4116⟩⟩,⟨⟨⟨Z288,Z5066,Z288,Z288⟩,⟨(R u75 Z1405 75),(R (R (R Z7272 u41 41) u74 74) u105 105),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2341,Z3207⟩,⟨⟨Z618,Z6742,Z618,Z618⟩,⟨(R u96 Z1645 96),(R (R Z7613 u41 41) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2555 113),Z3498⟩,⟨⟨(R Z984 u81 81),Z6961,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1874,Z7786,Z1874,Z1874⟩,Z2789,Z3801⟩,⟨⟨(R u85 Z1175 85),Z7148,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u48 Z2041 48),Z3018,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4742,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1235 96),(R (R (R Z7208 u41 41) u74 74) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2179,Z3075⟩,⟨⟨Z335,(R Z6197 u74 74),Z335,Z335⟩,⟨Z1463,(R Z7436 u89 89),Z1463,Z1463⟩,(R u112 Z2386 112),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z720 u74 74),Z6810,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1762,(R Z7704 u89 89),Z1762,Z1762⟩,(R (R Z2651 u50 50) u51 51),Z3633⟩,⟨⟨Z1024,(R (R Z7019 u41 41) u105 105),Z1024,Z1024⟩,⟨Z1955,(R (R Z7826 u41 41) u105 105),Z1955,Z1955⟩,(R Z2839 u117 117),Z3854⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4830,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1307,(R (R Z7243 u74 74) u89 89),Z1307,Z1307⟩,Z2242,Z3109⟩,⟨⟨Z403,(R (R (R Z6506 u41 41) u89 89) u105 105),Z403,Z403⟩,⟨(R u96 Z1548 96),Z7545,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2433 112),Z3359⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6849 u41 41) u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,(R Z7723 u89 89),Z1820,Z1820⟩,(R u49 Z2687 49),Z3671⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7076,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z1980,Z2892,Z3878⟩⟩,⟨⟨⟨Z191,Z4924,Z191,Z191⟩,⟨(R Z1359 u74 74),(R Z7259 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2285 112),(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z6661,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1605 96),(R Z7587 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u49 Z2499 49),Z3437⟩,⟨⟨(R Z931 u81 81),(R (R Z6906 u74 74) u89 89),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1859,(R (R Z7753 u41 41) u105 105),Z1859,Z1859⟩,Z2774,Z3764⟩,⟨⟨(R u85 Z1129 85),(R Z7124 u89 89),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2017,Z2991,Z4164⟩⟩,⟨⟨⟨Z293,Z5349,Z293,Z293⟩,⟨(R u32 Z1414 32),(R (R (R Z7276 u41 41) u74 74) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2346 u105 105),Z3222⟩,⟨⟨Z654,(R Z6751 u74 74),Z654,Z654⟩,⟨(R u96 Z1658 96),(R (R Z7617 u41 41) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2574,Z3506⟩,⟨⟨Z989,Z6966,Z989,Z989⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7799 u41 41) u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2808 u51 51),Z3816⟩,⟨⟨(R u85 Z1186 85),(R (R Z7153 u41 41) u105 105),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u112 Z2061 112),(R Z3025 u51 51),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4748,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1242 96),(R Z7218 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R Z2187 u74 74) u105 105),Z3082⟩,⟨⟨(R Z348 u69 69),(R (R (R Z6208 u41 41) u74 74) u105 105),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1500 85),(R Z7490 u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2390 112),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z747 u11 11),Z6817,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7708 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2667,Z3641⟩,⟨⟨Z1029,(R Z7040 u74 74),Z1029,Z1029⟩,⟨Z1959,(R (R Z7830 u41 41) u105 105),Z1959,Z1959⟩,Z2865,Z3861⟩⟩,⟨⟨⟨Z176,Z4908,Z176,Z176⟩,⟨Z1316,(R (R Z7247 u74 74) u89 89),Z1316,Z1316⟩,(R u48 Z2249 48),Z3117⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z6543 u41 41) u105 105),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1558 96),(R (R Z7549 u41 41) u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2437 112),Z3378⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6862,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,(R Z7727 u89 89),Z1834,Z1834⟩,(R Z2705 u21 21),Z3715⟩,⟨⟨Z1095,Z7097,Z1095,Z1095⟩,Z1990,(R u49 Z2904 49),Z3984⟩⟩,⟨⟨⟨Z263,Z4933,Z263,Z263⟩,⟨Z1375,(R Z7264 u74 74),Z1375,Z1375⟩,Z2295,Z3181⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z6705,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1630 32),Z7592,(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u113 Z2513 113),Z3458⟩,⟨⟨Z936,(R (R (R Z6910 u41 41) u74 74) u105 105),Z936,Z936⟩,⟨Z1865,Z7772,Z1865,Z1865⟩,Z2779,Z3771⟩,⟨⟨Z1140,Z7136,Z1140,Z1140⟩,Z2024,(R Z2996 u121 121),Z4228⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5813,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1426 32),(R Z7280 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2350 48),Z3251⟩,⟨⟨(R Z667 u73 73),(R (R (R Z6757 u41 41) u74 74) u105 105),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1712,(R Z7689 u89 89),Z1712,Z1712⟩,(R u113 Z2605 113),Z3530⟩,⟨⟨Z993,(R Z6984 u89 89),Z993,Z993⟩,⟨(R (R Z1923 u69 69) u117 117),Z7804,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2818,Z3824⟩,⟨⟨(R u85 Z1190 85),(R (R Z7157 u41 41) u105 105),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u112 Z2070 112),Z3033,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1203 32),Z7169,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2136,(R Z3047 u121 121)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z6113,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),(R Z7286 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2363 48),Z3259⟩,⟨⟨Z694,(R Z6762 u74 74),Z694,Z694⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7697 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u113 Z2616 113),Z3579⟩,⟨⟨Z1016,(R Z6990 u89 89),Z1016,Z1016⟩,⟨Z1937,(R (R Z7819 u41 41) u105 105),Z1937,Z1937⟩,Z2831,Z3831⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4777,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1258,(R Z7224 u74 74),Z1258,Z1258⟩,(R (R Z2212 u11 11) u41 41),Z3093⟩,⟨⟨Z377,Z6397,Z377,Z377⟩,⟨(R Z1515 u89 89),(R Z7518 u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2407 48),Z3333⟩,⟨⟨(R u75 Z767 75),(R Z6833 u89 89),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1812,(R (R (R Z7714 u41 41) u89 89) u105 105),Z1812,Z1812⟩,Z2676,Z3651⟩,⟨⟨Z1036,(R (R (R Z7046 u41 41) u74 74) u105 105),Z1036,Z1036⟩,Z1972,Z2873,Z3869⟩⟩,⟨⟨⟨Z183,Z4916,Z183,Z183⟩,⟨Z1348,(R Z7252 u74 74),Z1348,Z1348⟩,(R u112 Z2269 112),Z3134⟩,⟨⟨(R u9 Z469 9),Z6577,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1578 32),(R Z7578 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2472 112),Z3388⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6867 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1848,(R (R Z7741 u41 41) u105 105),Z1848,Z1848⟩,Z2748,Z3756⟩,⟨⟨(R Z1119 u21 21),Z7106,(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z1996,Z2958,Z4088⟩⟩,⟨⟨⟨Z284,Z5060,Z284,Z284⟩,⟨(R u75 Z1396 75),(R Z7269 u74 74),(R u75 Z1396 75),(R u75 Z1396 75)⟩,Z2335,Z3202⟩,⟨⟨(R u75 Z600 75),Z6730,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1642 32),Z7608,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2552 113),Z3493⟩,⟨⟨Z967,(R Z6915 u74 74),Z967,Z967⟩,⟨Z1870,(R (R Z7780 u41 41) u105 105),Z1870,Z1870⟩,(R Z2784 u117 117),Z3795⟩,⟨⟨Z1167,Z7144,Z1167,Z1167⟩,Z2029,Z3011,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4736,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),(R Z7197 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2156,Z3052⟩,⟨⟨Z332,Z6149,Z332,Z332⟩,⟨(R u96 Z1456 96),(R Z7292 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2377 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z706,(R (R Z6799 u41 41) u105 105),Z706,Z706⟩,⟨Z1759,(R Z7701 u89 89),Z1759,Z1759⟩,Z2646,Z3619⟩,⟨⟨Z1021,(R (R Z7016 u41 41) u105 105),Z1021,Z1021⟩,⟨Z1951,(R (R Z7823 u41 41) u105 105),Z1951,Z1951⟩,(R Z2835 u117 117),Z3848⟩⟩,⟨⟨⟨Z160,Z4795,Z160,Z160⟩,⟨(R u9 Z1270 9),(R (R Z7240 u74 74) u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u75 Z2234 75),Z3104⟩,⟨⟨Z391,(R Z6501 u89 89),Z391,Z391⟩,⟨(R u32 Z1535 32),(R (R Z7532 u41 41) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2430 112),Z3351⟩,⟨⟨Z777,(R Z6837 u89 89),Z777,Z777⟩,⟨Z1817,(R Z7719 u89 89),Z1817,Z1817⟩,Z2680,Z3665⟩,⟨⟨Z1040,(R Z7051 u74 74),Z1040,Z1040⟩,Z1976,Z2888,Z3875⟩⟩,⟨⟨⟨Z188,Z4920,Z188,Z188⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7256 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2279 112),(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R u75 Z545 75),Z6617,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1602 96),(R Z7582 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2478 112),Z3432⟩,⟨⟨Z925,Z6880,Z925,Z925⟩,⟨Z1854,(R (R Z7750 u41 41) u105 105),Z1854,Z1854⟩,(R Z2756 u50 50),Z3761⟩,⟨⟨(R u85 Z1126 85),(R (R (R Z7121 u41 41) u89 89) u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2014,(R Z2970 u50 50),Z4124⟩⟩,⟨⟨⟨Z289,Z5125,Z289,Z289⟩,⟨(R u75 Z1406 75),(R (R (R Z7273 u41 41) u74 74) u105 105),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R Z2342 u105 105),Z3208⟩,⟨⟨(R u9 Z619 9),Z6743,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1648 96),(R (R Z7614 u41 41) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2556 113),Z3500⟩,⟨⟨(R Z985 u81 81),Z6962,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7787,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2790,Z3810⟩,⟨⟨(R u85 Z1177 85),Z7149,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2047 48),(R Z3020 u51 51),Z4444⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4744,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1236 96),(R Z7209 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2184 u74 74) u105 105),Z3078⟩,⟨⟨Z336,(R (R (R Z6205 u41 41) u74 74) u105 105),Z336,Z336⟩,⟨Z1466,(R (R (R Z7437 u41 41) u89 89) u105 105),Z1466,Z1466⟩,(R u112 Z2387 112),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z721,(R (R Z6811 u41 41) u105 105),Z721,Z721⟩,⟨Z1763,(R (R (R Z7705 u41 41) u89 89) u105 105),Z1763,Z1763⟩,(R (R Z2652 u50 50) u51 51),Z3635⟩,⟨⟨Z1025,(R (R Z7020 u41 41) u105 105),Z1025,Z1025⟩,⟨Z1956,(R (R Z7827 u41 41) u105 105),Z1956,Z1956⟩,Z2840,Z3855⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4904,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1309,(R (R Z7244 u74 74) u89 89),Z1309,Z1309⟩,(R u48 Z2243 48),Z3112⟩,⟨⟨Z404,(R (R (R Z6507 u41 41) u89 89) u105 105),Z404,Z404⟩,⟨(R u96 Z1549 96),(R (R Z7546 u41 41) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2434 112),Z3372⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6856 u41 41) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,(R Z7724 u89 89),Z1821,Z1821⟩,(R u49 Z2692 49),Z3672⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7088 u41 41) u105 105),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z1983,(R u49 Z2895 49),Z3880⟩⟩,⟨⟨⟨Z192,Z4926,Z192,Z192⟩,⟨Z1360,(R Z7260 u74 74),Z1360,Z1360⟩,(R u112 Z2286 112),Z3158⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z6673,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1606 96),Z7589,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3439⟩,⟨⟨(R Z932 u81 81),(R Z6907 u74 74),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1860,(R (R Z7769 u41 41) u105 105),Z1860,Z1860⟩,Z2775,Z3765⟩,⟨⟨(R u85 Z1130 85),(R Z7125 u89 89),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2018,(R Z2993 u121 121),Z4168⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5350,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1419 32),(R (R (R Z7277 u41 41) u74 74) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2347 u105 105),Z3236⟩,⟨⟨Z660,(R (R Z6753 u74 74) u89 89),Z660,Z660⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2602 113),Z3510⟩,⟨⟨Z990,Z6970,Z990,Z990⟩,⟨Z1899,(R (R Z7800 u41 41) u105 105),Z1899,Z1899⟩,(R Z2809 u51 51),Z3820⟩,⟨⟨(R u85 Z1187 85),(R (R Z7154 u41 41) u105 105),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u112 Z2064 112),Z3030,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1245 96),(R Z7219 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2189,Z3086⟩,⟨⟨(R Z349 u69 69),Z6361,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1501 85),(R (R Z7494 u41 41) u105 105),(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z2401,Z3320⟩,⟨⟨(R u75 Z761 75),(R Z6829 u89 89),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7709 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2671,Z3642⟩,⟨⟨Z1030,(R (R Z7042 u74 74) u89 89),Z1030,Z1030⟩,⟨Z1960,(R (R Z7831 u41 41) u105 105),Z1960,Z1960⟩,Z2866,Z3862⟩⟩,⟨⟨⟨Z178,Z4911,Z178,Z178⟩,⟨Z1317,(R Z7248 u74 74),Z1317,Z1317⟩,(R u48 Z2254 48),Z3120⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6549,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1559 96),(R (R Z7550 u41 41) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2464 48),Z3380⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6863 u41 41) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1843,(R Z7729 u89 89),Z1843,Z1843⟩,Z2734,Z3716⟩,⟨⟨Z1107,Z7098,Z1107,Z1107⟩,Z1991,(R u49 Z2908 49),Z3988⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4934,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1378,(R (R (R Z7265 u41 41) u74 74) u105 105),Z1378,Z1378⟩,Z2315,Z3184⟩,⟨⟨Z565,(R Z6714 u74 74),Z565,Z565⟩,⟨(R u32 Z1634 32),(R (R Z7598 u41 41) u105 105),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z3464⟩,⟨⟨Z941,(R Z6911 u74 74),Z941,Z941⟩,⟨Z1866,(R (R Z7776 u41 41) u105 105),Z1866,Z1866⟩,Z2780,Z3773⟩,⟨⟨Z1141,Z7137,Z1141,Z1141⟩,Z2025,(R Z2997 u121 121),Z4236⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6065,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1432 32),(R Z7281 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2359 48),Z3252⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6758 u74 74),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1723,(R (R (R Z7690 u41 41) u89 89) u105 105),Z1723,Z1723⟩,(R u113 Z2612 113),Z3531⟩,⟨⟨Z999,(R (R (R Z6985 u41 41) u89 89) u105 105),Z999,Z999⟩,⟨Z1924,Z7808,Z1924,Z1924⟩,Z2819,Z3827⟩,⟨⟨Z1191,Z7159,Z1191,Z1191⟩,(R u112 Z2071 112),Z3034,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4733,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1209 32),Z7170,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2150,(R Z3048 u121 121)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z6129,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R Z7287 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2364 48),Z3260⟩,⟨⟨Z695,(R Z6763 u74 74),Z695,Z695⟩,⟨Z1749,(R (R (R Z7698 u41 41) u89 89) u105 105),Z1749,Z1749⟩,(R u113 Z2617 113),Z3589⟩,⟨⟨Z1017,(R Z6991 u89 89),Z1017,Z1017⟩,⟨Z1943,(R (R Z7820 u41 41) u105 105),Z1943,Z1943⟩,Z2832,Z3842⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4786,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u9 Z1260 9),(R Z7226 u74 74),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u75 Z2224 75),Z3094⟩,⟨⟨Z378,Z6409,Z378,Z378⟩,⟨Z1519,(R Z7521 u89 89),Z1519,Z1519⟩,(R u48 Z2408 48),Z3335⟩,⟨⟨(R u75 Z768 75),(R Z6834 u89 89),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1813,(R (R (R Z7715 u41 41) u89 89) u105 105),Z1813,Z1813⟩,Z2677,Z3658⟩,⟨⟨Z1037,(R Z7048 u74 74),Z1037,Z1037⟩,Z1973,Z2878,Z3871⟩⟩,⟨⟨⟨Z184,Z4917,Z184,Z184⟩,⟨Z1351,(R Z7253 u74 74),Z1351,Z1351⟩,(R u112 Z2273 112),Z3141⟩,⟨⟨Z472,Z6581,Z472,Z472⟩,⟨(R u96 Z1599 96),(R Z7579 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2473 112),Z3390⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6868 u41 41) u105 105),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1850,Z7742,Z1850,Z1850⟩,Z2750,Z3758⟩,⟨⟨(R u85 Z1122 85),(R Z7118 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2004,Z2959,Z4092⟩⟩,⟨⟨⟨Z285,Z5063,Z285,Z285⟩,⟨(R u75 Z1403 75),(R Z7270 u74 74),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2336,Z3205⟩,⟨⟨(R u75 Z601 75),Z6740,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1643 96),Z7611,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2553 113),Z3495⟩,⟨⟨Z981,(R (R Z6952 u41 41) u105 105),Z981,Z981⟩,⟨Z1871,(R (R Z7781 u41 41) u105 105),Z1871,Z1871⟩,(R Z2785 u117 117),Z3799⟩,⟨⟨Z1168,(R (R Z7145 u41 41) u105 105),Z1168,Z1168⟩,(R u48 Z2032 48),Z3012,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1229 96),(R Z7198 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2159 u41 41),Z3054⟩,⟨⟨Z333,Z6151,Z333,Z333⟩,⟨(R u96 Z1457 96),(R (R Z7416 u41 41) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2378 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z718 u74 74),Z6803,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1760,(R Z7702 u89 89),Z1760,Z1760⟩,Z2647,Z3620⟩,⟨⟨Z1022,(R (R Z7017 u41 41) u105 105),Z1022,Z1022⟩,⟨Z1953,(R (R Z7824 u41 41) u105 105),Z1953,Z1953⟩,(R Z2836 u117 117),Z3849⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4797,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u9 Z1273 9),(R (R (R (R Z7241 u41 41) u74 74) u89 89) u105 105),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u75 Z2235 75),Z3105⟩,⟨⟨Z392,(R Z6503 u89 89),Z392,Z392⟩,⟨(R u96 Z1546 96),(R (R Z7539 u41 41) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2431 112),Z3352⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6838 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,(R Z7720 u89 89),Z1818,Z1818⟩,(R u49 Z2682 49),Z3668⟩,⟨⟨Z1041,(R Z7052 u74 74),Z1041,Z1041⟩,Z1977,Z2890,Z3876⟩⟩,⟨⟨⟨Z189,Z4921,Z189,Z189⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z7257 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u112 Z2280 112),(R Z3154 u121 121)⟩,⟨⟨(R u75 Z548 75),(R (R Z6641 u41 41) u105 105),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1603 96),(R Z7583 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2481 112),Z3433⟩,⟨⟨Z928,(R (R Z6894 u41 41) u105 105),Z928,Z928⟩,⟨Z1856,(R (R Z7751 u41 41) u105 105),Z1856,Z1856⟩,(R Z2757 u50 50),Z3762⟩,⟨⟨(R u85 Z1127 85),(R Z7122 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2015,(R Z2971 u50 50),Z4152⟩⟩,⟨⟨⟨Z290,Z5175,Z290,Z290⟩,⟨(R Z1408 u89 89),(R (R (R Z7274 u41 41) u74 74) u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R Z2343 u105 105),Z3210⟩,⟨⟨Z647,Z6747,Z647,Z647⟩,⟨(R u96 Z1649 96),(R (R Z7615 u41 41) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2557 113),Z3501⟩,⟨⟨(R Z986 u81 81),Z6963,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7797 u41 41) u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2795,Z3811⟩,⟨⟨(R u85 Z1178 85),Z7151,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u48 Z2050 48),(R Z3021 u51 51),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1238 96),(R Z7214 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2185 u74 74) u105 105),Z3080⟩,⟨⟨Z346,(R (R (R Z6206 u41 41) u74 74) u105 105),Z346,Z346⟩,⟨Z1485,(R Z7443 u89 89),Z1485,Z1485⟩,(R u112 Z2388 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z723 u74 74),Z6813,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1765,(R Z7706 u89 89),Z1765,Z1765⟩,Z2659,Z3637⟩,⟨⟨Z1027,(R (R Z7021 u41 41) u105 105),Z1027,Z1027⟩,⟨Z1957,(R (R Z7828 u41 41) u105 105),Z1957,Z1957⟩,Z2841,Z3859⟩⟩,⟨⟨⟨Z172,Z4905,Z172,Z172⟩,⟨Z1312,(R (R Z7245 u74 74) u89 89),Z1312,Z1312⟩,(R u48 Z2247 48),Z3114⟩,⟨⟨Z405,(R (R (R Z6508 u41 41) u89 89) u105 105),Z405,Z405⟩,⟨(R u96 Z1556 96),(R (R Z7547 u41 41) u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2435 112),Z3373⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6858,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R Z7725 u89 89),Z1822,Z1822⟩,(R u49 Z2693 49),Z3708⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7092,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z1984,(R u49 Z2898 49),Z3881⟩⟩,⟨⟨⟨Z193,Z4927,Z193,Z193⟩,⟨Z1369,(R Z7261 u74 74),Z1369,Z1369⟩,(R u112 Z2287 112),Z3163⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z6677,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1607 96),(R (R Z7590 u41 41) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2506 113),Z3452⟩,⟨⟨(R Z933 u81 81),(R Z6908 u74 74),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1863,Z7770,Z1863,Z1863⟩,Z2776,Z3767⟩,⟨⟨(R u85 Z1131 85),(R Z7127 u89 89),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2019,(R Z2994 u121 121),Z4184⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5623,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1420 32),(R Z7278 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2348,Z3248⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6754 u74 74),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7629,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2603 113),Z3527⟩,⟨⟨Z991,(R Z6982 u89 89),Z991,Z991⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7801 u41 41) u105 105),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z2810 u51 51),Z3821⟩,⟨⟨(R u85 Z1188 85),(R (R Z7155 u41 41) u105 105),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2065 112),Z3031,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4751,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1247 96),(R (R (R Z7220 u41 41) u74 74) u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2197,Z3087⟩,⟨⟨(R Z352 u69 69),Z6365,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1506 85),(R Z7514 u89 89),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2402 48),Z3322⟩,⟨⟨(R u75 Z762 75),(R Z6830 u89 89),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7711 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2672,Z3644⟩,⟨⟨Z1031,(R Z7043 u74 74),Z1031,Z1031⟩,⟨Z1962,(R (R Z7832 u41 41) u105 105),Z1962,Z1962⟩,Z2867,Z3863⟩⟩,⟨⟨⟨Z179,Z4912,Z179,Z179⟩,⟨Z1325,(R Z7249 u74 74),Z1325,Z1325⟩,(R u48 Z2255 48),Z3127⟩,⟨⟨(R u9 Z460 9),Z6553,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1560 96),(R (R Z7551 u41 41) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2467 48),Z3382⟩,⟨⟨Z883,(R (R Z6864 u41 41) u105 105),Z883,Z883⟩,⟨Z1845,(R Z7731 u89 89),Z1845,Z1845⟩,Z2742,Z3719⟩,⟨⟨Z1112,Z7099,Z1112,Z1112⟩,Z1993,(R u49 Z2911 49),Z4032⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4935,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1383 u11 11),(R Z7266 u74 74),(R Z1383 u11 11),(R Z1383 u11 11)⟩,Z2329,Z3189⟩,⟨⟨(R Z588 u11 11),(R Z6720 u89 89),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1637 32),Z7604,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u113 Z2549 113),Z3488⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6912 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1867,(R (R Z7777 u41 41) u105 105),Z1867,Z1867⟩,(R Z2781 u117 117),Z3774⟩,⟨⟨Z1147,(R (R Z7138 u41 41) u105 105),Z1147,Z1147⟩,Z2026,Z2999,Z4288⟩⟩,⟨⟨⟨Z300,Z6081,Z300,Z300⟩,⟨(R u96 Z1440 96),(R Z7282 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2360 48),Z3254⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6759 u74 74),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7691 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2613 113),Z3536⟩,⟨⟨Z1005,(R Z6986 u89 89),Z1005,Z1005⟩,⟨Z1930,Z7811,Z1930,Z1930⟩,Z2821,Z3828⟩,⟨⟨Z1193,Z7160,Z1193,Z1193⟩,(R u112 Z2073 112),Z3035,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24517 ok24517)
