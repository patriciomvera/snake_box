import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s37086 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 9150566937645734903848) (lf 128104447402121) (lf 128104447402121)) (node (lf 128656686547147) (lf 738678859104550926) (lf 128656686547147) (lf 128656686547147)) (node (lf 9003074085041038983332) (lf 9002758783581515202574) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 9371846808334429126708) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 945847192018108454) (lf 7583965257) (lf 7583965257)) (node (lf 7583948847) (lf 7748515301152875118618) (lf 7583948847) (lf 7583948847))) (node (node (lf 10671562887) (lf 9372026932528314974224) (lf 10671562887) (lf 10671562887)) (node (lf 4094009373) (lf 7896161336625625464904) (lf 4094009373) (lf 4094009373)) (node (lf 16577650899) (lf 1157560360003092588) (lf 16577650899) (lf 16577650899)) (node (lf 1144050661371723958) (lf 882796790993535014) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10671579279) (lf 8855274911780210950174) (lf 10671579279) (lf 10671579279)) (node (lf 117111478853765) (lf 9372026973210245202010) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853205) (lf 9224470989938833129480) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 7748524331441874059332) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1171591) (lf 3227973) (lf 1171591) (lf 1171591)) (node (lf 12483674284) (lf 7896134299634698403884) (lf 12483674284) (lf 12483674284)) (node (lf 130306155323595) (lf 1107974028549603342) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915945) (lf 9076689875064563744782) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058213) (lf 9150485880549023481910) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 141302814277682) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 8707809043382299934746) (lf 1007733) (lf 1007733))) (node (node (lf 1261056277933719577) (lf 9298077831044803428376) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228309023) (lf 9150512914241415659596) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 7748272096877392019464) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 9002920926362240368678) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315079681447624741) (lf 8043744273325080887326) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 1157502079175065608) (lf 179226167328839) (lf 179226167328839)) (node (lf 6375989279) (lf 747674507313201164) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 9076707920249398837318) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 7600959373956556062766) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 1157540563290570778) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941739) (lf 9224470993237368012814) (lf 1941739) (lf 1941739))) (node (node (lf 26939175854089) (lf 7379409277394614468624) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 9372062982216054931510) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 1157536168196784198) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 7453232293481722200100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107160603) (lf 9371765730346996776988) (lf 6107160603) (lf 6107160603)) (node (lf 516145) (lf 8855392031758801862734) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961242) (lf 7748371176069194350600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578660539) (lf 1062957271447273522) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1026919682631049348) (lf 9150368779262130241576) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 1098966828892192776) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 7748524300655548481548) (lf 729169) (lf 729169)) (node (lf 3375385) (lf 9224416983027188301898) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7379454317793767399558) (lf 3490145) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 855780697969049742) (lf 9371873826633658515502) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 891802896977936420) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 7748380193164053757978) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 679987) (lf 8043618164838932889616) (lf 679987) (lf 679987)) (node (lf 16711622825) (lf 9298122885732774887482) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 1157562556744679498) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7748524313849688014884) (lf 2023543) (lf 2023543))) (node (node (lf 10478164982626875817996) (lf 9372062967922403770396) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105529) (lf 9371927890719907987540) (lf 2105529) (lf 2105529)) (node (lf 138003407790235) (lf 9076680864566774104072) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872510601273245884) (lf 1126010965704917042) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1035927981128999046) (lf 8855337967672552390696) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 882794047046451212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1712289) (lf 7231817309306648477710) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 9224435013918372233320) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 9372026945722454507560) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162635) (lf 141296774037518) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 891790796242960398) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857203) (lf 9371864822732938641460) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 1157559255793827878) (lf 14027448521) (lf 14027448521)) (node (lf 201218144714798) (lf 9224254827052323602458) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 14429659271) (lf 7526974227183351070744) (lf 14429659271) (lf 14429659271)) (node (lf 12685107373) (lf 9150548940839411433544) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 1126034058066739316) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 1044926379994791974) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 8043681222930297585694) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 9372063014101892137072) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 6051225687487578062860) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 8560235113882099269700) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 15704998062) (lf 8855419034664868462636) (lf 15704998062) (lf 15704998062)) (node (lf 112713566560397) (lf 1157515274522755098) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 9224281842053018107918) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 8855364996966898057270) (lf 1499191) (lf 1499191)) (node (lf 745555) (lf 141303753916466) (lf 745555) (lf 745555)) (node (lf 974931) (lf 8707908122574102265882) (lf 974931) (lf 974931))) (node (node (lf 1515673) (lf 9372026936926361485336) (lf 1515673) (lf 1515673)) (node (lf 12819325103) (lf 8855401037858544992332) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 6051225685288554807304) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 9002956955159259398182) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681447624741) (lf 9371927861033094037534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023060679) (lf 1157516372826439688) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 9002758782482003574796) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 9076743949046417866822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 9371846805035894243374) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534087) (lf 1098966830100152346) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941613) (lf 7231862351899992031258) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 8043492064049366286352) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 9150485882748046737466) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 1157552660871446598) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028021) (lf 891802890870865956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194837147) (lf 9371783744745506291740) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 9298122896727891165262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 9224119709167897591816) (lf 138003542139083) (lf 138003542139083)) (node (lf 1135045110511911098) (lf 909835981346619442) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 161631296618535) (lf 8855256902879259574312) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485877768) (lf 1125988426656464904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827033) (lf 8560235083095773691916) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 9224471026222716846154) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 9150548926545760272430) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 1157552658589745188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590605) (lf 9076545766473557393434) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147957893) (lf 8043681215233716191248) (lf 12147957893) (lf 12147957893)) (node (lf 11585104751533025091610) (lf 9298140900131284402234) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12617996333166656897094) (lf 1098993765584617505) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827109511223) (lf 8560199067492894195748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537361549) (lf 6862963501421172195358) (lf 10537361549) (lf 10537361549)) (node (lf 9445588753034933305504) (lf 9372062998708729348180) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029609626) (lf 9224263824355973709832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523833407) (lf 1108000964973576242) (lf 8523833407) (lf 8523833407))) (node (node (lf 31338833174565) (lf 9298077839840896450600) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1157536164304470028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925351) (lf 9224065669270903930894) (lf 1925351) (lf 1925351)) (lf 3309861)))) (node (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 9371765739143089799212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 1157536164438687758) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 1062927584633176078) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9371909858729212428340) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 141300398063666) (lf 16174948557) (lf 16174948557)) (node (lf 7584194641) (lf 8707755000186771390490) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429905055) (lf 9371702677753190219800) (lf 14429905055) (lf 14429905055)) (node (lf 16980091061) (lf 9298239987019668127816) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 630578717978099720) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 1125991174495420454) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270361) (lf 9371864810638310735902) (lf 270361) (lf 270361)) (node (lf 1026937276696404100) (lf 141296773898254) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14832738461) (lf 7305604284502109274124) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 9224317900536851087428) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 9372026947921477763116) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323589) (lf 141297579343898) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 9076743918260092289038) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927828394321764486) (lf 3539327) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639143) (lf 8855401025763917086774) (lf 12416639143) (lf 12416639143)) (node (lf 14631469267) (lf 1157536168062566468) (lf 14631469267) (lf 14631469267)) (node (lf 679987) (lf 9003074042152501477402) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 6862900449926877265948) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 9298140910026889052236) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 7305604282303086018568) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 9224434977634488516646) (lf 8523833435) (lf 8523833435))) (node (node (lf 99517145063557) (lf 9372080983420424912926) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575865450695) (lf 891801246032773128) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967038111) (lf 909804095509250060) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 9076897071433748742214) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261111941) (lf 3539287) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154436111) (lf 9150503890549486485550) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 1125988427864424474) (lf 5302214671) (lf 5302214671)) (node (lf 68726792233005) (lf 8560027925209495666714) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015053) (lf 7379481334988652527632) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 7896134307331279798330) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1157560357452955718) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 1062939679261081636) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119857371906203) (lf 9371864809538799108124) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564833) (lf 9371927887421373104206) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 945830694041829384) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 1098987168514752562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96218610196615) (lf 7600896320263237877800) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 725164211797442572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810649) (lf 9224317869750525509644) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 9076843034835289964626) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1207006483456327693) (lf 3178861) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879702701) (lf 9372026949020989390894) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 1125990077601628196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167116) (lf 909811792090644506) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295474309) (lf 9298077826646756917264) (lf 14295474309) (lf 14295474309)) (node (lf 16845889723) (lf 9372080998813587701818) (lf 16845889723) (lf 16845889723)) (node (lf 14564384979) (lf 1108000967859552338) (lf 14564384979) (lf 14564384979)) (node (lf 7986667575) (lf 8707809048879858073636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 8043564129339985739806) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 9371927891819419615318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369947) (lf 8560235080896750436360) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889919) (lf 1108013059601662002) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57727112224777) (lf 9150512894450206359592) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 1157552656979132428) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638241477) (lf 9224110705267177717774) (lf 15638241477) (lf 15638241477)) (lf 3227943)))) (node (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 7600977387255553949740) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344237589254090412032012) (lf 1044923633766301710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 7453367389375915655182) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 9372080995515052818484) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 141300800766002) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597390000) (lf 7748542322750639390746) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117659959279768) (lf 7527109335172172431384) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341807) (lf 9372081006510169096264) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 9076428662987640897544) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554777) (lf 9224254833649393369126) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 9150512888952648220702) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 141302814277665) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054863) (lf 9224065668171392303116) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9076897070334237114436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962057) (lf 3195211) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15906250925) (lf 7896026214343152943150) (lf 15906250925) (lf 15906250925)) (node (lf 8117504253868195217548) (lf 1157533966220705818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579047833768) (lf 9003074035555431710734) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9298140897932261146678) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200349672429731908) (lf 1157554859760517188) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8389566549) (lf 9224470999834437779482) (lf 8389566549) (lf 8389566549))) (node (node (lf 3959660571) (lf 9371657643955939688476) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 9002704737087451774984) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204713140459) (lf 891820483057057842) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 810742502202318980) (lf 7600842277067709333544) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575865442438) (lf 1157540562082611208) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 778333) (lf 1098955282677383180) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 8707809069770579001418) (lf 3408145) (lf 3408145)))) (node (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 8043708253324154880046) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300615) (lf 90170758414372) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441399271468) (lf 9224110711864247484442) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850312) (lf 9371729694952907980816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 1157554860163170378) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982617780) (lf 7453367401470543560740) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 9298276019115222040654) (lf 1548449) (lf 1548449)) (node (lf 138003676356763) (lf 1107960283043086344) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067245757) (lf 1044946171204288562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 127005875364007) (lf 7527172394363048755240) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 747686058225090572) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 9224434963340837355532) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 9224435001823744327762) (lf 3359007) (lf 3359007)))) (node (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686313) (lf 9371765743541136310324) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157532867514368038) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 1098962979258777626) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558702772356) (lf 8855364976076177129488) (lf 116558702772356) (lf 116558702772356)) (node (lf 8389107771) (lf 8855365006862502707272) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068499) (lf 1157559260223012968) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775308983) (lf 9224416962136467374116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960966121102983182) (lf 7379517371482252951582) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117111747322053) (lf 9372062999808240975958) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 9224317867551502254088) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 1126029657402867762) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402149) (lf 8855401018067335692328) (lf 128104447402149) (lf 128104447402149)) (node (lf 181425459019851) (lf 1157560353560641548) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906676901) (lf 7453232281387094294542) (lf 15906676901) (lf 15906676901)) (lf 3457321))))) (node (node (node (node (node (lf 1097860) (lf 3391797) (lf 1097860) (lf 1097860)) (node (lf 97318121808009) (lf 9371927866530652176424) (lf 97318121808009) (lf 97318121808009)) (node (lf 128657491853515) (lf 1157515273717448718) (lf 128657491853515) (lf 128657491853515)) (node (lf 16577798375) (lf 9076545759876487626766) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 7600977391653600460852) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1157540564095877158) (lf 5436416017) (lf 5436416017)) (node (lf 8523472943) (lf 8707745992987516633114) (lf 8523472943) (lf 8523472943))) (node (node (lf 12282224793) (lf 9298275985030361579536) (lf 12282224793) (lf 12282224793)) (node (lf 8389107757) (lf 8855392028460266979400) (lf 8389107757) (lf 8389107757)) (node (lf 14967038151) (lf 1157562559026380908) (lf 14967038151) (lf 14967038151)) (node (lf 1144050661371592886) (lf 891803990382493734) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12819095707) (lf 9297996769550045495326) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 9372063002007264231514) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853197) (lf 9224479997138087886856) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 9002902928456405270596) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 8043708252224643252268) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912724082829) (lf 1157560353694859278) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608430249) (lf 7748542316153569624078) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220149) (lf 9371846809433940754486) (lf 16443220149) (lf 16443220149)) (node (lf 696403) (lf 141303082745906) (lf 696403) (lf 696403)) (node (lf 958547) (lf 9002956948562189631514) (lf 958547) (lf 958547))) (node (node (lf 10330573028833030774792) (lf 9371864807339775852568) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9298086866831360507980) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 9002650693891923230728) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 9076707902657212792870) (lf 2056315) (lf 2056315))) (node (node (lf 160531650773029) (lf 8855419026968287068190) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 1157503178686709768) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 7231871351402665394188) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 8560235114981610897478) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906349229) (lf 8855337970971087274030) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 1044923634571608090) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 9224480000436622770190) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898505) (lf 7526983229984559317008) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655833) (lf 9372080996614564446262) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 945864784204152902) (lf 14564368595) (lf 14564368595)) (node (lf 66528305913909) (lf 7748380198661611896868) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 8043744299713359953998) (lf 499769) (lf 499769)) (node (lf 121510733439179) (lf 9224110701968642834440) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663447770) (lf 1098986069003108402) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1368103) (lf 9371729708147047514152) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1157559253780561928) (lf 57729259986953) (lf 57729259986953)) (node (lf 663585) (lf 9002902897670079692812) (lf 663585) (lf 663585)) (node (lf 3408153) (lf 9076861044835752968266) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288719377) (lf 8855392014166615818286) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 1157536165915082788) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 8560036932408750424090) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537345157) (lf 9297996761853464100880) (lf 10537345157) (lf 10537345157)) (node (lf 16711622809) (lf 9371909862027747311674) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254343) (lf 1044950573076250706) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523817079) (lf 9076689887159191650340) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020239958042) (lf 9372080982320913285148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1450145) (lf 9150666041026793046100) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 7453376393276635529224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 1044950569250865202) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981531652230) (lf 9150485872852442087464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 1157532865769537548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 7305604285601620901902) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 9224480049914646020200) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 9298275998224501112872) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 882794047180668942) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 909805195020877838) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453732493) (lf 3482023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 434227) (lf 9371873829932193398836) (lf 434227) (lf 434227)) (node (lf 16174948559) (lf 1157560355305472038) (lf 16174948559) (lf 16174948559)) (node (lf 201219084238894) (lf 7453376403172240179226) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 14429905049) (lf 8043483061248158040088) (lf 14429905049) (lf 14429905049)) (node (lf 16980091067) (lf 9371909869724328706120) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 1157562559563251828) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393833) (lf 1062940778772709414) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1318945) (lf 9371846796239801221150) (lf 1318945) (lf 1318945)) (node (lf 1026937276964864197) (lf 9372081028500401651824) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353237) (lf 6125012663782550487052) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 8707809066472044118084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9298140892434703007788) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 747686059164614682) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803241) (lf 8560235084195285319694) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198697607) (lf 3539325) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638307680295) (lf 9150512902146787754038) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410953392339) (lf 137449758998578) (lf 120410953392339) (lf 120410953392339)) (node (lf 974899) (lf 9003056027753991962650) (lf 974899) (lf 974899))) (node (node (lf 1777817) (lf 9372062965723380514840) (lf 1777817) (lf 1777817)) (node (lf 12819325087) (lf 9298122895628379537484) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 6125012661583527231496) (lf 16711885001) (lf 16711885001)) (node (lf 8389615707) (lf 9076743931454231822374) (lf 8389615707) (lf 8389615707))) (node (node (lf 99517413531813) (lf 9298239963929923944478) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 88519813251080) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070879) (lf 9224119711366920847372) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 9224317901636362715206) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488437388) (lf 7600977388355065577518) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 1157559254988521498) (lf 5302214727) (lf 5302214727)) (node (lf 68727060930637) (lf 7305649328194964455450) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 8855148803294062952464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 8043699252721969889338) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 1157554859894734918) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 909817289648783396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120409073885339) (lf 9371846795140289593372) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 9371909873022863589454) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 882780298319118344) (lf 121510733373595) (lf 121510733373595)) (node (lf 1144052309766652090) (lf 945864778902454322) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 161631833489447) (lf 9150404808059149271080) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485861384) (lf 1157562552315494408) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827025) (lf 8707809035685718540300) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 9224480033421971603530) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 9371909855430677545006) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 1157554857613033508) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590573) (lf 9224119719063502241818) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295441541) (lf 9371846788543219826704) (lf 14295441541) (lf 14295441541)) (node (lf 12685107355) (lf 9371927876426256826426) (lf 12685107355) (lf 12685107355)) (node (lf 12618104422856315822162) (lf 1098993768604794962) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440148023) (lf 9076707901557701165092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861595) (lf 8043555122140730982430) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 9224362949183415074970) (lf 7748542312855034740744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800671) (lf 1126015363751493682) (lf 8523800671) (lf 8523800671))) (node (node (lf 22542605918217) (lf 9371864816135868874792) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 945844441829752844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15705358564) (lf 738668407570071566) (lf 15705358564) (lf 15705358564)) (lf 3326245)))) (node (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 7527109346167288709164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 945844441963970574) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 1098956382189010958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 25840603766799) (lf 3424633) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 9298239976024551850036) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 108862456250418) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 9002902905366661087258) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429905031) (lf 7600842268271616311320) (lf 14429905031) (lf 14429905031)) (node (lf 12684992669) (lf 9372026963314640552008) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 7231754255613330292744) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 7748515307749944885286) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270353) (lf 7896134291938117009438) (lf 270353) (lf 270353)) (node (lf 1026937276964839556) (lf 88521021857818) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376087639) (lf 7453178237092054122508) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 9076843027138708570180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 9372062976718496792620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 882794047985975322) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 9224317870850037137422) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927837190414786694) (lf 7600743184681767469072) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802102669479) (lf 9371909859828724056118) (lf 135802102669479) (lf 135802102669479)) (node (lf 14631485651) (lf 945863684692525124) (lf 14631485651) (lf 14631485651)) (node (lf 2007157) (lf 9076861018447473901594) (lf 2007157) (lf 2007157))) (node (node (lf 2080612379) (lf 8043492070646436053020) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 9371927886321861476428) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978123) (lf 7453178234893030866952) (lf 67626206978123) (lf 67626206978123)) (node (lf 8523833403) (lf 9076897053841562697766) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229469349) (lf 7379472340983537303592) (lf 125906229469349) (lf 125906229469349)) (node (lf 963883583378350214) (lf 1157533965012746248) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 17114587343) (lf 945832893065084940) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 9224471024023693590598) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 9298077843139431333934) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1157562553523453978) (lf 6375989319) (lf 6375989319)) (node (lf 1639378441600868428) (lf 8707601877799440515098) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697059465) (lf 7527055287578597376016) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 8043708259921224646714) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 1157562556476244038) (lf 14564368581) (lf 14564368581)) (node (lf 134705544077493) (lf 1098968476816916516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983952629915) (lf 8043708243428550230044) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 9150666037728258162766) (lf 2105535) (lf 2105535)) (node (lf 122610245066907) (lf 1044909887320375304) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672121417788) (lf 1107994367903711282) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 127005338443943) (lf 8043618178033072422952) (lf 127005338443943) (lf 127005338443943)) (node (lf 110514274869385) (lf 1157509776025010188) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 9003056020057410568204) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 9224416987425234813010) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1207006484530069517) (lf 3195245) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702697) (lf 9298276001523035996206) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1157562554194542628) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 945840589646479386) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295670941) (lf 9371864802941729341456) (lf 14295670941) (lf 14295670941)) (node (lf 16845856923) (lf 8855355999663247949896) (lf 16845856923) (lf 16845856923)) (node (lf 135804250415303) (lf 1157560358258262098) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 9002956954059747770404) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 8855220868584682405918) (lf 34636696870927) (lf 34636696870927)) (node (lf 178125984563269) (lf 9150666042126304673878) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869853) (lf 8707809033486695284744) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099733975230) (lf 1126027458379579442) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 89464347826477860678565896) (lf 9298086847040151207976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486237360290627659) (lf 1157554856002420748) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638241445) (lf 747675606824828942) (lf 15638241445) (lf 15638241445)) (lf 3309863)))) (node (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 12550791341) (lf 8043699245025388494892) (lf 12550791341) (lf 12550791341)) (node (lf 100344827939109294114947084) (lf 1157552657113350158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551554600) (lf 7748515294555805351950) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1216014783430656015) (lf 3187075) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622757) (lf 8043618185729653817398) (lf 12416622757) (lf 12416622757)) (node (lf 8855378520966094717072) (lf 115459526115378) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011328954544) (lf 9002920919765170602010) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117659959230598) (lf 8043618169236979400728) (lf 117659959230598) (lf 117659959230598)) (node (lf 4228341791) (lf 7822347340931912024140) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 639585917232857096) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 7748524314949199642662) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319057) (lf 9371873817837565493278) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 141303082745889) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604055) (lf 738667308058443788) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 9224471022924181962820) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992677) (lf 9150404811357684154414) (lf 12684992677) (lf 12684992677)) (node (lf 8707800064226900869260) (lf 909815645750247450) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052578913616040) (lf 9076861011850404134926) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9346855575561) (lf 7526974222785304559632) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 9371927874227233570870) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230546) (lf 1157559257807093828) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8389566517) (lf 9224480007033692536858) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107144219) (lf 8043537106642709839900) (lf 6107144219) (lf 6107144219)) (node (lf 9371806279240076607646) (lf 9298276018015710412876) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694811) (lf 9224065665972369047560) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067163867) (lf 909834881834975282) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1026919682631073957) (lf 7822203205952626606120) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 1044923633363648520) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 1107962482066341900) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 9002956974950468698186) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 8855364992568851546158) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 141298250432548) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 747682203894595610) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638256168252833928) (lf 7379517363785671557136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 8043735281518988918842) (lf 12416622745) (lf 12416622745)) (node (lf 16443482325) (lf 1157559258209747018) (lf 16443482325) (lf 16443482325)) (node (lf 1117027413064843444) (lf 7748515306650433257508) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 9372062995410194464846) (lf 2105533) (lf 2105533)) (node (lf 138003407855819) (lf 1125974681821003784) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 1062960569982206002) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338427527) (lf 7600959370658021179432) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 1157516373094875148) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 9076897039547911536652) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 9076897078030818508882) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 7600896326860307644468) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 891803996489564198) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 1107970178647736346) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313417880) (lf 9150512881256066826256) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074925) (lf 9150512912042392404040) (lf 4094074925) (lf 4094074925)) (node (lf 14967038163) (lf 1157560359734657128) (lf 14967038163) (lf 14967038163)) (node (lf 140204310323383) (lf 9076897052742051069988) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613844549658) (lf 8043600158137004769310) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125907840344261) (lf 9372081014206750490710) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 9003056017858387312648) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 1108019656671526962) (lf 1056895) (lf 1056895))) (node (node (lf 97318121824393) (lf 9150548923247225389096) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416455883) (lf 1157562552583929868) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547845) (lf 7748380186566983991310) (lf 16443547845) (lf 16443547845)) (lf 3522857))))) (node (node (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 9150666016837537234984) (lf 128104984289445) (lf 128104984289445)) (node (lf 128657491869899) (lf 1157516373229092878) (lf 128657491869899) (lf 128657491869899)) (node (lf 15638257863) (lf 9224119712466432475150) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907479523460) (lf 3408241) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 7822338320538517733428) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 1157552658723962918) (lf 7583965201) (lf 7583965201)) (node (lf 201219084517454) (lf 9002893898167406329882) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 14429708441) (lf 9372062961325334003728) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 9371900862525073948744) (lf 8389107741) (lf 8389107741)) (node (lf 16577650887) (lf 1108019659557224564) (lf 16577650887) (lf 16577650887)) (node (lf 1117028512710705334) (lf 909818389160411174) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14966579355) (lf 9371783745845017919518) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 9372081016405773746266) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353243) (lf 639588116256112652) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 7748542345840383574084) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 15704899756) (lf 9371873825534146887724) (lf 15704899756) (lf 15704899756)) (node (lf 121509793849541) (lf 1157562552718147598) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899561) (lf 8560199055398266290190) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154597) (lf 9371864823832450269238) (lf 16443154597) (lf 16443154597)) (node (lf 6107619411) (lf 141303619682354) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 9076743924857162055706) (lf 958515) (lf 958515))) (node (node (lf 10330573028833030774792) (lf 9371873814539030609944) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 8855392030659290234956) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 9076437670186895654920) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 8560235097389424853030) (lf 8523849851) (lf 8523849851))) (node (node (lf 160532187643941) (lf 9150566932148176764958) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 725164211529007112) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070935) (lf 7748380185467472363532) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 8707809067571555745862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261111943) (lf 3391829) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218125) (lf 9150485876150976970798) (lf 15906218125) (lf 15906218125)) (node (lf 44535523139655) (lf 1157552657918656538) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056427) (lf 6125057707475405668378) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398537) (lf 7600770206279531741200) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639543) (lf 8043681238323460374586) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1157540566243360838) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 9224119724561060380708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107389979) (lf 8043618171436002656284) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 8855401038958056620110) (lf 499745) (lf 499745)) (node (lf 138003542139091) (lf 747672308289945608) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663447738) (lf 1107993268392067122) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 30239724216359) (lf 7379517376979811090472) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1107974028146950152) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194915959185433296928) (lf 7748542315054057996300) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 9224434997425697816650) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9371900848231422787630) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 945846092506480676) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091565) (lf 8707610884998695272474) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147990681) (lf 9371783738148436525072) (lf 12147990681) (lf 12147990681)) (node (lf 67624193450011) (lf 8855419042361449857082) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 1157552661676752978) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 9224263839749136498724) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 7379454321087469649950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 9298239993616737894484) (lf 2105521) (lf 2105521)) (node (lf 8191345281055680184474) (lf 7748524298456525225992) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8523833463) (lf 1062964968028782642) (lf 8523833463) (lf 8523833463))) (node (node (lf 1384489) (lf 9371846801737359360040) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 891801246301208588) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892581) (lf 7748326143371455447054) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 9224480052113669275756) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 128105521160329) (lf 9372062974519473537064) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 1157532865903755278) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 945833992576712718) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959873587) (lf 8855392017465150701620) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 1157562554328760358) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 7748524308352129875994) (lf 1974385) (lf 1974385))) (node (node (lf 12282224775) (lf 9371648634557661675544) (lf 12282224775) (lf 12282224775)) (node (lf 12685058221) (lf 8855419050058031251528) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 1126035157578367094) (lf 8120901719) (lf 8120901719)) (node (lf 66528305946681) (lf 1098969576328544294) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270367) (lf 8043699237328807100446) (lf 270367) (lf 270367)) (node (lf 954875284611965060) (lf 9372081032898448162936) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832803997) (lf 693631311784656908) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9002956971651933814852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 9150666019036560490540) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 1157516374034399258) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 8707809036785230168078) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258023) (lf 9371873831031705026614) (lf 65424633258023) (lf 65424633258023)) (node (lf 119861130461395) (lf 141304022384690) (lf 119861130461395) (lf 119861130461395)) (node (lf 1007699) (lf 9076843004048964386842) (lf 1007699) (lf 1007699))) (node (node (lf 12416393353) (lf 9372080980121890029592) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 9371909871923351961676) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 693629112761401352) (lf 14564270233) (lf 14564270233)) (node (lf 8389615675) (lf 9224317884044176670758) (lf 8389615675) (lf 8389615675))) (node (node (lf 95119098552453) (lf 9372026940224896368670) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 141296371384328) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967038159) (lf 882782497342373900) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 9003074066341757288518) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001325701) (lf 3359063) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 8043699246124900122670) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1107974029354909722) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 7453223280784909303834) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 7379454313390888255504) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 9298077849736501100602) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 1157559257941311558) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205941) (lf 945846087204618276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073901723) (lf 8043699236229295472668) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 8855419053356566134862) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 891787497708077064) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 1044943972181000242) (lf 2072701) (lf 2072701))) (node (node (lf 161631833538599) (lf 9371765736944066543656) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614661) (lf 725157614727577612) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 9002956940865608237068) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 8707908153360427843666) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 9150666020136072118318) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 1157559255659610148) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 130307497500845) (lf 882790193923768346) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295670937) (lf 7600977371862391160848) (lf 14295670937) (lf 14295670937)) (node (lf 16845873339) (lf 9150666026733141884986) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 1098993766457311314) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 9224281854147646013476) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684861581) (lf 7379481342685233922078) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 9150566962934502342742) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956382669815962) (lf 9002920909869565952008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186634616894) (lf 1062977062656868402) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241189) (lf 7896134297435675148328) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1157540562351046668) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 7305649321597894688782) (lf 15906709733) (lf 15906709733)) (lf 3162407)))) (node (node (node (node (lf 1613957) (lf 3473729) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 8043618180232095678508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59929625468997) (lf 945833995731091470) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642281) (lf 1107963581577969678) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 9372026952319524274228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 141300532297778) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597586640) (lf 9076689881661633511450) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 100066162573446) (lf 7379517368183718068248) (lf 100066162573446) (lf 100066162573446)) (node (lf 16980091053) (lf 9298276015816687157320) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 7748263089678137262088) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 9002893904764476096550) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319071) (lf 8043708244528061857822) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 141300800765985) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 7748326142271943819276) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 9076861041537218084932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 9372080991117006307372) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 1157532866709061658) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 9076842997451894620174) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927837191354318991) (lf 9371630615761105649680) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577405111) (lf 8855419040162426601526) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 1157540566109143108) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 9224434971037418749978) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 8855148809891132719132) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 9150666036628746534988) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195859) (lf 7748326140072920563720) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243499579) (lf 9224471006431507546150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125905424130181) (lf 6862972514117985091624) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177416278150) (lf 1157536164036034568) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 14966972575) (lf 1044912086343630860) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 9224480031222948347974) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261177481) (lf 3539291) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702671) (lf 7822347324439237607470) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 747687708901818404) (lf 5302181903) (lf 5302181903)) (node (lf 1639378441600868396) (lf 9002749782979330211866) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 6493974569610265067656) (lf 7600842263873569800208) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 9150512904345811009594) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 1157540566511796298) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982748884) (lf 1107975676205875236) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 119859250954395) (lf 9371900838335818137628) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 9298239990318203011150) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 1062924286098292744) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792886373586534460) (lf 1126008766681628722) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127005875314855) (lf 8855274917277769089064) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 738678858970333196) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 9224416948942327840780) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 9003074072938827055186) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006484530167821) (lf 3244397) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879702673) (lf 9372062977818008420398) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 91270270042150) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 1044919782925025306) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670917) (lf 7896134284241535614992) (lf 14295670917) (lf 14295670917)) (node (lf 1126004373065261210) (lf 9298077857433082495048) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384967) (lf 1157562557281550418) (lf 14564384967) (lf 14564384967)) (node (lf 140204444672215) (lf 9076743930354720194596) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882915343) (lf 9371729702649489375262) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521434181) (lf 9298239994716249522262) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241820749) (lf 9002956938666584981512) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118423230) (lf 1099008059235991602) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 101716168335525) (lf 9371873823335123632168) (lf 101716168335525) (lf 101716168335525)) (node (lf 181424653697099) (lf 1157559254048997388) (lf 181424653697099) (lf 181424653697099)) (node (lf 16443613413) (lf 7231871352502177021966) (lf 16443613413) (lf 16443613413)) (lf 3326247)))) (node (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 15772115117) (lf 9298077842039919706156) (lf 15772115117) (lf 15772115117)) (node (lf 100344827939109294114897932) (lf 1157554856136638478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621361843598065704) (lf 9224254820455253835790) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1216014783430770703) (lf 3219847) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 9297996782744185028662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 141301337702450) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 9076707896060143026202) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117659959279750) (lf 9371846792941266337816) (lf 117659959279750) (lf 117659959279750)) (node (lf 8523341883) (lf 8043708269816829296716) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 7305550239107557474312) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812229816) (lf 9224263840848648126502) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1351717) (lf 8043735266125826129950) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 141303619682337) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376054815) (lf 7748371178268217606156) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 9224480030123436720196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611185293) (lf 9371765740242601426990) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 1157536165243994138) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 9224434964440348983310) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 7600761199080276983824) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9150666024534118629430) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230532) (lf 1157560357318737988) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7852433461) (lf 747687701452734500) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 9371702679952213475356) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 9372062994310682837068) (lf 516157) (lf 516157)) (node (lf 67626072629275) (lf 738665109035188232) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067032763) (lf 945863679390810162) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1026915284316102788) (lf 7895990182247599030312) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120453701) (lf 1157552656710696968) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 1125976880844259340) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 9076743951245441122378) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454313395251101828) (lf 3440993) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 9150512897748741242926) (lf 12819226767) (lf 12819226767)) (node (lf 114912858267791) (lf 882795697723179044) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 7231871359099246788634) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 417819) (lf 9371765723749927010320) (lf 417819) (lf 417819)) (node (lf 16711622837) (lf 9371900854828492554298) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 1107996569813041226) (lf 16443416773) (lf 16443416773)) (node (lf 1135041811574325428) (lf 9224254832549881741348) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 51129237069837) (lf 9371927859933582409756) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 9372081009808703979598) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 7453367386077380771848) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 1098989367538040882) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 819750800968704134) (lf 7896107275837910876200) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 88520081686540) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777825) (lf 9224470992137856385036) (lf 1777825) (lf 1777825)) (node (lf 3473695) (lf 9224471030620763357266) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157533967026012198) (lf 7583965261) (lf 7583965261)) (node (lf 8523751503) (lf 1125984577425653786) (lf 8523751503) (lf 8523751503))) (node (node (lf 116560313385092) (lf 9371873810140984098832) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094074909) (lf 9298086864632337252424) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 1157562558757945448) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 9224471005331995918372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798350) (lf 9371765731446508404766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112713432342661) (lf 9150666044325327929434) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241755165) (lf 9224416946743304585224) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 1126034055449444402) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335497) (lf 9371909852132142661672) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173398221003) (lf 725164211931660302) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16443547813) (lf 8560036925811680657422) (lf 16443547813) (lf 16443547813)) (lf 3391789))))) (node (node (node (node (node (lf 1122437) (lf 3506485) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 9298239969427482083368) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 88520215904270) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 882783596854001678) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095555379332) (lf 3441009) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3691421747) (lf 8855355988668131672116) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 1157554857747251238) (lf 14027448525) (lf 14027448525)) (node (lf 201219084517422) (lf 9076680874462378754074) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 12282175623) (lf 9372080975723843518480) (lf 12282175623) (lf 12282175623)) (node (lf 12685107381) (lf 8855401035659521736776) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 1157560360539963508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050110474928310) (lf 945847186716246054) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14966579343) (lf 7600959365160463040542) (lf 14966579343) (lf 14966579343)) (node (lf 117111747289221) (lf 9298276037806919712880) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 7748272099076415275020) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 9224281871739832057924) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 15704998060) (lf 8855392013067104190508) (lf 15704998060) (lf 15704998060)) (node (lf 130305886871749) (lf 738678859909857306) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 9076707889463073259534) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675520925860) (lf 7896134305132256542774) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 712787) (lf 135250735710258) (lf 712787) (lf 712787)) (node (lf 1007735) (lf 9224317877447106904090) (lf 1007735) (lf 1007735))) (node (node (lf 1253513) (lf 9371900836136794882072) (lf 1253513) (lf 1253513)) (node (lf 12819325111) (lf 9371900864724097204300) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 9224011622776840503304) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 8707809049979369701414) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160532187676709) (lf 9298140884738121613342) (lf 160532187676709) (lf 160532187676709)) (node (lf 113812943986823) (lf 747686057956655112) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 8707610877302113878028) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 9002956972751445442630) (lf 3195149) (lf 3195149)))) (node (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460010125) (lf 9298059828740921819182) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1062938033081122842) (lf 5436465227) (lf 5436465227)) (node (lf 1925323) (lf 738675004639838234) (lf 1925323) (lf 1925323))) (node (node (lf 82208726765350394861289480) (lf 7895918111459421437968) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 8855337977568157040698) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 1044943976006484038) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 882795691481907236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 102815008792731) (lf 102815008792731)) (node (lf 466993) (lf 9150548944137946316878) (lf 466993) (lf 466993)) (node (lf 121510733439131) (lf 7748380183268449107976) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052860663316666) (lf 1126007667169984562) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1324087980348211239) (lf 8043600163634562908200) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877828) (lf 1157560353292206088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827037) (lf 9224281840953506480140) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 9076897073632771997770) (lf 3473689) (lf 3473689)))) (node (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 8855401021365870575662) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 1157540563961659428) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057627309) (lf 9002758790178584969242) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295474329) (lf 7600959357463881646096) (lf 14295474329) (lf 14295474329)) (node (lf 67623924949019) (lf 9150566947541339553850) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907527) (lf 1157554860700041298) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827109511255) (lf 7748542328248197529636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958028) (lf 8043537107742221467678) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 9372026969911710318676) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675162) (lf 9076689871766028861448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833439) (lf 1098993765584617522) (lf 8523833439) (lf 8523833439))) (node (node (lf 26940786663461) (lf 8855355982071061905448) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1157533965281181708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925349) (lf 9076491716680959082510) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 9224480056511715786868) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 9372080988917983051816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625469003) (lf 1157533965415399438) (lf 59929625469003) (lf 59929625469003)) (node (lf 1108013067185733798) (lf 1044913185855258638) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7527046286980976582788) (lf 3375481) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 450611) (lf 9371900851529957670964) (lf 450611) (lf 450611)) (node (lf 14027432137) (lf 107762944606258) (lf 14027432137) (lf 14027432137)) (node (lf 7584194665) (lf 8560181047596826542106) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429708423) (lf 8043492068447412797464) (lf 14429708423) (lf 14429708423)) (node (lf 12685058205) (lf 9150566955237920948296) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 1157562559697469558) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943288) (lf 1107976775717503014) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270365) (lf 9298077834343338311710) (lf 270365) (lf 270365)) (node (lf 1026932878649892996) (lf 88520082333708) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980353229) (lf 7231817308207136849932) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 9076743947946906239044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 9298239971626505338924) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871693) (lf 88521021210650) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835670185) (lf 9002956941965119864846) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 783713206245908614) (lf 3383707) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11437512784544570728498) (lf 9371900852629469298742) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14363033811) (lf 1157533969039278148) (lf 14363033811) (lf 14363033811)) (node (lf 1007667) (lf 9224416956638909235226) (lf 1007667) (lf 1007667))) (node (node (lf 14563877001) (lf 6346391615862070296604) (lf 14563877001) (lf 14563877001)) (node (lf 12819292335) (lf 8855419052257054507084) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 7231817306008113594376) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 9224416963235979001894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125905692598437) (lf 9372062969021915398174) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173319) (lf 1157532865501102088) (lf 127007486173319) (lf 127007486173319)) (node (lf 17114587351) (lf 891789696731332620) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 9224434995226674561094) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187370117) (lf 3490135) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719399) (lf 8855355985369596788782) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1157560354500165658) (lf 6375989323) (lf 6375989323)) (node (lf 62129722466349) (lf 7748371185964799000602) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 7379472327789397770256) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 9371864826031473524794) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 1107994370789785670) (lf 16443416787) (lf 16443416787)) (node (lf 136905641074869) (lf 1044925280483164196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102265185861787) (lf 9298077833243826683932) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564849) (lf 9298140911126400680014) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 909801896485994504) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084845) (lf 1062958370958917682) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059377319) (lf 7379535391378320605224) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 1157503178955145228) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 9076743917160580661260) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 9003056058540317540434) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1206988891270283277) (lf 3342697) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 7583703057) (lf 9298239972726016966702) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 1157560355171254308) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127393965) (lf 891797393312727066) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147990661) (lf 8043699229632225706000) (lf 12147990661) (lf 12147990661)) (node (lf 12819325083) (lf 9372062984415078187066) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415315) (lf 1157559258746617938) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800631) (lf 8560235096289913225252) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414157133615939724) (lf 7600842271570151194654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857270853) (lf 9298140915524447191126) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869909) (lf 9224281838754483224584) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889951) (lf 1099005860212703282) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 57727112241161) (lf 8855364989270316662824) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 1044923633632083980) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443580645) (lf 7748371179367729233934) (lf 16443580645) (lf 16443580645)) (lf 3211559)))) (node (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123400) (lf 9371846803936382615596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 1157540562485264398) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 1125977980355887118) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863553039) (lf 3473785) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136882) (lf 9372062981116543303732) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 111061479538738) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597586608) (lf 9224263834251578359834) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 117658348617862) (lf 9371765728147973521432) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228341815) (lf 9372062992111659581512) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 9002641686692668473352) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 9076680881059448520742) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319069) (lf 8855364983772758523934) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 141301337702433) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087583) (lf 9076491715581447454732) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 9224434994127162933316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728896521) (lf 3162443) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686285) (lf 7600878309163263246382) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132676) (lf 891801247240732698) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150634525732254580904) (lf 9224416950041839468558) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927837191354310790) (lf 6198808649475800924176) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819292327) (lf 9150566945342316298294) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 1157552660737228868) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131061) (lf 9076897047244492931098) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029859676187) (lf 9297870667660967264284) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 9298239989218691383372) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 8559982879317617229832) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 9224480013630762303526) (lf 8255135803) (lf 8255135803))) (node (node (lf 125906229502117) (lf 7379481348182792060968) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 945844441561317384) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114587295) (lf 1062926485121548300) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 8560235117180634153034) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 7896134300734210031662) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 1157516374705487908) (lf 6375989263) (lf 6375989263)) (node (lf 1639371844329504812) (lf 9076536759274302636058) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7674638256168252850316) (lf 8855220860888101011472) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9298086856935755857978) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 1157552661139882058) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748852) (lf 1125990074983792676) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 119859250970779) (lf 8855419025868775440412) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 9372026966613175435342) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 1098953083654127624) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067245805) (lf 945866977925742642) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127004935774343) (lf 9150422822457658785832) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 1157515273583230988) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810593) (lf 9003074034455920082956) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 9076861049233799479378) (lf 3522845) (lf 3522845)))) (node (node (node (lf 86321394720901) (lf 3309933) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 141298384650278) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1062934181702942746) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966516727940) (lf 8043708236831480463376) (lf 98966516727940) (lf 98966516727940)) (node (lf 4094124061) (lf 9371864833728054919240) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631495) (lf 1157554862176436328) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 9224317882944665042980) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52231030431771) (lf 8043591150937750011934) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521466949) (lf 9372026971011221946454) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369941) (lf 9076743914961557405704) (lf 8389369941) (lf 8389369941)) (node (lf 1153061708849987774) (lf 1108015258624950322) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 92919941079177) (lf 8855392010868080934952) (lf 92919941079177) (lf 92919941079177)) (node (lf 181425459003467) (lf 1107974028415385612) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906676933) (lf 7305658328797149446158) (lf 15906676933) (lf 15906676933)) (lf 3424553)))) (node (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 15772115119) (lf 9371864818334892130348) (lf 15772115119) (lf 15772115119)) (node (lf 114912724082885) (lf 1157559254183215118) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 7748524301755060109326) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187381) (lf 8855337975369133785142) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 127554154201138) (lf 50033618231379) (lf 50033618231379)) (node (lf 974965) (lf 8560235090792355086362) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 8043699234030272217112) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 8855365009061525962828) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 7453124191697502322696) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 7748542329347709157414) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078370853) (lf 9371900839435329765406) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167279687) (lf 725156514947497992) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604047) (lf 9224110704167666089996) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 7748542346939895201862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218149) (lf 8043618181331607306286) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 945844442769276954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 9076897040647423164430) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 9371648630159615164432) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974287311014) (lf 9372026953419035902006) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307530437) (lf 1157562556342026308) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 7305658340891777351716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676955) (lf 7379472334386467536924) (lf 3959676955) (lf 3959676955)) (node (lf 516153) (lf 9372081008709192351820) (lf 516153) (lf 516153)) (node (lf 104575551798932480008470554) (lf 7453223270889304653832) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204578791643) (lf 1044942872669356082) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1026919682362613892) (lf 8855220874082240544808) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259987013) (lf 1157554855733985288) (lf 57729259987013) (lf 57729259987013)) (node (lf 761945) (lf 7748515293456293724172) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 9224317903835385970762) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793297612932) (lf 3473761) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105872015) (lf 9298086850338686091310) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 1157532867380150308) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307900154029) (lf 7305658335394219212826) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 679963) (lf 7527109330774125920272) (lf 679963) (lf 679963)) (node (lf 12416524441) (lf 8043744288718243676218) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 1157560357721391178) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040562678857908) (lf 7453376408669798318116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478020867438799962124) (lf 9372026939125384740892) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1515681) (lf 9371909876321398472788) (lf 1515681) (lf 1515681)) (node (lf 138003407855771) (lf 7748515291257270468616) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513899808129212) (lf 1107996566926999602) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1035923583082487942) (lf 8043681228427855724584) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035209) (lf 141296639819788) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105553) (lf 693632411296284686) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 9224480037820018114642) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3244399) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 7527172400960118521908) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1157536166049300518) (lf 5436448785) (lf 5436448785)) (node (lf 8523751471) (lf 7305793443383040573466) (lf 8523751471) (lf 8523751471))) (node (node (lf 116560313417860) (lf 9371900831738748370960) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107765) (lf 9371873840927309676616) (lf 8389107765) (lf 8389107765)) (node (lf 14430134471) (lf 1157559260491448428) (lf 14430134471) (lf 14430134471)) (node (lf 1144050661371723990) (lf 9224480012531250675748) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10551960982613844549646) (lf 8043618172535514284062) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125908377215173) (lf 9298239996915272777818) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369885) (lf 9003074032256896827400) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 1126035154961088562) (lf 1056889) (lf 1056889))) (node (node (lf 128105521160359) (lf 8855419032465845207080) (lf 128105521160359) (lf 128105521160359)) (node (lf 119860593524939) (lf 1157509776159227918) (lf 119860593524939) (lf 119860593524939)) (node (lf 15369543845) (lf 8707610878401625505806) (lf 15369543845) (lf 15369543845)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p37086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11488bc051000544562f390f2a227137436a51118afe059a887cd070d4e342a886c6c1054e29e2883ca3d0d022ab2866d0cd199a1e0c2ef85db0006001c00a8bc319760f8c1e08aa2a19b000c8668bf50f0617541ad836702de25042ef8365000e005406d910b11ba01a4552843908c202cc12d9106a19b04c43c18789157e1e145618b9d0ef20d941ad90cd128215fc18281630faa1e5c45487550c9219345089061049543363c1816917ea443400180e3122e2fd43c185df06ce0d941b0800700262f0c06d910b11ba00bc4e6820f04b64332886c01f004a442e60f87830bbe0d9c1b28bc301b202ec46e510986b60d4c3f182f4a20f004c644878306ca0d8463680071786083c0f589cca20b112c669510383020542816c40d205944062ef85db002200141f550ff839243f601b87ed0f3b226c3ce50fb896203c40a850f98f0a1e0c3a1855f0fc541ae3fa906b073d43de27f83b8a1eb00a41dc50f38f0e1e14878c2a50dad43be3c487850c8219c2876c7830b66178a875c2790356083a874c77f0a1a164c2e250db891e436a2b7c56f02cd42f610b821504f242f2873c5cd08dd43961a985cd0311438e2f88392a1c317143b688ad10b1437e4018298a1bb17cc0df50db86f20f8a864c4890b4e435c86485e307f614941c950d997c22f8c1b4469d8f121a7286bc5810b060e4a86ac3fb08d1434e4088348a1a31a3c34450c9891243242f150cfa19e025c04a896ca19f261c0498a40a19b083c10c860703c5432e0d58218a1930f3c23450c7874e000a862c79910c9430e3c988928adf17143e788a310b5127e2b7849e8ffb228c3fe449f8b26127a860c1970b22020c0b7449f8a12127c2e284b910b642fe451884490c31e5c43085c4a17b17f40e048ad915e22b285dc21700560fa262ecc5f18ba0da285cc5f1072142de31e8678a12313741534bd78c5e1c823ffd0910ffd2f565eb8bd506d131c66388c7306d142d60b382990fa242ce44a8804a16319142f550af835642b618682a6a15717b42f550a9861a09e41b450a78bf217fc21b50a586f20faa851c58f0ec142860158002a13f11347c0509d813a426e3d9882aa1333fcc41c508f860a423a84bc09d212b1fc43d9c88d0f65424e3238404901722bc405509191161f4a847c77d0afe0d240b3881111461f3a846c3491112222c40a508b899a12c2844c8a31109214e2e28853115e2162843c23d010942162fe85ea90e3226c4385083854a0702840c7890f0a1e0c5ae867f16a941fe2ef85d50036000c00580050881275e1b2835b002e004412549d58bbe0d9c1b2807f01ad273e3c4878713ae273c30989d4a0fb41941ce482d90ae20b283dc1c9034a41e681e87eca0ef002c2669075824e03e282fc7890f0e417a3c7c78f104941ce1fc9071a03a0e72837c78f0fe941b63fa83a120d71e3c41747b1913a1ec2834cca901ba313a833c7890f0e18c431983bb03ca0e740e49065905a215c3f94c3981ba30e2831c00b000541860098002957b1e243c386170c322af282fc6170c322dca82ec00b200120ee446883a8fc71e143c186450fc61d0a82ad05520b7310406e8c9ca0ab038482a50598f1e1faa614c0df185140463c487852021415e00884290725414e30186051a0e139466647e3a0a61f8c64e905581be30c2825c7890f0a412a829c7e31fd5414607a800295531a0c33f8aa8a09f006c001504d80d62fca825c23f0ce541263c487870f062b0455e867d1555411e33e8aa6a023109c3384feb81c23faa7f7c1ed03493fb612881cc8fc714c432281c306c20d4c2ad87e30bd62f7c15f8fef202240fc82380dd1fda30e2823c8390f1a20a435286ab1a0e33442f785fb089633ec65e9041877e0e727f7c1c306a60d845ef82bf0a621e1c2ef85cd193232a480884671fde325441c844b0f1a20a41d086f10dca2aaa81dc01100052f7e3c3878320111f8e32287850ab614c43c485e5208232645ef8ca30ce219cc203822b047e0fdc62d9037106e32943c587e3034607b434f8ca10c0632a25efc5e5038619245ef903b206e3294823869f1951411e62d8c9903861e242ef85cd06ca0d84304860308ce3254650821108961a3c0f689ee97bf17945ef8ca90d3e40dc6524bdf99322f7c20886490baa177c21e87890b9a18243018467192a3284225868f163d411600980fea08717943c487870bbe176c30283e30c7540ee2f285df0baa0d941a9903b001e08f421b81bd044a09842f285df0bb613340018391008a009431183e8a083179481b86a501ba312a81fc0dd187940f644d87e2a0770d941a9800f047a022411282610142000a81cc89b0f4940de3c38785099e1b5281ac6f314e940ce37990318dd62d6a817c40b205b0fdc815d01706e520f642b883ca053102c1fb50278f121e1c3c18a0d140a19fc4e05025804a000a811c44b20430fe480fc3a1203b3ff441c501b881640661fb8377202f20dc80ac89b1039404e3c3878309fa1bfa808c02909fe403e257900d8236402e0758002a013140437f50078d563262802c0210005400e00290018032000a7ffc40b06ed3ff644e88289ff733342258cda9ff32d4433f8b4c9fef13fc2594ff58c9e19445bf4ff3913a1fba7f8cff10d621a8c6524ff199de1a9464e4fef993232547f6c44b07f13fae06e8c409fd3177c2ed83a307c1) (ReplayFast.packedGroup 6 0x1e2455f87851586177c2ed85d506c219348968a112236237489f844107d60f8c0328081010618444a08ab302ea1b0453c90a121d52ace3c187871582143455983ab000505d63c2878315860c142bf8789157e121413781930f0e2b043bc836702e925f63c2878315860c142bf8789157e121413781930f0e2b043bc83670d7e144c0bac7151122224c3c887930f9e1eec42e8165019217140988175012243944be513f8f061e14561912d0f0e2b043bc836b06f22abc35f85130aee44fc308871511221e4442284bca27f1e143c18ac306f22abc3c38ac10d7e0dec3c48abf07ba00b43268a1106ca0d8410c81ab0dbe1a3c67c43dd849e1e0c3c38ac10f122afc3c28ac30bbe176c1b2836107ba184430a89cd227e2efc1f582190c9a192c2ff8a11154a06ac1bc8a790dbe1b045e1513f8f061e2455f878715820f7430a9119139944f606691358f7644363c98b9b8f8a048a1eec24f0f061e2455f87851586177c2ea8b9b0c9a192c5088aa5225a0f74886844100ca01fc04188dd1282064c137857f060a0d1c3dc87910f9e059a896c7830f122afc3c28ac30c9a28443c38ac106c20b3416782c9226a273448b8a7921d603a4890c02700050f763c1878715822abc3c28ac30d7e0f745de8bc30ff317bc36a43dd8f061e1c5608aaf0a261e1456186bf0ef21c5444b87950ff2224c3c987bb0f122afc5cd864b154a1934508824f0bbe17541b2835b22420d1c220824b06f60f740ce8cf903e61b7c0d589cc868f019403f88dd03260d1a5cdc24f0f061e1c5608789157e1e145618779177e33dc1ec83dd224244b44438793112644d45cd8aaf0d7e144c38a4b9b8f061e1c560824f177e44d467b83d907ba32e466583bb096a2e6c286913b873e44e61ba9137a02a209a89ac2cd059e273402b89169737093c5df8cf707b20f743c18789157e448489688870f26224c3e28b9b0f0e2b043c28ac30ef21c543608a79024644aa896c24f0f061e2455f87790bbe17542e6869308fa11dc2428aa5155a237422080cf08dd4486136826f139a015446e510d849e1e0c3c48abf0f0a2b0c1bc8aa50c962efc1ee8cf6868f1214066424f8f061e1c560878515860d841ad9121049e17e42f685f5221a33e2127d1210c8219243c1878715821e2455f878515861de42ed85d50ce619c412783470b7e170428985170a362abc551891706f2137c35980e712820c143aa88a1024e1e4488d888511ba2aee1378692868f093c3c487850c8219c432487830f0e2b0456187790bb617542e683470d661afc3608aaf14f2137c07680f3084e245c4a081910afe0c1489687910f9e22840b187530262159455d91338a7644c629e8cd4a25b1e0c3c38ac1059e0644892c7c302410d1e89086490f061e1c5608789157e1e1456187790bbe0d9c1b291251282063c2bf830522461d541a382cd059e228445489cd122e1e443cb88850faa1a4c0b38481090a019455188dd00ae036a892c7890f0a19043388673224219243c1878715822afc3bc91250e2a224444988990f221e4c3cb88a1110e1f24896891703220494016911b11ba44be13784850d2544b63c2878315861de407380e5155e29e42bb912985fe1d52892c2cf0592245c0728a78a2470c142bf87150eaa442e44885c391462282127c7830f0e2b0412789cd059a12743c487850c8219c4339912115861de485f8aaf2216448c89287150d8229e42e1912922362374017912b81da245a88dc5df06ce0d9488d51298f121e1c5de84cd224f410c31945c38f061e2455f826d0f0e2b0416691210c921de401681f30fee1fe43c98795110e1f1c34985c3090212140928aa311ba014c48b51258ef21e143c18ac30f0e2b04890849d049e273416690bf22162abc3c48abf04da190433886490bbe176c2e0850d0a2e1a4c5598aa3110e0de43c985eb0fee0ea40f9802d07c5448e3c18789157e09b43c38ac1059a1e1432086710ce6448432487790bbe0d9c1b28893112e1e4c3ca88870ff21a4c0f98485005a237488dc07f01b542fe35f85130aee1c5425d90bf1121442e12787890f0a190433884070ce608ac89087830f0e2b045618aaf2216133c2668cf9196e1b04887d0cd06ed442e3c18aaf0f0e2b04203878515861e2431986070c0618ec1dd837922160a4436086d7191243e4887510b86de31e481b90f919761a8465f436f86de43364129059034d093e81b824ea15f41e40e548238fd21fae42b8822849f1e0c85787890f0a19043398361049e448a3c7cc69196e06843f5878f06ed093e3c1878715822a8c28b8789157e12043c286410ce219cc890864915861de41b283530d820bfc1648cf90e2a18c43038891112632243c887931142221c3aa86930afe093c1378941147a2374041826101424332857c7890f0a190433886730f061e1c5608ac306c2446c8578a790d8219043c487850ce60d941b0904b048a43345fa80452216008c1075123a15e29e288dc7870f0a177c2ed86d50bd60de4311911b07c144863c18789157e1e1c5608615139a1844320836506c24484891904b0431448e3c1878715821e2455f8615139a184c88c8aa2a2431e0c3c48abf0f0e2b043098aa30c2a273430885df0bb617dc88c83eaa23f225445247cb8f321f2a88ec05100ae03f288dc7870f0a0d941b085eb0dae18340d58210a233)) (q (ReplayFast.packedGroup 6 0xd4c30386031912341c552c2bf15470ab40ba4a1186de1e1c3c18b3d0f0a2cfc3c48b3919ee193450f8a110bfa06dc67c8a798d822a22508c36f0f061e1459f8cf721e633e43a78a1119f928f667280e11941284632287850f061d1417989cd994225f606e8c4486df0dbc48bc5f521dd0dbe4be82910f0a1e2433b822b0f061e1c59e8b3f1672177c2ed85d5122e1afc59389cd21de17942f685f709be2844385861315ee0f848098cbd06de31ba508cc69221e32da4e6c7850f1208fc33b491792fa1e143c486770f061e1c59e8b39122e06ac0db89eb0ce218542f4863319f125f63c287890cee1e0c3c38b3d167e2ce454487fb0d8208fc48b49418046000a48bc7850f1219dc1158c6d21de17b42fb8cf91976184c30a88dd86e620d641181a28ff71e1c3c285f50dad1fe63ca88888f1f008c06c467b959e1cbc59946778cf6179c33b463b8a36448a047c15904561934033808f17e5107631d85e50c710dc65d98baf077e2ef21a3c88b106109961b283610422085c127c009200105d63c18789157e0dc455184810f0e2b0430987851586093c508864d0ef209a434988870f261f140ba8917059e064428b8120849f1e0c0ba8917083a1e2455f878715820dc45518613049e1e1456185df06ce0d941b0835b0f1e1b0453c8347154a192c67b83cb049603d407982650006021c016803501b2273401190ea87971e243c381b7035618ea132c24f0f061e2455f87851586192c5df878715820dc4551861319ee05d448b82cf0a2e12043bc836506a60f2c349826504da09bc51e89cd11ba08040678260879706448868886868f1e0c3c38ac102ea245c167819106e22a8c28b8789157e25041e5807f11ba09bc89a8346879725043c1878715821e14561878f0d8229e40ba8917059e1e2455f83711546184c28b8481049e177c2ea836506b61104125836b033a06ac1e589cd106a09b40f987990ff51e3e3c18787158205d448b82cf0f1e1e2455f83711546184c28b8481049e1e1456187790bbe175467f87150c96225c5528795106225041e587f906d611024a0c78302ea245c1b88aa3005a00c488d88dc82eb10743c18789157e1e1c56083711546184c28b824f0f0a2b0c3bc836506b62abc4be80ed01ce29e44a082ff05921c540ba889104961e440ce90de92fb10743c1878715821e144be8ac2955f1e3c20e87830f122afc3c38ac1049e1e145618a110c9a33fc4bec6c101da29e23c7c41d0f061e2455f878715820dc4551861309021e1456187790d661e3c2f786d712fa2844134864d06061a4c442879111421d542bf80f3128125f63c785ef0f0e1e143c483710c621b5c303863b0d661074127878306ca0d841ad90eb035600b4125912b0ff301943c18789157e1e1c56083711546184c28b84810ef20b3c38a88930f2605d40c887bb128201ec46e826f019905d603287830f122afc3c38ac106e22a8c30985170f0a2b0c3bc912302ea192c46e807f15491e3e359841d096a1e0c3c48abf0f0e2b041b88aa30c26145c12787851586177c2ea8cf70c9a192c5088aa50ff21104032807f010623744a08175059a0b244e68a7903561e3a3fcc4dd083b1e0c3c48abf0f0e2b041b88aa30c261e145618aaf0d7e107400a8391217217ec67c441d8f0a1e0c561878715822abc35f8789157e0dc45518613049e177c2ea836107ba2a942208065083a1b7c67f864d142201fc040808311ba25044be82cd059e0b244e6891714f2000c020802721d510762ea85df049e1e0c3c28ac30f122afc1b88aa307ba2a9422080650f0e2b04309836506c233dc3268a1100fe020404188dd128225f416682cf0592273448b8a7903560864020800287bb192c1b68cb886e3093c3c1878715821e2455f87851586177c2ed83dd005a0dc4552864b083a2abc35f8cff15661fe41f54ab38bf611f600a8392883b1e0c3c48abf06e22a9423e87851586192c2bd83dd005a093c3c38ac10ef2177c2ed8ab306d642841f486112282441c46e826f0d2622143c88841083a01a44a080f309ba29e43608cfea20f1e0c3c48abf07ba00b42ef836706ca036405080a3220d4506559913f8702000a850cab307022ab2559c7830f122afc3c28ac306e22a9432583dd005a093c2ef85db06ce0d941f180291566036c5f988dd00d2000c0788940956700341ee802d0bb6177c55683e286e30f74016824f0bbe176c2ea837106f2436c220881d801a2ab21b8c7830f122afc3c38ac106e2273430a82cd07ba00b4127878515861de42ef85db0baa2abc35f85130aee1c544488791108a20743268a11097a0dac22083e301022ab60148002903b1e143c18ac30f0e2b0455786bf0f122afc1b889cd0c2a093c67b878d99fe1b7e2f7878c86e30f74016824f0f0e1e142ef85db06ca0d8455990a119fe0dc430883eb04320de41bd82a50dbd0dc6559824f214233fc2ef85d519ee189c3c6837906e211023c6c7870f0a1b521b8c24f1566079420383dd005a0eec2ed84b506f2436c65c8371103a207c3c5878d0fda1e7c556912d801a000a556c3dd0776093c3c1802500560e9c01b8c1d190e2ab404b81c6a1430f74016824f0f061e1c56087851586177c2ed85d506ce0d941b086bf0d822abc53c837921b603cc220800d0006009401580d921d60212559c3dd005a093c3c187871582) (q (ReplayFast.packedGroup 6 0x403d863b01ee006c58543ab8f121e0c1d54b0b804e00043c387850bbe0d9c1b280290042042408380d902ea2c2c2f786d69617176c2ef83e30d661e1c3c18361217a2acc58b8a0d120a00cc1b84ab38bb6177c1f187890f060b14559837112a22824019890095671e243c18779162627944a58b0b0c96185428691228c77200c359807b054a1b4c076801b004e18ea4a8c61306e232dc49ec3c1199124463c487870bb6177c1f1841d0f062c5c4958a0d006a0dc231dc7890f0e177c2ed836506c2083c31d912707d518ee1b08365041e1e243c38783083a2014325863b162e24ac50686170f1918ee1b08365041e20143c48787083a1e0c3bc891113ca252c48e82cd0c2a18ea488c36106ca083c3c187790a2e184c6348c85177a07ac49e8911059e448a402c7890f0e10743c18b891252282458986190f1b00d45de43ab8c961944518407b8f121e1c3c2807b100a254447983ab0bde200c001878d083a18cc82186d70daa00fc07980868f1b1e340438a898bde1e1c3c286df01e61b5a53cc7890f0e177c2ed836506c2083c1f186070c61200e26e8ab28f1f0bd4114478d8bbe0d9c1b28361007a1e3c10742ff8d820bfc14b87151006228c44843ab8f121e0c59c8785167e1e3432688050c2201ec3c38b3d0ef20d841ad82a715121b041648c6d0756079453c849d217e2c9c2668cbb106a0dda53cc7870f062cf43c28b3f00f60d841ad82a715121b04372ca7919490eae3c38783167a1e1459f807b06c20d6c1538a890d8232944028aaf0f12254420e86330be20eac3724a7981c233ba1d5c3ab00051b963c1807b06c20d6c1538a890f0e2cf43c28b3f0d8220146528aaf0dfe2cb43728d068757177c2ed83ab00360f8a3c6c07b06de1e1c3c18b3d0f0a2cfc1b0835b0f1a0a9c53c8cfe8f1b1e340f2880506de1e243c387830bb617342f786330c0a180c81b8ccb0a0e340467384e516591e361b788050f061e1c59e8785167e307459386bf0f1931ae50f8372983b0dbc651807b18d61e0c3c38b3d0f0a2cfc25a8c1d19722bdc3608cff099e03846734c1d86de01ec3c38783167a1e1459f8c1d15121b0426e8cfe983b0d841ad909095ef0ddc50fc823034927ae3c487870c0e080431948f392a2000c00d895100f60dbc3c4878316721e1459f835b06ca092c50f864d15ee23cc0018bf318d60d845df80bb183a008c1078c8703d627aa57bc36512a2177c1b38ac181b6400406b495180f60dbc3c18785167e1e2459c836506b62544006824b143e19340038bbe92a30034016836106ca01ec3c18ac113d6083c000836f0f0a2cfc3c48b390bbe17541b3835b0496036c50f88f30c9a2fcc03380bb12a230740b7825b0442051c0574ac1805a01ec1b787830f0a2cfc3c48b390bbe0d9c1b2835b001a092c06d8a1f11e619346358bf3033e019c54480ef12a1201603d836f0f0e1e0c59e878916720d941ad880504962b044f5861521424404002807915ee2ef401988f2a1431e1c3c18b3d0f122ce456089eb0c2a01ec6348003004e32140f5801b1779420e0178bbc958301ec1b7880514230d6c1b2824b06c208641088991803a248e0028002900b01ec1b787830f0e2cf43c28b3f0f122ce41b28361143e193467b86130c2a2bdc4f58295808a023e88b821880f70dbc3c18787167a1e1459f87891672023c007807b13d6185414a8a1f037a19342f98cf6852b08f4047407b811e003c3c18787167a1e1459f807b0d821afc5448b27035603cc046407b811e003c032819d0f0e1e0c59e8785167e0a54479807b12a202342bf830503562a2416487d1831e42d203dc08f001e0dbc3c18785167e1e2459c807b143e193467f82998bfa420a14ac36f0f061e1459f878916720a540d58a1f0c9a0a9467f42958f121e0c59c848504de064c0478065033a1e1c59e8785167e1de454482ff05920a544918299100620143c887930f7220443e880c9069226448888950932302443c387850f060d9c0b480e721ca1b644c8817318950a563c38783167a146c1648785167e0bfc0c9819d0532200c3c89124811f06743c38783167a1e2459c82950c26185457b89eb00aa23cc0478193142206b40d581af15121e1c3c18b3d05921e1459f82ff0f122ce430a89eb0c262bdc1b7829910061e443e18ac1005a015c491851b02492b0630885df0bb60fac1c984dd0d1e33fa022c5df0bb60d941b0804521752afe01582169423023c3c1878916720dbc3c28b3f143e193467f81b18bfa0a9400981c0811f1e0c3c38b3d0f122ce414a861315ee18544f5805511e60dbc3c28b3f0d821afc5448b27035606c450f808f01e6254202ac5df06ce0d9402a80da852b0dbc3c38783167a1e1459f878916720a545448ac1142206ac55f8a1f12a2193467f80f30d7e2c9a508c7830f0e2cf43c28b3f0d6a2842599c0e119052b3e17987e2942328443c485f30f0e18cc5608aaf19492b063c18295054a2a2255fc783052a2a24508836f0f0a2cfc3c48b390bbe0d9c1b281ab0362082c50f80db011e23ca552c5f30f121e1c30381f90c651c3e5528c86852b1e1c3c28291142217cc36b87830f0a2cfc3c38b3d05920bfc360819d0ef22afc14a8803100a1e443c98891114a1c5438785bf0d4e1d4255fca110f0e1e0c59e8785167e1b045578ff10d562f7c6834aaf86c2) (ReplayFast.packedGroup 6 0x51e3c6814688931f1444a885c828f1e0c3c3892b0f120db425a87850bbe176c2ea836706ca0f8c4888b17225a10e406d863f120a00c41b885ed0dbe19cc53c8bc30796051a1cbc4b501f101061a287870f06014c1b68577093e258418284490d8a2a5c07480410005010e3ca87bc80831e1c3c189610f122e243bc85df0bb604044d7804107c62c5c084851109022de42ce856f00ca010c1cb40418f061e1c08089af12c2177c2e6801900822d6c23483fb085e05441cb40438bbe175421c87870f0605c4021815107f62d6a1cbc5df0baa10e41f687870f0604044d7804316b60fec5c181370b2e30d40b184b70fae14fc3cc885480871e1c3c185df0bb60d9c1b2804107c6036c58b89050212008404a8b79072e303a020c7830f0e1e245c4803b0032010c0208905162e283420e80950c2e306a224c78700a6127c25a8785097203a400184490a6b17d436a44b98f0e1e143c185df0bb61b6465d8ccd01fe001c1f18bc307822c5a24fc7870f06038c85080e5152e1b140018449999a32ec2ef85db0892010c1f144498f121e1c3c18b1707820efc5e18cf9008210721a2c7870f06063c0c88961125642840728b9d028f1b1454b405386da12d43c387830bbe0d9c1b280150bee10d41c88345028e06440c9892b120a014c06d41478f0e1e0c1a28015096a17dc1c8836d086a051c2dd85c10a1214545bc892b093e04c43c187870f122e243bc85df0bb60d9c1b281270216041406d83e902ea26bc48286110642112224fc783068a1e1c0a3850916f2145449585c10b761e245c48015096a17dc1c8836d086a109c2bb87790bbe176c2ea85cd06ce0d941ad816f12c20c1424f85650ad21c8c3a988a10f22221483b80db07d224143088aba893f1e1c3c18b830f061e1c3c48b890ef2177c2ed836706ca049c085810501b60fa40ba89af120a18441908137089309bc349817b11060be645787d8828f0d141b68427002a0dac2bb877905f2051c24f84490b89127e1b6836b002a109c1a282f9096a10d42ea836706b616f425c816f093d12e63c387830bbe173425c8b830a6a26bc2d0846716b514d60a48003020203e225cc7870f06177c2e685950b2e2d6c4d784690152000a24fc5770f0e1e0c3bc85d50b9a127c5c185650ad2127439184b90ea6447c423449f896a1e1c3c18779093e165c5bc89af020a03e2224c4450005051e2bb87870f061de42ea85cd10b2216c42e879b0f221e4c3ec87cf108a22843e284bd09721d4c362849d0e462a5c2b18b830e5e14ec29b853515de058c61e8961028e03944d7892b02f60cfc09042f98f0e1e0c2bb877906b60cf418282f9060625845778a33218204c40a5814700062e0c4d78597088a171442c879b0fb205ea222c7830f0e1e245c485df0b9a11dc2428b5b120a028c2344345896a17dc1b68435084e0dac20385770f0e1e143bc86bf0a2612f442288470f221e4c42d88a50eaa0d1418283030daa1de46668cdb17ea11141fa88370f161e9403a4445888a11242e2436d896a441c88883dd00f61e0c2ef85db06ca0d8487785f90bda0f8487986bf197633e41b6861513ca08448928218a1e7177c2ed83e10f0e1e0c1b2836121e62c5c6578cb70c2e0f0c5068baf04224496003801d000544461ee807b096a1e243c387830bbe176c5c486bf220e32ec1b68b1307c217b487751078bee11f2871c01521c543ce3c387830bbe176c1b5836d07c22c5a878c7870f06141437f50df824e046a3c6c00700050f76401878d000e0f74001493d86e20f1449e50c39996339c2728d009567176c2ef83e30f121e1c3c285ef083a43c453c478da1861e321d5c7890f0a1e0c1d58ab31715430e2f783dd0f0e1e1485cc6d720a21b525dfc36506b6092c1d5863a964f038465a482390460dd2387cca31a020d841a9870e8f1b0f7403d89170f1a2c9c59cc0e900052c9e3c3878520161b62544c61914111fee2fe81be8f1b0d941b0878d20c208623c6c5df0bb60fac3c387850f0620143fd864b171a2c644968a0f0c261e323fdc5df0bb60fac3c3878319ee32e45df83c5216a2c5a1eec07b0f06177c2ed836506c2200c1ee801b16722a241f590a1164e1fec0158217100a192c67b8cb9177e321c0f783c513c91fee1ee8b2721422a24401801b167201ec1b283610ff642e41528218964f17d459347fb9006006c54483dd21422ce403d836506c21fec85c90bd804e085a85dccbd0816337a85cc5df0bb60fac3c188051222192c4a88cf7216b18544f250a18f0e1e1407380e50db142462ef85db07d61e243c38783125224ac4a8891c983b00cc5de4a8995120f7259cc02916712cf63c287830f0e2e343c48b8b0bbe176c1f58b190c2600c45de4b398f0a1e0c3c38b8d0f122e2c2ef85db07c62a244a88b18965b1e1c3c28783171a1bac5bd4b278f0e1e1436b80f30da90f7600d83dc9617171438a90c310b92ace3278a3487bb0f743c3878515660a942fe86d69567000403d8ab3010e245c31d4ab38f0a1e0c3c48b8b0bbe0d9c1b280d90142028c53b868116b918ee3c287830f122e2c2ef836706ca0d6c06d824b120e28d4035864f17e50f7640180010d6601ec3c487870f06177c2ed836706ca0d8431d80f901fe009c152801b041e00a40108109020e0f8c06c81750dbe2acc48b8b89162e0f745b4463b9006)))) (q (q (ReplayFast.packedGroup 6 0xf8c13490e7018e1e0c3c489010f0e2e2406289290a360644032878517161de45ab851114e2025c1318c0f0192114c22587bd18221e54214885f00f615ec2e2451186ca0d4c0e8c1d104c1031e3c1878912020004062892903220194504802f04d6006c40285110f261eec06680c708f202445ab90c704d1144601787830f0e1e245c482cf0a3606445cd449f832244f2241cb6701e62a521e5c5df0baa0f7481b85f50bf610da1a1c53d170109b63cb884884d31e0c3c485df06ca0d9c06c89010bb6173423c848308fe2d5c589807b08d210a41f140c580ca1e143c1878917161e1c5c487790bbe0d9c1b2912d0202006c0838109004203944d681750e062ddc06c895f031a0b14190850d0b3a1bac480857f060a423c2b780c5178d08ce3c287830f122e2c3c38b890d7e1b045b380ed1529051e3cc880881cb1e143c1878917161e1c5c480e721422d9c35f87830f0e1e245c48107021205d43818b770dd6341a04fc7790bbe17543e788a109721d540328649088101f644c805390c61f22020c7890f0e177c2ed80e507c601042f6841d00fa08fc53c40418bb6177c07283e300a601043c487870f060d9c1b282ff16262c5c5828269173233e43608a8101e603b407a894b21220b3c11989e504da051c47580db01b201948478003013e02844c58323149108ce07282ff0bb6177c1f187830f0e2c5c029826919f21b0454087890f0a0d941b08219068a17e4119867284d3039402985db0f06177c1f182ff0f0e2c5c3c4878506ca0d8423b8219042e004c2fc8343046619c4339911b068a09244758a810d822fd405d8941183d08ce3c180410bb6177c07283e3160a1e1c58b80530b9a18fc2338aff04662a043608ffa846706743c1878916261e142ef85d501e606ac4a58677142e063c2bf8305087209a403282330ffe12e21a1c5f90f0e1e0c58b84770f121e145e186c107962a02072c7890f0e1e0c2ef85db06ce0d941b080150bee03941f4838f086a036c1a18b89162e24141b78a0d2242085a1b7c61718390d0e2fb80150bbe176c07283e9071e109c2e6846700a603942ef85db07d217dc00a839106ca0d9c1c7843501b60dbc21387890f0e1e0c1b08343042e0dc424f8b130d0229240e981cf0a22112c666870b0e023342288c7870f06336c385870119bd127e3c487830c26240424f87890f0633345d986c100622a540768928893f0f0c2258bb486e333242258cd686df1e243c18aff16ae23f43098bbd19f200c4360892501da2a2a1a1c5df0bb60fa43c1847719922ef466b844b15fe27d401988fc81cb17dc3c4878706ca0d840728631083a17a4303904b041d03962fb80410f0e1e0c2ed80e5093e2da2072c61100821e243c187790bbe176c1b3836506e214441b7843521b6036c5b38b5f11fe064c242826f0d26221444388890f221e4c3ca88a10f8a224c40a8535151e0d0c29f80e5059e0b14493810b02e903963c187790242039229fc7830ef2146c38680e5924e0394082810b12aa267c0ba830506420d221a1c7830ef214d454785710eaa0d0c182871512aa146c29f45718f061de42df857f0e2a2554167853f81ca249a29ac6c1059211142df87148a2317dc20390ee89730c140b34371808218442fb85db06e2127e86d90ee86e313843c487850f061de42ef85d50b9a0d9c1b28b67220e109c21a80db11fe064c242826f0d26221444487910f2a1f3c42f837116c212bc2b185650c7a1d14098814b12aa15fc1828162888b1b0489443718ae243a2029c7870f0a17d488987870f06177c2ed83e315660bfc0298b1685ff24f41b88caf078632da029cab30bea01041b2836100a6086488a904a80a71e0c2ed85df07c62c142678ab308ee28f2020c7870f0a12d402980410d7e0bfc22285350bb6177c1f187890f060d941b08bc3197633341e08b1320c2127c4f282190bda29e224fc7890f0e079430a841d19f1111617f878c879706ac1b6c6410ce50bfe00d80410d7e014c25a85df0bb60d941b083e305fe01f41b68cf9217a11da1b6c7870f0a14d217fc5df06ca0d9c01080d900a6176c1f180410a261afc1b684b50f061de41b0866d0796009c084810702ea0b1417f8217088a039423b8cc9196e2ef489183c1129511de3c4878308ee184c54444778f121e0c85a8b12888b0d841b282170bb6177c1f180010f0e1e143c186d9037e2f0c67c8cbb199a322463681eb077e279217fc5130d7e12d43c487870f061de41b086110dbe18c420e90bf155e414c87582ff15210f2e2ed85df07c600043c4878701fa111420e83cb14f111162ed85df07c61e0c8488345100a2544475814713c90d161b283612195051e30a908280fb1e243c387850bda18c42f486728083014c1b68577096a1e243c387830bbe176c5c48345008224ac28a8147000203e407e8445093e0194217808300fa05a4519890504d212e400c802308ee0f8c48882650bce17a431844b98f0e1e0c3bc85df0b9a0d9c8728469135e2d6c2d080950b8a0324021885e893f11143c387830ef2177c2ea836706ca0d6c21c816f0c7e04c423b849f01ae10145ad89050292052c4d78aef0b42025418d85c502fa0be442c449f8bbe439a23bc7890f0a0d8400c80231222099487585ed0ce511163c187870f122e242ef836706ca11dc242844516b6241421780a301ad) (ReplayFast.packedGroup 6 0x2fd2020c0f5018a1e0c3c480a912be17543c28b8b0f0e177c07780f30db213742208aad008103ce3c187890152257c0778aad0f121e0c06285d50152257c0798b670ade03bc3c38b89214224a4167851b01ea0eac3c28b8b0ef2177c2ed804108820dac2fd84bd072221141f487910c22224438a40ef8f0e1e1407780f10db1039607a87830f12177c1b28367018a036c48083ab0baa0d6c054895f02de176c5e180bb183e03944948031162640140008015087211041f1863f08c210140a480b081cb1e0c3c480a901ca257a07ac7830f12177c1b28367018a036c48083ab0152257c1ee8bc301ea2824017892901cb038c072800281eb03141b387830f120f741d58bf50bbe0d9406d8901178602ec60f817f0f0a2e2c07a8b13068a01041a143ab8f061e24054895f0f0a2e2c3c38b890d7e1b0424143458f061e242ef836506ce031406d89010152257c5e18031017624a460f80e3204903d63c187890bbe0d941b380c501b624040bf83dd0f0a2e2c3c38b890bb603d454a86c117862fd405d8c1f068601040128003002a0fac31390ee868703141ad8365049608ce009900482ff01ec06287890f0a1e0c5188677075641320b2c67707562fca07ac36506b60d140d58627018343bc12540bf987a10445e940418c92010205ec5f5088102a63c287830f122e2c182857f031e1e1c5c487790bb6175405e87910f9e22840bf80bf0c9211143aa8753152a1acc35f8b67046603d40b189290a360b3c09087c10f8a1e6c3c9884d10ba0304518865f0cda000c0b2901109be127405483fb09562d5c5bb85990b8a13a423c8475072a2404589803f008102a60bf87850f061e245c58305017a1e44450857f0ef202fc32487530f0e2e242228a950eaa1afc5b3818f0f9e058c0b280f50262030451880030cbe0d9c5c08405026e26b405490e482cb04c439180c50f121e0c2ef85d50b9a10e42b484cd22662e02060c7850f061e245c5857f031e02f43c887cf0ef21e1c5c488a1017e19242228a95060a1d5425c86bf16ce03d406285df06ce0d940338164817f02f43c887cf017e1e0c3c480c506b60d94060824b1462177c0bf836700ce240483f80da82ff030406287890f060d941ad807b02fe092c51883ab00da2fca0bfc07b017a1e4445087cf0f0a1e0c3c48b8b060a15fc0c780c50f0e2e243bc85df06ce0d9432484450eaa2a5435f8b6701ea12e4034816595822402060c0c101db002482740c3875601ea060c0bd0f221f3c3c287830f122e2c2bf818f018a1e1c5c485df06ce0d9406d890101862d9c0b286c1152a12e40338a31035603040768804818303143c187890bbe0d941b380db12021e145c5857f031e02f43c887cf097201a447980c316ce176c06090a482cb1e243c180bd0f22030c5b388a10f9e1e145c583050afe1de43a887550c921c8c3c187890bbe0d941b380c501b624043c28b8b060a15fc0c785d50b9a12e40b18069026223cc22084dd099a159c677853b1701030e3c187890bbe0d941b380c501b6240445088450f9e1e145c583050afe063c3c38b890ef2175435f85130eaa192425c84bd00d20dac22088f2817f1e0c3c4878517160c142bf80be81832a943c187890bbe0d941b380c501b6240405e879110821f3c3c28b8b060a15fc0c785d50b9a03041b5837900f601a423f816517b6106409887e307da2fec2b48342818317cc3c187890bbe0d941b380c501b6240405e879111421f3c3c28b8b060a15fc3c38b890ef2176c2ea83e30c0a18cc05f806700d228c447981ab08822a543248444817f063c0b340bd8f061e240c7878717121f0c05e89290a360b3c09040bd818a1e0c3c485df06ce0d9405e8901024e036a05ec7830f0e1e245c480c116ee143442d87db0f0a2e2c2bf818f018a1de405e833f058a05d40818127135a16742e2817f018602fc5d040bd91221e0c3c480bd152a1e1c5c480c116ee14343bc823301d21c443758175020e000a060c7830f1202f454a889110221e145c58305031e03143c38b890ef2177c1b38365020a042c4d68175058a0c841a48233024e03b406d8b671202144c13582670e2a28245188611068902f640887db0f861e143c1878917160c140c780c50f0e2e243bc85df06ce0d941648571125215ec2dd850d16ee041408589ad02ea0c841a4817f0122035c48080bd01810d060848002817b1e243c18341017a05fc08289ac81831e0c3c48787171215ec28b8b130a1a2ddc2dd87c30ae224a416488110fb61e145c58305031e03143bc8105021626b40ba8321069205fc13580c11412015c5d0457b8f061e1c3c48b8905921e145c586c10ef2224438a87c30ae224a42bd86110f061e1c3c48b890522056406285df06ce0d941b0812701b6240403488f30b2a11dc10b82190b7b009c83045958bbe176c1f5801506f203fa2bdc6110f061e1c3c48b8905921e145c586c1060a15fc062836506c21f44093819d174208640f88a088ae30b240c7851b024115be3c287830f122e2c2bf857712be03cc5b3453f860a027a29ac7870f0a132c36a44538692048c4098269912a1f12131c81306910316062912c818f17c431840c5818a00842ef836706ca006c06c40c580361e0c3c48901018a24a401480c7162600c40108ba317661e243c185df0b9a11bc22a8b56818f008401485db0bbe)) (q (ReplayFast.packedGroup 6 0x24b428d82cf068a120404783d90bbe0d941b380d9120e064c302839502c217341a9849d09fe43dc0908b7b022e1f040c488af109a13a42c98b850aba11b22bdc7830f0a2a641a28481011e0f642ef836506ce0364483807d0f0e2e345b586c3178602ec5fa8483801a03f2047c4810f0a1e0c3c38b8d0082120c30a8a0f02c212e41b28361011d120e25c807d19f231a43c2878306c20d6c1538ca105262a62240c345072a1e143c18787171a010458c84810c26145c24183c91062222c3e38571173215ec49682cf024915ee3c1878500821e1c5c68b190c26120c2b88127177915c63c38789068a181431885f102c20edc27f878d0a7d120e3c28783163212e41a2816100fa1e1c3c483670bbe176c2ea836506c200b406c8907017600cc50782190c0a0edc31884ff0be2137c5b5848317c62fd425b8bec8adf307c60d870b184514fe5d7807d17861e143c185db0baa2ee429ac4df096e2daa25ec6410bf2412a25cc01303a10d160e884830f061e142ef836506ce0d1406c8907002a004c23ac5db0bbe0f8c3c487870f0a1e0c2ea8475083a29e42f684410c762cfa241c161225911e62148086868b05843c642ff8c9244ba0e8c00302c3006c01480410f0a1e0c3c38b8d02c22c6430985df0b9a074460d8cc905fe335c234844d16b907462ef836502c21e243c385cd06a6107423781d10f0a1e0c5ae80410d0229da17fc7830f0a177c1b2836701b2241c0208787171a058458c86130002306c5de847505fe02ec2ff838f08522fc20b0c16106890ffe5d980bb17cd0d163c18785068a2d721eec8630f7d0d163c2878300820d941a9868114ee009c13041618bbe17341d3846e807b1e243c383670bbe0d9406c803f007a1072091c191024503be3c387830c061bfa04fd101000501f61ee807d013e03bc2f285e7225a0d12077c0ef000e027c00140ef813e03bc3c287830bbe176c0b083e916320bfc14cc4dd002a0e420b0c09f01de1064559409f80fa1e143c1800105321e1c1b385df06ca008400d802901b2241c23a85ef22262aca03ec7870f0a01f41ff86d5013e00a426e809f0f0a1e0c2ef85db00362acc1f182ff1631027e00187850f0601f41ee8479013e03ac003892d22360584483447980fa027c3c387850db20f743c18b39125a0584483878d223505860018015000e2acc59e407d801a01f4001415f8bde01fe30185ea80fb0f7403e842900821e0c3c2807f120e1214137808312c600340328787171a11e4020848503261e143c18787171a04044d8815f16ba0fec5c28573026e05843eb881b10ca43a40848b7a82bf0104242826f0f0a1e0c0af813515e21a0410d8a7688f324b407b80f9059e146c369849f005a00bc0188647167a283c58c83cb8c4617aa03ec0410f061e141ee807f120e1214137808312c6003403286b30f0e2e343bc8483079604c489684790c22008425c8b5d02be26c4080807d125912e62ef85cd08d90cf626e80f882bf064c04a85a101921edc3de88af11161f643e9817d067a057a241c7870f0a177c2ea8249054a10dc26e86d887971e143c183cb170a0d9c2e683530006120c4d8802103110f2e2ea85cd07961592241c041090a09bc0c987850f06177c2e68573026e058461e87cf11461ee40648451012211b45ae44798052006c23ac0410f0a1e0c2ef85db06ca0d8410c83e9141e0dbc58c40efa25a027e04f83dd01de106600a800282ff13fc08b41658f121e140b2807a81df177c2ea8439088218fc0bf40e98bf614d205ec06900f5027e05e81310d661e1c3c287830ef2177c2ed836706ca0d6c1ee8003002603bc00380150496036c32480e908320fac308809f032201f45c6847512c101f60c882cf0a36048403e8714883301043c387830832027c4958613123903a63c3878501d603a436c441980821e1c3c287830ef2064423c8475171a241c20c8b1888f301043c387830ef225844a588bf08330b3c3098419225d11d62bf83050eaa058c454844590c61f5220cc1910f0e1e143c18885110e1e443c987c5024216fc28d8b8d0a7e258204fc0410f0a1e0c3bc88b5121a24b40c9848504de15fc18286932112027a1d5cca901c233ca0a4c5df0bb6050e1dc83b30c0a0faa07ac7890f0e181431940bd86b60d4c05e82f5017a01043f183dd0292050c07a43458bbe17540bf85eb0bf611020a1c7890f0a17942f4860d0c0a19cc0a141498f0e1e141ff90b8828732143478c8681eb177c2ea80c501ea10f4220864701cb17ec2f540c587fe08742f540bf817e25744a48143127102fe0728985026e2baa05ec5d50bbe02f43208647029102f61d580bd0baa0d6c1b3816f00821e1c3c287830bbe0d941a9822704520ffc36a85eb0c1218341308345018a08fc21e870f00f6192c05f8963170a04f457840c58baa177c06284dd08710ffe1b2835b0bfa17d412543ab8f0a1e0c3228744817b177c2ea85cd0ad2191c113822907560ffc2fd80bc87ff17542e690370acd0eae1b28353018a10042fe84610bd60db63068260868b1e1c3c285df0baa11841ff84050bce17a431f83b50daa0de422043438f321f820bfc7890f0a17d43394149887a0f7207ac7890f0a17d41b640f3a11a1a4a072c13d026a26a2062c36506b6245c12540a9990a33ec1568ca08083010400d878d00830eac062804101ca) (q (ReplayFast.packedGroup 6 0x5482140bd8fc20d4c1b082bf017a008480747e186a60d8415f8cd319a231f44518c94817b1734010800309c20d6c1a982f50fc20934307878306ce177c2ea88f320d224742218467015a0294006816f1256323463b8c2d17b61d9417380bf129223941fd80bc92570ab41d08cad10561d94494c88d10fe1a2a48ec35b06a60bd42f287870f0a1e0c48e8c8d18ee30b43b282e700fa2bbc56c844b18fe424c25586d515ba1afc557491d855a1efc65648f386a60d8415f817520d21d94423485981ba314a3f0c35306c20afc2f4835b04520bd41b385df06ca00840c081150006216405741798bd2177c2e6836506b60d4c6078c09115e0984237822905ea23cc09885e904521b845c887890f0e1e0c24e891d0dfa22d42598c11029a112c32f86eb0b3a05e43f0881b10a213ac286892796b62974492c67f16a51bae3c487830dd6295a48ec7870f06245e2808702915f22bc6124911981203745ff490d954e1ba45a349058f121e1c5b986e91561240623b88870cfe20463c4881091ff339406f8c4491e7038460b48ed88ee1f52475cc1701c2302246bc4770f121e1c3e18729139e2bb430c8ac68f871e243c387850f8507163c48785038a19fc503872713fd20464fc905f160d11de3c38783008211dc4088617162d221e3c48787110d234e30a86171489230e53689bf0c32290a45fc55d21f522d62ae84b2915f0d4c1b082bf180a308c60488a38eca2a8a450c1810239224e3c3878300822de430a89fc91231ab4679488794d226f430a8a669107181c4e6487d86ce177c1b28021022e000c0588859801a215602380da908b1e243c38845157a2a7c30a8aa0909b32b40708cf4909330b406e8c76908f314c06e8cac908b1e243c389c91396184c4e248418bbe176c41ac3e107d220c6005904e8fb71ffc3ed867f13de2d4c30c8af8902727bc4f8861313b520463c3878308ee2832404c371100b1d9434543e78f0e1e0c1f347ff8f121e1c52e8a5b0c2629023edc7870f0611dc5ad46eb969619fc5a243e787ce1bac37486e714711bae3c1878707ce05d43758a6a8fb300840c080b68faf227443e47d586c20d4c15f80a902e91f4e83681cc8fa3184c4fd47cf855a32723e4cd0719e603a465e47c796de1ca45b847c589c20e823e1cb87140e186458847c18bbe176c1f0905d07d11efe35386af19511ef63c2817515361c9c54e47b98e6a1cbc03e47338302055a396c7330e5a01f23dbc79716a21ca45a747a58896332a3cdc005209d1e662f28011071d1e5e3c2878315a62b643938ad68f2b1e1403d8acd0e4e2b2a3c9c67d11ae02544b947918bbe173430684668f170efc1b947558cfa2baa341c6830d020102386c8d311da026446146df86ca0d841ad835319a6340c638844d082208b450c46c58822188a32fc7890f06266c4cb867f12dd18ee5988b2f0c9a286a311c07b0f121e1458f867d1432193459145c194822bfc33f8af880c7433c473406180c600040304125831e0b2c09245a184f6035a2cac68907ea20f444045718b521dda1f3ca3b206a29a21f2c3e50bb20f9a2b7c48721a914fe24785830bc511d63c282dd0d921c72224c3050ea50db62fb838e868b17dc1c942ff8a3e16b424485e285930d741a6836c83a300840574167802643720b2c19300d215f40b34105899e12c2047c2cf0a361714224812080fb023c03e801980321e3203ec7850f061e1c5c683670bbe0d940e880db120e064c03e892d059e146c0b288950f8a048203ec5df0bb60d1408283eb0c22023c01087830f0a0d941b381d101b6241c03e8787171a01043bc85d516722a6400182c901c603ac4b18b6b0a261b0c5fa871500d2224c59f88950882221c17f4105811e00843c187850bbe0d941b381d101b6241c1a2807d0f0e2e34020878906c22c64309853f125a2ce454c8003002603ac23a8b6b0d8633e4010841d041e181412d83b7020a02ba29fc7850f061e1c5c685170bbe0d941b381d101b6241c0c982cf02ca00c488641658f061e142ef836506ce074406d8907068a2cf43088041090a09bc0c9808f01221de42ed85d50f76221c065912f006200bc3248b19141e11041f18b3f02ca00945df8535835a000a0e8c00d03a105963c18785167e28d40358164897341ac0e54345802a07460018021011d058612d8228811f1e143c18787171a01041b28361068a12e40478161018e306c30986151632283c1e98218818f1e243c3860507a2031a0b0c08f068a01f43c287830f0e2e341b385df06ca0584240856f03a2241c06c802d07b215c2240c6092025074624081d1096a12e40478c03181a1e143c18007001a03ac0788ba3179e24b44b18031005e019c274c83506e9120603e808f183e12e43c287830f0e2e341b0835b16d61b0c1538a9882c3023c606807d183e1e143c185db0baa14d460b408f868a05843c287830f0e0d9c2ef83650902023c1ec80d9120e13a429f810502062b0c3818b2d178e02ec2bdd12d17f114fe3c28783136212041a285df06ca0d9c04783d901b2241c04a8b5d074612e41b084e902c201f41ad82a71532402c1a28481011e0f641e883670f061e142ef836501b2241c0b0807d0f0e2e345b584af0d8614fc05d912d17e913a625c8361068a120404783d109d201f41ad85d50bb6137c153857a89d31e143c18787171a) (ReplayFast.packedGroup 6 0x43942ef846f08021e2411289d503aa1a0c3c988d9012a25d20eac5e90b9a02a404889b70f061e140ed874505e617543a185650c16176c283836721ca1f1c013860711da1f6c0ea811c8fb717342ef80a9012211bc30387890f0e21043ed4893902627043ff47c78bd217342ef80a9012211bc200860b0c0e17943c487850f8e07640e9821b0ce62404424889308aa19f44828cd08f8f02a404885e9044a22fc4ea88c71326024c47a41db8b9a177c0548091136e11bc30586070bd2076c11481d30f8e23b43e0884111ae11dc33e89108f8f26dc2f481db0452074c2ed85cd0c16141c2ef80a9012211bc30387c7108202f4424c45519911f1e3c487870f0a1e0c5688b4516962d1c5a489ed0c2a1ca467e46c5921a2d2a0edc5db0b9a26dc30585070bbe02a4048846f0c0e17a42f287890f0a17541ad835305ea076c47680271082000c3e381d903a6086c08e884508ee19cc0a6800d0de6430c849843d17f220443628cde8f8f009c00186070bd21e243c382251092075423b88550d0619fc2e087c710252126013884883b70d6c1a982f50bb617344db860b0a0e177c054809108de17a42f287890f0a273c0ec81db043619cc4808811080a053408e49db8bbe176c1be83e092031e1c3c18b4b168e2a9c48086e91a01273e1ad835305ea176c2e689b70c16141c2ef80a9012211bc2f482250dd62044200840513aa053445f88c7812e026446349b7936e02a4048835306ca0984301884101da272c4db860301da210405482511391272e51e88558f0e21524e4c09106a60d9413085cd0bbe11bc3c48787190a234c2e084771026270633f87c690271e243c38812936f02a4048835306ca09842e68361057e176c28389b7135e099412889bd87ce0eaa4dbc5e9015202441a9836504c2211c11449af81220d4c1b282610b9a177c23785db0a0e1f8422a86ea933f1ba468749618ac21d0a488c8d70f0e1e144cf872913a2185456a47c199a61f04687426584ca322a480c7890f0a2d145a4864d144123b66648cfb09ca3392423c2f32212211a469c45518f922fe3c4878314ae21f6533867d14d5215643e88d31382184c4db426598fa139464140ed86ca0d8410880ed042d02f63c3826501792046228845519811f463a78ccc8f83139467a479184a22572132c7871022417c3e840a98bd21e143c182650e8a0bcc48887830bd21e141328743015218341b385df06ca096c011822500061f042ad879112c202cc004823d01b51f06054860b075609943c185e90f0a1d1417980a90c0e183412d87c10c16176c2e6850710aa07547f58c9519423274272890090ab17342f480a90c1618342ed85070046000c12d82250c0e21261b2836103ba06b410c804d02350996054860d0bd2177c2e6835b06a6099412d80230452000c17a884903021f6445f846690930d6c1a985e90152099412d822905ea008c001860b0c1a176c2e6850703021ef608b8855015d0996054860b0f7e30920a4c079049502f64088b090c2a2772054c5e90f0a1e0c42480bd0c1217542e6836106a60afc4578025000602a427f84af096605241d98461125615a20a4c3a507020522054c60504ca18242f485d50b9a02a423084050ace1ef41d5860906a60d8415f86050f121d946468cfd195a0ab4422904907521b9c8238ab0815318141328609075602a43de876510991ef6012860906a60d8415f860511da0ea445040a98baa17342b186090c0a1e1c1ad835305ea02a46878cfb1952313c29d89ad05ce2b9c30a89d281530d6c1a982f50baa17342b1860906c20afc30280a9191a33f46298cf519c232b429c82ad137902a6304835306c20afc302853b0f7a02a44d789b08293001c0a449c781c6053a29dc53b2262310229dc53b0a6e30f24dec7890f0e2adc55a8615138d26c63c3878300822e0c30a8a02935f1e243c386f30dd22db45be8a010752185c58747bd8f0a05d43de8729157126b63c4878500822dfc3948ae4817b17a43c28783017a21263a282f30fc621224cfc9f30c2e2bf24c5c3a10d1225be43f882a92c71afc4fb41c588ee071442249618bd217943c4878506ce177c2ea85cd06ca0d6c23380b300f2036c125800b087219c22e0c7890f0617024afc7850f062d245a587271685257683e81cc82f31e143c181790f722b8c3938ae0925324a4415487f911a21fa4aac53916851cb63c4878319be33cc22585370e5925460f689de929733d406f8c5292933fcc40f493d8c9601ea061ccdf19b21d9406147c78c322d4a396cff914b105e63c287830f8e2b7a05ec1790e5a02f2479cc9501c23312396c72d122e23ca49ccb3318ed245e35786ad1939215600683670bbe0d9442a48f38e5a2132461c7890f0e2c345be861913fd211e7f58c768e5b1e1c3c1872d108e245a43ec7890f0e230a0d4c1ed0351211e2ef85cd0dfa22d40c0846710f91cb6301835b06a60bd442386af19421cb4479492d83da068a479c78704ca1f044e788d70c2e185456440bd82f2176c2e6836106a60afc05e850711e624ae01088a091e7176c2e685070fc21e0c2ea856711e6247449682ad191a320c4958c2c925b17342ea85670f0632b46188c9d12571d94272853b16e124767f58ca8817b183c1a98361057e02f41b28361004206040018115123a0134830820e923b1e243c3841d009e))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac13047cf8baa17342b181c306a60d8415f872d0eca0f9c0ba86830f9e1baa43ec0ab015a0472424c37d07c5211e01e8bde90130efc3fac4b706e9074e0b8809c81db17cc027c5ed01d9013601e90670be617b4026855d01da100a026c03d20ce17cc2f881d306a60d8415f87890f0e176c2e685070036000c08d804d009e18e23e7c4e50f9d1f6e0af8c89007a2f7c6418c770f0e1e0c2ed85d506c20d6c2f587010dfe17cc2f685f10226315c1538c8703a631e426f800301da0a4c25b8005150a105c5ed41a1852606823dacc2918cd1e4e01e87870f061c0437f82a909c21f4a0ebd0970399075642b87b483a700f43c487870bbe176c1b28361041e0f8c31c40ed86ca0d84054907f041d0306003904e817b177c2ed837f07c102a601e87890f0e177c2ed86390c6617b42f8907f07c500f61b2836103aa00f4302860d0fb500f62e685df0152024401e846f03aa074c0eb8607017a17a42f285d506ca0d841ad8225045203b44768003035a0864005800508720302076c5cd0bbe02a4048803d08de07540e981d70f121e1c1b3835b06a6439444182f5108e2044001887d03b21ffc4738808807b02f405480910bd2177c2e6836506a611bc1308229007a204446988ed221100f62f480a901220d4c1b28261045208942e685df08de075405e836101da22fc47682f30fea00f40a684b3021e1e4a3fac603015202441a9836504c207540f287850f06235c6458cdf1a1e298452f81c90e4e1ba63fa83f9101e20fa01ec0a906a60d8430182bf01220d9413081d50f121e1c3c183670bbe236401e820b01b21ba201ec35306c2180c15f80a901220d9413088d903aa1e243c38783041e00f4374c84910121ba4554403d83aa02a4048803d0092000a45fc35306c203b430182bf0bd202a4048836504c208a42e685df08de442463e8c8b117e0ea480f48f9800e0862076c0ed03a9239e47d809311ce184c47c48fb932e184c4c348d784a2322a424c99b012623f2404c999012623ea3c9c003035a1706003820e87531e1c3c183a9206205d21d4c6e70de62aaa0ecc3670bbe0d9406c800501ad075605e80a9012217a43c287830bbe17340ea86070c1a182c23788d719f6212465083a9049a07644be88ed0b8233f432fc2f30e89170666487650f2620221d4c1d50c0e18342e685df0152024423788d70c1633ec424887d0bd21e0c11282290b82220c1798cfd0eca01044fa8a61004e000c0ee83a911fa024c1b7865f0206018246bc1d50c1a17342ef80a9012211bc30588d719a2115443e861691af075430685cd0bbe02a4048846f11ae11dc30b8811108e11543b28cd291af21f40ea48938d1e332a3c9c175110220b43c9487d8c1a181c2ef85db07c20fa4409c01d20c50756054809106ca0d4c13081d48fdf224c3e947938f0e1e0c81983a08c2f1e2440986170c32185457c46178f121e1c5a9861715f5075605e80a9012217a43c487870f060d9c11288d70fde18143048c8b19f6094442a83a503b6114466f840111da2754872879303a91fbe46b80a90122177c2e6887d0fde322c301846f11a6076c64247ef90fa235c2f48229017a02a404887890f0e1e143c185df0b9a43e4884846f11da204453081db14be1fbc301841d19a2343c66f83bb0e4e41ca3f7c0a9102202f42f490f90f0e1e0c3078cc919fa335c39383f91072227441487ef07423fb427082a90e0521f646b80a90bbe176c43e8c8b0c0620d44e448f583de072a46bc8d711ea2404370836106a60afa480c0bd09fe0f9a47ac8d70dc202a404885df0b9a0d841a988f508de234c15f88d891eb235c37085e9045202f405480910bbe17341b08353057e442423788d9102223b62ae840491b328dc3c3878314c21ba452e48d790fa231e3558c76917f17a43c2878306b60d4c17a8743108e14c41fc8c7e91271b9c555487d84a202a2423c0bd0bd21e143c188418ab61d0a29ac00301d6045a1d4c3670bbe0d9403c80d683b71e243c389b914ba185452d41d5808229d430a89c2817b02a404881d50c1a0d4c1b282610c0a17a41b08225075217a4054809103aa18341a9836504c208a442381d50c120d4c3068361057e076c054809106ca098405e84e10c0a26f41d7c7870f061a0c1288c85191632343b2804116b618544fa43ad990a322c6418c7f191a14dc3b289b083b717a4054809103aa18341a9836504c208943028361074a0ebc0ed85350421076e054809103aa18341a9836504c202f427086090c0a0d841d6825110aa076a1d6c36106a6321464584770de60afc42241db83b633ea05ec0a901220754306835306ca098430285e906c2089405e83a98422085c0d683ac817b02f4054809103aa18341a9836504c2181442083a90d06272a420c0bd015202440ea860d06a60d9413087890f061a0c43e40bd83aa18341b2860506c202f43edc211042e1f1e00483ad803e000a05ec5e9015202440ea860d06a60d9413082290c1218143c180bd0dd60ea41d68c8519f609445308765159e33f21d6c5c10f121e1c4498476817b02a4048860d06a60d9413086090c0a0d841d283ad017a321467d825103b70afc1f341d58bb617344db860b0a0e02a404885e90f0a1e0c1b381db0e8a0bcc872802703aa076408e41d58b9a1e0c2f4878503b61d1417985d50e8615941b380a90122) (ReplayFast.packedGroup 6 0x96c011816103be0bcc10085eb0be217bc313891d09be416c27280e1175a329464884b707822c02271c429049507662e6804d0c8a1e143c185d503b2197c2b243ab873a09967fe87e483b3013432281798f0a1e0c3a14055809a19141a98361057e176c2e685070e460d9436288e705e622fa026c8f3007a1e1c3c1804d00aa1bfc3808113007a1e1c05e87890bce18cc31885df0bb64464001801507c5015602a804d0c8e05e402a804d0c8e261c2ed85cd0a0e17542b185df08ce179c05e803d06ca0d4c13086eb04ca1f04833872d04a2139460b40558bbe1734026864708ce00f43c380bd0f12179c31986310f06176c0ec86ff0e02044408991190162000c1f1801100a907662ef85cd009a191c233803d0f0e02f43c485e70c6618c41d58aa513d6096c01181d914f10eae2e685d5009a191c3cb421f849608920ecc0b320760152026c04d017a057c7f84079807a1e243c383670bbe0d9411281d100f2036c024804b0c71013605e85df0b9a1ffc237804d02f210043e780bd007a1e243c385df0baa009c00180a9109218c42f8800d088105e642689870baa17342b180bd0bbe11bc2ed85070c2205e410f8027000607641d587830ef2177c2ea876509ca139c271807d00822d4447e8b970a6612142e2885f1116222489786490c9a192c512807b13ae10da3e7c03d0f121e1c2ef85db0bda109c31889eb07c501362e685df0ffe11bc2ed8507017a0d941ad835304c223ac45789af08aa08a413282f504a201343e747ff8bb6173428387bd06a60d8415f85db0b9a141c3ff85d506b60084450856705ea08a443e909281db100c01080a90006212407686309093177c2ed91191091210635388908fff177c2e6835b06a6119c3ff8161120a0bd23ffc5d50b9a1e5e2b185df08ce0d841a982bf0f2e05d66468cad1a1e0ab40ba479786a60d8415f88d90f2e112c66f88a319311e5e2ed85cd0a0e1e5c4959108843f337c2728cd4817b1e143c180bd043e1ffc3228c950e86157c61c47ff843e00f43c38783201202f466986a719a1087e47980bd807a1e1c3c180bd2012087a309c3f919310ea612d8023016d087e05e803d0f0e1e0c3ff82bd0e0102f63c28783017a191c1d48841075202f43df821f191a32b44be8858875302f432387bf11f2101446387ff0c26158447f80bd0c8e23e420288c70f7e1ffc3098561075211547f58c08875302f432388f9080a231c3df87ff0c2615842e685db0a0e247432384010752276c89048c7817a191c47c803d118e1ffa47cc0bd0c8e17342ef846f0ffe096c01e82250046077c1b28361000606b447c47bd84b608a41ad83530f7a0bd23ffc21f1271184e612845512a902f63df821f007a1e143c185df0b9a119c3628911093a252c4c389010c8a17ac3a185310abe184c05e84e10a62408481f8c988c2733ec6548cdf07f220e444e86a5105241043e440bd895e02f44e683a987521e243c386170c26073c37587ff0dce24924a5c03d06b60d4c482894b05ea1914463c8c70bd5244610f87bf0d8a177c2e684670f0a1e0c488898712aa191432f87bf0bbe1734233821f0d8a24444c389550c8a1e143c185d50aca1d0a4aac5db0b9a141c3c487871a1e33f43e083a9168e1bac5a28615039e27b2488c5df0b9a119c01e836706ca096c01180b3120a077c4aa8645122208924aac5df0b9a119c67091050b9a17542b285db0a0e338467a87c112aa314a463c03d06ca0d8412d8023016608940ef81af0006012410c46c5918e322a1d4c3a90f0e1e0c36249978cda17aa309c7870f0601045ad861315fd264e3208245044d261e408844b182125f6323803d0bbe17341b2836111da11bc12d80230e1e1ef411281df000604440d6895e92eb44dc1cf495f84320124057494b807a0d9c2ef836504b6008c059822103be244600180790092036a3dec25b004606043de8002921b40741fc41798bbe1734233872306b60d4c4af81791022112c17a8c11120b096c3ec48d98baa173439185630bb6141c1328c7f0896257a441c02702391c3e12d802303c5087e441803d043e23642f387550e1d220e46c821f0bce220c87c89019a1e1fbe3558cac82eb05d43c487870bbe17342338ce1155244143f748838bb6173428381c306a60d8415f88d9043e179c4738883125623ac47dc2f3045123ae3e089af115d239e3f1894a91b300f43df8bdf122d224e1df87b9a2720e723dbd13706e51e4e32388d28e1f2f7c426421f807a087c173c6470bd5087e387803d0f0e1e0c2ef85cd08ce087c17386450e021bfc6708cd3055213840898111220a1f4c1268251016e30923aac7e30a770bcc29d42e7843e1c3c01e8bdf05ce213429dc7850f061d12173c21f0e1e00f45ef910905e6213210fc70f007a2f7c47987230bbe1734233870f007a2f7c1ad835305ce0bd4469821f0fb223ac40882510f250b9e2ea85cd0e46158c2ef84670f2e20442258c9918221ccc2ea85cd0e46158c3c1853b187a26b417387548f2f1e5c3dc87b68fab33540708c988f6f1e143c187b68e1f070c3c487870bbe17341b0835311a6191432086471126119c15f87bf19c232b468791050e1e0ab455487ee8e1f01043ea868f0e1d224e6688cc919a6224c46bc7650081220e0e1835306c20afc2ed85cd0a0e0d9444148d3807a17aa45fc2291107)) (q (ReplayFast.packedGroup 6 0x10442058dac93f310442058da293eb09f434c49cd8c0e27324f9c1150a46141a4f8ce070782346a4f7c12701f927b61e1839c93d70f1430d49e58552072a4efc0dd1c19276e06e8f6293af11341fa49d58fd60dca4e7c4e5073d27360fc81de80f30f1403c429d853a1fea4e5c3f90a6212cc27083a0939312d47ff49c189fe1d541db8489076e12cc1eb8938937b1d2c3a1830b0d8926de06e8f3893630c4436249af85ae14424d6c4ff095d1f4622687d10739266e06e8e4e930f0fdc2988986933313841cf4987896225f625a837692ab157c258494b899212c23efc3bb0fbd24462708910927315142a885e2924b132c257491d87f2244629884b281a3034404249018c0e07fc15881e091fb101c43a48f981c237aa479c82d073d23ae347861a91cf17bc2f548d9849a0794463c02703bd22fe06f88a381c239ba450c373113b01cc44dc7ab10492256014889187720edc446c44307762042445c60507a20ed2444c1eb034521f6243838e90d3181443443a188960e82406c53107f11eb63d6880c90eb00541c7486987a20eda433c0e11e0121962f885ea90c7049c003805e90bf405c1fa485d877e0e7a42dc3c3073d21660f281bc90af113480f83f4909f06040e847db8bfe1f6a424c49301b1210e15081c090671044414c0bb00e5206e14886da90330f041cf47df8fbe0ed240bc0e11d9120560f881a2902340ac1fa480f90421e5c32c47ff81be396a3fbc74d0d1a194a3f0c5ff07251f7e22183f48fb7005c0e047d187ea0eec203838e8f9f05a40aa47c588220fd23e0c00f00051dfe22683a0832305a400680fe818b00f4062408f8322023a092c515024911263be84488ef70b6485447158f0e2f5a389c77f0e29063e3bf871282c7063c0b1476d8ef61db2388c77f0e2103360c980cc8193064c06446938f021a4a090c19102411d463be87508ea71df43a947bf90c6213a3dec86310651eb643187de8f57203c3d647a3901e1e8a3d4c8570f551e8642b87a08f3f222c4214797911a21d23c7c88d0f511dde44e88688eeb22743cf47739136219a2e2c8650b891d8642e85c48ebf216c2e24349902e0d223aec815069105ee0c6817a82fb06340be40cb8326032a2b7c5a70add15c63c185708b43066c2d04479802211e23adc781225d1d5601490f68e5b00f4878472185b243aa38fc00f210d1c763c290a28dd71a0c84040db8336036a06ac19b01a903660cd80d881af066c06b416f832e05ba34dc7890d351a663c486988d2f1e2434b46958f121a5236fc63f20211b163c287608cbf1e1c39046398f061dda309c7870e3d14463c3871c831306540c444e78f061dd2238c7830ee511ae3c2875e886b1e143ae43ff8f0a1d6a1ccc31321810e0600d90de86cf22543fb41d9869217148628818835b038475e41758692206c40c40ef830202c2076c0250771030e0678088817b07b40e540a9815202f47bf86b11fbd02f635686af1ed102a635486ab0d4e3daa027c4710b9611aa026c0bd009a013c28080ee80f3102c1b9404f809e33443558c94809f013c32280bd007a01342f585f30f061e143a1855b0bbe173423385ef0bda14c487c86c5004e01e44c380a9113a20a43e2804d0f0619143c287430abe17341a98367031214d425740a99072184c35586a51a0d01e61b2835b04b6000c11281490165013e02680bd0f121e143c183670bbe17341b2804f00f211bc0548c0f19a633443b2807d01da27ac0ec80d901d233343a78ccb0c8219c4808843510220ffc47e40a9809a02a4323803d0f0e02f43c485e70c62013c0ec8027035a138431983bb0c822a942e685df00f211bc0018849070200444eb84b1018605d20d6d13f095d030e2988987018624341cc40a98b9a177c03c846f009e013405e835b06a606b4476840105ea08a427381cf0151139e05e804f035a01342e685df00f211bc2008365154a1f3c1ad835311da0bd4113824b0852020411484e70a22000a273c0bd007a1e243c385df0bb618e40f0801d07c50766552803d0f121e1c31989eb14f106b605e804f154a17342ef807908de06b44c381d90bda17c42f787bf06b60d8415385d50bbe10dc1b28353195a33846388cbf1a16340c149840b150507660138003017a2a9401e87890f0e0d941ad86310c6627ac53c8849039e0044877821e835b00f40278027017a07841008aa50bbe17541b2836106b60d4c46985ed0be217bc3138437054e1efc6568ce118e232fc6858bcb1a060a4c1e0840b14fd05d61b2835b0496338461286df17f501e602780bd0bbe17542e6825b0046000c03c864703b2119c3ec856880f300f4387825b0f7a044403c404f809e1f82076c5ed0bde1f44665404f809a177c2e6836506b60d4c0ba8647009e11bc13088ed0f1d013e0ba8647009a02f401e835b06a603b4476840105ea089c01080a90bd6000c0d6804e81db0d4c0ba8647009a02f401e836506b603b42ae82f50452089c0558003001a17ac2f985ed049503b60ba8647017a00f43c4878701d9076601e8787017a1e242f386330c6201342ef85db0962008488c800307020f8a0bac7bf06a60d8415f817480ab0afc495404d817a00f43c38783009a191402a87550e020af43ed405591e6076402686450b9a177c02a846f080a158482a4055809a191405e80550bb61734283803d0baa) (q (ReplayFast.packedGroup 6 0x2ae62ed85d509be12043718d06956f1e243c38a958d6a2cd2537c7890f0e2cd435f8b248c2b1e243c38785166e27a430a8b3a94bf05a4046484d86ca0d8400f8a94908301f43c4878514de297a29dc7970cad087e29d884d043e21024b0c0410c9601f2426c21f20aa087c42685e70f0a1e0c4b04ab583d612e2559c55d080526163938984843f00f410f8755009929a62148400843f087c27f804c94af133c257421f896629a400183fb0aba12bc2f3804b0b9a0d941ad85350026003452b821e94d3177c0148a68937f012c34f86a3137d2ac62268a84955f101c5424aab80560eda554c23d001e06f2553c09108d92a662ef85cd04b611b2528c03d06ca0d845284a6d99c2102c65f4a67807a42c2528c3b5003e2afa2e2c02507690be63e682f902f50d0e1a185c49387012c35686a7137f339c2408d008dd71a8437549bb8bee0f9a3eec0430fb926e60f681c8935b211467c499f802e000a422c69f0d4633ec2408ce48fc7337c34f8cda8873091421c404b809614ee396804c82f3013424085d50b9a158c29d8564809721140bc849d0fc6012a496c1ed124f068c47fd0790391234e837886e908b21140bc86a91a1d05e64698cf302f22a9a469c6ab193a1a7c3558ca502f317d481b40f58bea17aa025c63d01ea177c2ea85cd009605e421c8565115f0bcc4c948878dbe000a42ac01f1245211635088448fc717dc3f14845908a1a9c68348458bea1f8e01e83e78c8217aa07ac04d0c7e03d41f347b5a19a0dca372c8dd18dd12f63728d0687cf0f9c25e86ea8dcb120437246eb8d5e329236fc36506a60094015826087cf0f9c25ec63f0bea234a1f3cd0b0c7e05e402583fb07cd012e02587890f0a1e0c33b821b0e890f9e84985610ab6312c06f8cee81eb1e143c186a50d461a8455087430ab63272062c7e90345012e025863f009a00f425e85eb044a19b420180c501ea31bc2408a9918cd03d607a86a718e503d647d855b0f690316025863f009a00f42f582250cda100c2008461045217b402a80c5097a1b7c3c387830bb617541b2836106b60d4c07a8c1f0dd61bfc68383e70d4e342c2ad82a7057e137c01581df076e447410c43e7807a29041f3825119111bae27f86e488ef1a7c5318cbc875f176c2ea84ab09bd0eb612881c881eb01341d683af03b600a42ed804d009618fc01e85eb0bda1b7c2ef83eb06c20d9425e8219044a19b420181df076e299c25580f4875f12d44d643ad809618fc1d640f586ca12f41b0820f009a012c31f803d0bd60894336840108c21b7c07a89ba875b1a8c1d6891719e90eb647d905a83b7007c3c6404b809a190401e85eb00aa17b425e804b06c20d9401e802b03be08642ef85cd075a11b40ed43ad86c20d9442a821883b7445c1da40558c820914112404b83b61a0c25e804d0c8200f42f585ed06ca0d8410885f50bee177c2ed85d50b9a10e4025846d124e1bac02a83ad04a21f8c6128c1114762ffc5e785690a7a103458e43ad8d6a322202ac8fb0e5a0ebc457404b807a1e1c3c1836106a6012c37f8055075a1f8c64486a518ed0eb601e87830f0e1bfc2ea85cd0ad212cc42081c59542342a025c02506ca0d8410887850f06177c2ea85cd0096215406d80af110e141408884ff137e15945338743204e0eb447f81c508ee267c4224887804a0d942ef80db14d92156012878c809700942ef85db07d60e8c02580b283b70134320803d0bd617d42fb85ed097a177c1b289b9004a0894115866d048a076c22180b3076a036c025c04b0005076e1b2836104221e1c3c281db19ae32dc67c8bf1081a1bb652986b514a1076e01e87870f0621540ed83bb07461bfc44389bf0dda337c63f8cdb0e1607b481346ed8dda40f44e1892d18f11bb643d868b0dda2a9e6838aa38d4a32a24e1d03d202a068c1b981ed081a2f6a4dfcc6d0d3e31ba4dcc36506c208442ef85cd08da26e46318c0318d211440ed49b99372249c3c289bf03b6297c35a8cf8937f26fc0f68c7f08a230124dfccd708a2306a4dcc7890f06270c4df867d13712a8634f86a31a1e120467a47ef8fde343c240884c953f17e42f54a6d830202ba3afc5c30ebd249e53687890f0e1e0c4934a6f8cfa29ba531c48114c529960708c9094c72c9c64840f58bbe176c1b28361047e083c07a83eb14c632141288c1a94c71e243c384770cfe2d8c4fb8619160529563c4878314ca298c33e8a54953b14141dc4a9981c2316a54bccfd0eca33ea54ac02b041d2a4685781a2951f3fcc0e54a8988962a1683883f494eb032c167851b0f7609a40914a6d8d061e243c3878314da19f453a4a838e561cc403e4a81877e237253fc63f085e100253cc01d03bd29de42a86830c2d1b7e2fb86de94d70efc5354a71a26e0e72535c7b7073929a62e6802108dd299e5338bbd03da2ea2533c1eb03e23212530c63f080103d62f680f494bb05bc18780fc94b716042b44a598452295e2008a49815a28f2521c017071d290601581e2947b0cd40c44a3b981630342f14a39877618d251bc27501b528d606e8f3c9467112c1fa4a318f5620fa512c0df1c1928860708de4943318bc36d4a17855a072a507c4e1141b12d42574a098abe12ca42cc22b10b1261e205898694070c3413883689403004c0de49b18e961d142c289b093ff2fb45f5836893fb310461f836893f7) (ReplayFast.packedGroup 6 0x12c30090bb083a1b9c1d18b7482f300943c28789140e1e1c5c3807d0be205e41e983a316ea0c0c3738c6f03e22f1a0bcc5f1004a05e20cfc21f0096177c2ea843d086e0dec03285f102f31f0c1814041813e013430a81b7043e012c01e87890f0e177c2ea837f086e104c0bc8601083a0f640cf8041075e111c59a89e7163e0e8c1d38b290dce31bc5e381eb0c2e322a223c21f081642ec34f8cba875f00f43c487870f06176c2ea86ff09020e8c26f8b53163e2d0420586bf1975067e2ef821f0baa012c21b85e7007a1e1c3c287830bb6192c03d867f033e1bfc24083a309be292c3118b211636086c35f8745088e342a0cfc64b0bbe087c2ea804b086e01ec39281c5075e113a0bcc6150bde067c347817919f61aac65041798c2a067c34785ef0c96177c10f85d500960dfc21b807b0bce1e143c181790e861c9467e419f8bde087c2f387850f06067c3a181790f061e142f387430a62104c2ef821f0baa012c1bf8437013e18542cf840b21761aac648459f80821e243c38b3513ce0fc441b90150dc633ec2e28cbc833f01042f784130bbe087c2ea804b06fe10dc04f804d0c2a06dc3c487870b3e2a5c392819e8b3f01042f785df043e175402584370f12173424085630b3e32dc67e840b0e4e2cba2cfc5d5043e17342408563007a1e0c3c386ff0082177c02584370f12167c393819f997e29b46398b3513ce067c2e2c61906e5167e3c485c51699104e02684130b3d17161d188c28b3f087c66f8577843e401a209c21f09021f521bfc37f008217ec0268413088e12f6685844f8f061e142f38743043e05e465286ab1a0d111e3b284bc88271854026874f15421e0c3c285e70e86087c0bc83af8d3e2a8a1bfc5fb0be2013430a868f1359027e0268615007a110c2098451013e17c41d7837f0d1e1e9460d837b0b890dfe04f8443009a00f41bf8025076a0e0c001437f875e027c2fd85f108261144221804d036e1e243c38c031836307c422837f07a624f45d143af813e1a0c221804d007a210436f83b50706221a181d03b17e1027e10f804b0f121e142ef85d5086e027c03d83030cfa2cda04fc3af0bbe175420984510886013430a85db0b9a0d941b0835b06a6102c2088a3b196e4364012809f10890c0e30a85df043e175402584370f4a01040db83af0c02104c2288683088601342f3803d0f121e1c3c2878313ce2cd452786df076a0eec22783030e4a1b8c639844718dd0c0e2ef821f0baa012c21b87890f0e2cd402085db0b9a07b40cf83730b3e28ea0cfc2cd0d6620843cb86570e4a1b8c181819f150e1b4c59285770a261d448858710889f177c10f85d5009610dc3c48787166a01042f387850f061c943718cfd19f6111e0bc8742875f177c10f85d5009610dc209804d0c2a06dc3c487870c2217bc20e83d90fc61e942ef821f0baa012c21b8451088e113c341844306ca0d841ad8353075e3174636840b156d0ebe2ef821f0baa012c21b8789075e19444f389f708161ae21d7c0410bbe087c2ea804b086e1e243c383af08162cd455b8ab8875f179c01e87850f06177c2ed85d50b9a32ec51d874f004a32fc1dc83af0e8519463c485df0bb617542e68963164a2954205865092c71e243c387790aee1ae42058b3514de0b342898b9d16151ae635c8cba8fc7114434184430f121e142ef85db0baa173403e88410cfa281c59b840b18be194651d8baf03d6167e12d8c7888271a0c221804d0c2a06dc10f803d0f121e1c3c2836106b62e54631865100fa210433e859f0dbe2e1c50383b50776258c658841319ae17bc66d87e316ca1b0c1538a928fc7087c02685db0baa137c24087e288271e243c285df043e17540258437166e104c20a8787170e0b343088601140a12d43698375152620840cf87970ca9281635987850f0e1e245c3807d0ef22d94289886111321b8c3884963843e17c41e98cd703e22ed2328c21f036e318c221804d0c2a1e243c386510be217ec66b8cdb0d1e21141bf83d3176a24f60f889631409211601e83b50dbe29da328c615043e012c2ef85d5086e19443d2c67d12791cb666d86a30d3e1ad666a848119bd1946020821f0bce1e143c1872519c21d0c0bc8c990d56337a30ac6150099185e54c81de8c2b012c3968d0100961aac6514371805607820dbc5ff0bfa06dc02585f3043e0dc44df8cfe86e3012c67b8cd90bbe176c2e6846707c21e9430b41b7843e17cc2fe85ff06e2335c34781b719ae336c65887890f0e1e142ef85db0baa2e1c3e1870b07c2337c2408cd509be12dc5b241b7843e17fc65885df0baa429c2fe8cdb0be6335c3478615082e2fa42f387890f0e1e143c186510e9e33843a18a2d043e17cc66b85fd19b617fc01e87890f0e1e0c38586c10d7e337c37f83af151a06dc51346158f121e1c54a861486e317cc2fe85ff14c633e465b840b108a177c10f85d5214e17cc2fe8cf90f0e1e142e6846706e22c8c35a8b2094c717f42ff821f0f121e1c3c2868f1576102c65d804d157a2e1c3858a6321752af61b0836506a6102c2ff835b082243642fe8cbb043e1e243c3865114c642ec3858a2d847a28b255dc68f0082177c10f85d5214e17cc2fe85ff007a1e243c387830ef2176c30a8b3513ce0b3430c8af307c22adc5ce8ab9164a144c2bb86e31a0e1c4437f88991fd22c7c2cf844710c1)))) (q (q (ReplayFast.packedGroup 6 0x113e28084ae888f0b8438a441d8ffa08c2209c42714c10f6618a866f08d50f4e1e9806900da233a1e9c93f00d622e21e5c51f0a5a046a1e4c62707950f1e00680f6875f00a454e43898a5e197a1c1c55b09610dfe1128329044d0dee2c1858909610dbe046808704f603621b4c63d215500f601e8a0286cb00f44e04361807a24e21adc03d0a7d0bfe01e82fe86a700f48644347807a1dea1a1c03d0bc50c0e01e8368859b1a6c34a8277052b08e4112421f807a08940ef81e304720b4c1b4420f8de61a2a0e2c407088610020dbc19f134d010609b8946807b00f40208792831b287c1ba409f8d1e186c42c8656809b1184202403d813e00f43f7804c827b1a3c32b40c78b460c9487040c390fe21aa04fc04114cd01f64a6898d026a2b2a03dc55f02a1012e497896b027a25a2022c64505e6089a01ec04d1386177c2ea804b009a01f4063843700821e2401e87870c620f641b283610c661c8c0db85cd00f61d94061820f013e42ec02284810ac60a5429b823d0389027e06185df0baa012c026807d018e10dc03d876500821e2401e87870c620eec31981e5036e1c8c2e6818d013e158c2408cbd19160dcc40f88211fe620ec0e4868307e1063606185df0baa012c026807d018e10dc03d87690ece01043c4803d0f0e18c40db87850ef20d941a985330a7a1c9c59b8b3b0cfe1a4433e8a531646098405683a30122263c595818d02fa14341a140c38bbe1754025804d00fa031c21b807b0eca2a940618c6f0902245a03dc96100f507163c48785043e286c515864b1451030e541807d154a177c2ea804b009a031c21b81b7038a027c20590bb0902299414a409f8f1201ec04f80c3165e086c33f8a4c838b0b340208789007a1e1c03e8631077618cc0f2804d018e1c8c0db85d50b9a158c0e2848108221b9465e42cd9506177c2ea804b009a01f40638437045a087c0e2c5d5009a1c8c0e285cd0ac612042bd421f84561e243c28ff5013d01f602689c3009a087c240807d009612740db87890f0a177c2ea86a1059a1f241b5840b086e01ec3478725166d0b3603e868f11ad03a60f781c880fb013410f8481009633dc67d80e919f21d3c3b2807c81d3013410f848119f6012c67b81b70bbe17540748437196e102c3b2807a843f087c00681c50005087e2ea87230b9a158c0db804b0bbe10f416686ad00961e141b2836106b60d4c67389ff0822087a166c04b0bbe175421e81b70f121e141b2836106b60d4c29b8ce519ce27fc208807b0e4e1a3c59b42958096339c2058cb4843f01ec3928b30838b00a402641b7809a326435886ab0d6906d632288fa8367141415f419f95d204d44ad418f801a02220bcc0eb0235030e3c2807b16621ca43ca409f8f121e1431d405d90e220da022c36506c20d6c1a980c30822436420580c28083010402e8627008a027c0da80028187012c65c840d17e5027e020805d0c4e0d841b2829480bb010410f818f013e06bc026805d036d027e020821f0096177c2ea836506c2027c21b90a70be205e4108409f809a087c0c780410bce00f40618be9033e06cc426809f076906ce10f836506c20174108419f8096087c66c85ff0bfa17cc0d98cb119b6335c20b868f033d030e0268041043e179c01e85df0b9a0d941b082250dbe0ed42368a99014a030c044800f041d030e00280c2831f063c2f98041009a213401e83b5059a0d941b0878d041e17cc026884d043e17bc54c83030dd6113c0e243038be211dc2ef821f0baa012c2f884370f0e1e14205807b060619fc37643038bbe087c2ea804b0be210dc3c48785033e2cdc8288a6e859b063c02585ef19fe26fc026418f80820d941b0818f0bfa08440bc81b78082012c508419f8f121e1c3c28b37166a1b04543418f8dd612f4352869f1fe2211c65441798082087c2f3804d14a2027e54c82248083087c3c487870c2a01340bc868f0082027c20e8cd708160d1c65b409f8c2a05e4020868f009a027c205818f196e0e0c556418f881617c42f784771975027e30a81790d1e013410f8cd700bb17bc3964041808201f40bc867f0c2a1a3c04f804d043e00f43c387850f06177c2e6805d033e2c8c52989e9167611b41d180ad059a1bfc595898f0dce14342cd832519f6063c2f7888f115a1bac3b6419f843e012c2ef85d506f610da02ec04100fa05e433f809f009a087c02587890f0e1e142ef85d50b9a10740cf8b591676282c5398b1508da10dc1c486df014a01741b78902833f1e243c3841d008201f40bc867f009a087c02587850bbe17540cf8af5148e10dc1c48886833f18540bc868f036e010403e867f0d22027c0268395043e145c0cf87bd11320c0c1a3c5fb13590c0e10f804b0f0a177c2ea84370c0227a435982cd0e25067e02587850bbe17542e683c707920dac21b8b2314a627a423680a5006623c20bcc041013e01341ca8615043e00f43c487870f0a1e0c2ef85cd170e2d54503846d059a00940bc86e10dfe0e8c20e8b110f86145c66b818f112e0d1c181819f166d0c0e23d840b078d05e62ef821f0b9a1e143c48041013e2d542368787170e01f40268615036e012c2ea81790bf617bc21b8b3721761b9c5ba85771fd2102c3e18cb682f3009410f804b0f121e141b2835b033e2cdc181817900ca10441258c63045a28ba181c7850f0e1e245c3807d043e) (ReplayFast.packedGroup 6 0xc5c18e897b0dee02fa229c2cb08a51dae36486c488eb06540cb81350dee02fc0cd88c9090a0bdc2ee818b08ea26bc48789a70e8e1acc686875111521dac43046f78b9e0d4437b863894df173c1a884e714db19143a44a678ea2269a531c031024504e609c8a6288a700bc135845294cb173c1a8873902be18e2531c195032e04fe09f893280831c8c2e7835109ce01024d2c7cb024125664ac81351349243e09a857f134d242e0ca81970332243c09a890a8d3b17841b1862b0d3901060ca8197017e175c1ac872308d62984020819512fe065c099894494c306540cb87350e5206da020c195032e1c9c020898294ab066c0cb835906c6092c008808694a730ec5e88411188d294601381e0949f10a40088a69080623ec1a9838e949b24bc1a14a4b8d561a9477d4a47866e09843058638948709c4125488f943e223a520c25b03bd28ee2c3816e945f191c2004a2d85ba1b3c32f4a2b84f6036a514c52909bd135e26884d70685289e2138402943f0edc24483b8942318f43a54a0b8806121c2024a078c7a1d5c3a44a05878a07c440a861b14071ddc3f2448b89161a6a4dec4b501fd1de612e82550605050e2e485cb02851da632085f90ef1145e32189bc86f7121c1bd84b30a2e12c2037c0bb01361da403749f78826169c20148658c0621922b8c6450eae1d243a283370ae11f2632382f10f921d2a3d6c025016105f618d82e90f5a05f24f4c22d034506ce1af819506a2066401481150366045a4f3c021016126b64d68cc29387066c0ca802508c202c24e0cc130aba2ff24d6c55d186d23fe0f588ff1111263e0f588dc92f330dc1e08ba481270f04049417f832a06640bf496d86be066c1b18199000a016402d83c90421259638b86d685f30be40b14915832a065c001815100362e92049c00d0125236e090826904c517062f781cf8e2e18da0e3c22b034d024e0cd819511b6230404989ad12f2170448a8965039e25b400080af179a025c00a8be1038e3ff41a8836306be0d6400081950332270a46dc9c100020d7c0ca835906c60d440cc88db131e270e08b8bdd09c20e6c5f284ff01c227fa46dc9ad01262f740cd88db0d560af45fb49c1802a2f841af819b032e0d641b183510332209c80a89c103ca01845cf809300262f540f8837517de12d430380fb054e2f742f786370d561c5c5fb49c19ffa00545f081c786be0d641b183510026071c5ea4915833606640f2802f00c22e7a2e0c199012626b448a82bd0b81263e000819b032a110c04a80b1179917065ee86ab17ed071e0cb81990fca207c4e04093802a2f84000835f033606541ac836306a206645ec85c100c22e7c0098bd503d623344b280931386263c0e349c3832e06643f987ed0fd640f44e0c375034a26fe25a829101f5024e000819b032a024a4d6c001032a06644c7c2a90229024e1268093015e2f322e0c35f06c6004c2e0496b878a0efc5d8496985aa07823f0c48d0fc1258e16c82d103c125861e2870b06ea240c30e45a180b2017c24b85a091431034450495b80be016428f84970685251e22a90408ec311fc2ba8760927f0b4c13981cf042d24f600d811c92730cac0c484fb0b5612ca497c5250a3a0eda48bc5c70ba611b2481c7eb10d923ee23084008c6b181c31a48d78c1617aa467c027056e078a461c48d0b4e11ba45cc00f085e0924044489983c20cbc168803c912f08f4113488f87d60eda423c847110f114422a8f4890bf16142354859891a036a426c46b0db9211e704844b1c151f8e11e87e2908b17cc420c60321611fbe3eb88728fc70894113837f0ef51ef62c787bc8fc309d405280d68fab08f411f84408f93191c3e1c337065a08a22edc647065e176a371c3370dc51ef61ec846b0616089a3d7c6470802005c2ff87e10806290c29285a70b0212241a147a58c8e100484983b507720d6e2d2835a8f2b10341b947938b6228f23bdc00f047a2aa4392877b03811d7e3af87508f07093411247798002089c11281bd03821de418387828ef70c1c3bd4789881a217c1bb478785e605523c2c6470c2a08943c1c3290ef709cc181477983820b640de4769a0721eba3b3c009040e06fa396c3c506e51c9611e800f15520b640e0452f805614ba38ac0bb006d1c4e24a869a8e233d341e08f3e8de7141408d443f80560ee221dc43f0ba610ea290c7010e0e148432f46ed8b66139a375c7a310491b9e3ce87ae89c7109c27146e587820dca371c5b30c711b7e16f81148d8300740fe81dc8d7f183452045338a66187235cc55b09651ad6114830904491a562578a5b09651a461008a7886b7147c1ad468388a20fe233fc2430cfb0bb41134651848a063a325c425079e0d0a31dc6470c4f1834015822903be188e112832705a6178a30cc2290bc6089230bc04f005616d4027846d0c1a122408883b68c2b191c11345e384f20c2418145df83be07742f485db864e08a22e6c0230b9907de0cd8199003a00240fb80588bab066c0ca85cd84b602ba1d7c609075d17160ca81970d621ab46178cab05e6053a2cfc01501f115ee3398675062215de2c7843484ef122c13b869a8a7f0efc30d853d873a14ce416886c8a5f18341da45178a3a14362d68342897b00047fe87751fe60e7c01c81cb09c2047c154811a8903156c201414984f6052223dc0db04ea089223bc5210c25)) (q (ReplayFast.packedGroup 6 0x2e940fb8c27054e0a4c1358c3b0c2a265c201426b8122173c2f083ed08a211b4545873514f5098e020822f8c8208a20f9c501096505f627e84b282c718fc2178402824b132c2584095812a1cbc39388e4812b238c39a8906811f082c0de4041811e09ac0ca819702a601040f9826303360d642eb822b01162f4404a8067129a250c09287230e5e11ac4a74125832a065c0a98041045631443228226812b06540cb81530082311c135819b0456022c5e8822f03e6098c09285cf0bc2237c477859702c605f4553809482c7066c1ac85d70e461cbc23588f0812b04940ca819702a601040f9826304d6066c477859711be311c115808b17a208b4613822f0b9e0d642eb836318a205f4322874b14da024438682e90d89023e0ca819702a6010462381f31876098c092819b05fa309c38f8bd102c60b2c6288a6d0e9a196443988771fe61ea441e83f500e6110c0ca8095011e2ff41d481c918550ba6523908482c701040ca819702a607cc0cd826b04c604940098163060222ec46f88ef0ae60bdc18d859705f1058e1358195032e054c02081f304c604940cc8919123e242418d857306460bdc0b182e910161f32191c3590bae0664391872f08d62482180c02f12290bf61358195032e054c0208c4703e6098c0928b930336062c1ac85d70332067417e86c5189229b4628874f0cb22b344a788f11242287443b887906360bdc52a87eb20b230cc1b981a30a32114a17ec19d04d606540cb8153008207cc13182fd14da31441808c3314aa286c50e872f14250c060208195032e054c17e8a6d18a209ac62381f31876098c18083230cb219ec393872915950c8e17e8a6e864317bc38b8630860b17bc38b86328603066c0cc887710f21fac82c8fff06e6068c0d384b50776079414880610dba2e942f783c518850bf60ce826b032a065c0a98041188e07cc61d826306b2175c0cc874d08d6196443b88790fd6416417e8c331ffe26fc0d342fd8c8a2954113426b832a065c0a98041188e07cc131819b0bc2175c21e843700220214115826b05963144322874b14da08a43b1874d14ca093432c8c4310e61a3c3eb86868597065c0ca815300821abc617426b832e175c0ca815300820d643628c4914da09aa0f9c195032e054c02083590bae424c323840303e61b146248195032e054c020874904d71a8462841f3988e101c30a822b0c8e08a412684430b9e17840f98c2b04b611bc30685eb0bde310c34790d10fde195a0f9c5e106c6101c32382290c2a175c1a881c304c2270c05581f3133e1f520f9c1c30456066c0cb835906c6309c125847912da30cc5d2819f92f2263a09cc1ed150104962eb835903e61b140cf8139024a06540cb81530082311c3478a651885098e61d8c470336065c2038a530816022c38f8a55186507ce5368138833f031c09cc041032a065c0a985cf06a2314409c817789ce05ce0b9872f0e5226a20b9c98512fd04e60ca819702a6010462885d706b211ac4d387371305023e126819b032a110c0474125808206540cb815306b217842eb8363024a11ac62886991302268c39789aa824b031c0b98125008206540cb81530272311c0ca819b0bc20d8c34c88cb0ec6065c342887b10e2194c32a840700d208ac0458bd082e704940208195032e054c09c80c70bc20d8c34c84430336065446589ab0e7205cc4b9808f816a023a0b9c1950336232c4d18763188e0934221819b032e1a1c43d88710ca61954203806907de08ac1fe808b1b2504e63a68a6c824b06540cb85e106c6049434c8934824b06540cb89331262054c0208125126e1cbc5368c50824b06540cb81530082311c3478c4306b2175c23586c514ca031e322874a811f025c5fe4041811e0514020408f808206540cb808f027624c2047c141008304e42f0836303e6066409c891b00822b9c28d82cf04c6065c4a2819b11c206544bf835f03160d642eb836304de1214047819f08d61b1409280c705fa0c040ad8a7d142a127c368802d005e274c0d587210432181c85841258332246c0cd88e1032a25fc0cb832502e60c8c19080bf14ea28fc54d8a65005a00bc49f89d2818f09bc46d408f84de146c1678305011e05dc46d408f8afe1214047404184c604e40cc891b032e25140cd88e1032a25fc02085dd06be062c1ac85d70ed6049416582c3058e274c54d8a7d0d3a1bdc57280bf090a168c13586c50a22111c0cf86e1158a15fc28c80c684d7066448d8197128a06544bf818b0d661b3c3648adb033e15e428a875e84c704e42f083630f0207ce34c8ae4824b04e453b876b04d6066448d8197128a066c470819512fe01042ee835f03160d642eb83630692434c13183dd00a6298c2e18367158a29cc4e9802f024a2b6c3a886c50cbe067c30886290afe11240f98ae5033a121432680cd142a01941254a73827229dc3b5826b008229ca53bc19512fe065c1928321017e1bdc54d476b832e04e44a2819512fe0d642eb82fd060a29f43b5819e94e7066448d8197128a066c470819512fe17740c5834921a6014c2e18a63158a111c3a88adb0a2a0482531c0530a32298a3a8c6b30d8e067c2bf875084d7066c470826b04de274c34e8ae494cf17740ca82cb058e259c4bb86cf088d22c62ee835f032a22c4455876d0dc2144435986c714cd1bd62e783510dea18e24d7c195032e) (q (ReplayFast.packedGroup 6 0x3e22bfc493086d15f60d386590af31e5c3f34573809e126a2b6c00d02da0904042456b8bb2146e21b836e89ef0234249808485ef108c17b44ed88be13dc0a144358bca10d2185c73d061510d6276892f095d0c2e18584348217009c0938129021607840f18273043114362028a0b0a19146601382b10dbe0782288c303056607f40f0449f8332065c07b4485857a0782240c27501b111fe19b84e688f7009c896447581ba382a238c4e11239115e1e0837487af00a41eb84f5076d114e3f481a4889310bc53f81630b4e11bc2468650888f16042c4840287e3102c1f8444581ba382221fc375202e0fe217cc2f91bf510f671a85ed1c75107627884c3095d106e413839e87df13c42574341868203f21eec24d00a90f661ba9137139d0e96179855f0f9d0e8e1e0913a871307ac44481c906f708ac3c143798ab605cc1b3c37b08090d9629384ae869316041a1433f8a0a0c9601483b6864713f4257432185e61d2a18ec1a50d86187218dc24d13710c660f683bf03190c5e113830586fe0bd2180c0e11c250bf61e081eb03190be60708df2812b090404a42f7885a0d0a174c35b0809087e320821e85cb18141b2419383261d82171c3290ef50b2e1e6864a8533189c35f426f8c8e2962135c42713ed099e12c85de84c728ac23d42498c761afa111c641044508c63018320842b180c1824213804629020ecc63f144d06de2fd8298831708541ae821282ff08fc3b44177801a297a0bac6450cfd05ce321848082cb191c2014053804e014a025c5f90095010e196804282bb149c5164145805205fa09fc60d087d04ee3068aaa826b0b8c1c441338b1e0f62091c647045103ce013890081930f141ba40bf862a162c23540ab8c1a17aa04ac6450cf901f622a82510fa501a62b685c70ad5019e43f87f080a7182c15e81e28097003c12481bc80871d04020c5a909cd00be04a802f028a00bc04a813b012a00bc0ca8197028224c2017c197005e251404a8195027d00be04a80410c920654099890b026a014c0348043067e0b944d782630a36012c0db890f089222941348123012a04cc09a819503362324485805300d2010c19f80410c920b94025890f036e11244548a631312229c3fc831912e20c5c4bd802d005e259c49f86110c5a1d6c165404b812a04cc485813500a601a40218195032e0c7405f831912e20c5c4bd819b11920bdc020864900fa0b2c033804b0cd6173c1a884e70c721bec8584067890a019c11888010ffa0f7444280cd0d2600b40178611127e259a03ec5cf0bc20d8c1a886610d36139c420863880d3066c0ca8095026604d44648041032e1e043be82cb134e198c332898d011601a45c740538336065404a8133026a232402085cf032e0d44133826f00960b2c32d866500a61d2427340538336065404a8133026a232413782cb0082065c133804b0cce2634332890f036e0bdc3248173089222a422281648087065404a8133026a0bdc485818b032e0d642eb80430b7616fc28785150a3614644d0899d04c6262437a8a67017e05d4458872314c21b1c21a4043832a0254099813512160104324819700860b0c16782c712f6098c4bb86f7017e014c0db890f0e8e298422488a9113e22b403e859b13421be41358475059501f60cd8195012a04cc09a88c903162184242876d05961b84135405380820d642eb86c9142210d2021c19b032a0254099813511920bdc48580410c9217740c581970bc21d7486983490f3e014c531898905d2010c05581d9121e15f42bc807d02462674331802d06f20b2c1f5861101e502ae04a8133026a06544c485b90122065404a8133026a066c46480410c92173c0cb85e106a2115c4ca846d08de0fb431f83a3074a26842cd80bf09ce1d24055898d00d2106a021c18b02660bdc86982e902ea22ac3ae80430336065404a81351192010432485cf032e0d440ae80c90b72019c034804b00fa19bc0db87530e4605da174c19b032a0254099813511920bdc0208649032e11fc242807d0596199c0258067083905763ae81d9008605740644133812a0654099897e81e709bc24280f2859706540cb8957026a268a135c195032e02542e7835108e202fc2ee835f0c26242c0cd81990c5618a403082cb04d600bc01a88e8859706540cb893b026a259a135cbc90eca2f12131c09504c62b9a0dbc095032a065c0db4223847e088a131c195032e25620fbc027022d02ae31e86690bd502560ca819702a6010404a8a0718921a946174095832a065c0a98c51012a1a9c6264095808206540cb81530c8217741af85e106c60254113823f184e02ac61d8403144e19b461981f70c16180c3048c2b18860f841088c37077e25420fbc3e7008102ae0ca819702a6173c1a884e7012a07dc628826306be0d642f0836307da11b405586ad13f907de0ca819702a601044c98bd118a2066c8498c3b03ee11442258bfd0f5a30da0fbc0410336065c47b8b5115a6254c394806700d22d3c511866f163902561a88195032e054c1318c5106be066c1ac8363012a2ff40fb8c3b0a6e27f44f380ab8b9e178423380ab02fd07de0ca819702a60104320822718a2173c1a884e7080619bc39587370e622bc204ac195032e054c62885cf06a2139c131804113262f44320835f03360d642eb83630122098430580f5185e10d462480950176) (ReplayFast.packedGroup 6 0x23e2f9808e937f0cc408d49af831226ae010811a9353006c08a44998bf206f206bc49901ad080e11a82030379269e189830304f209ec02c49a38a022822289c4c709610b160f683bf14d60e743dc8827105e15d481e877320de069430e81cb05f60b1428986c3050a0a5c403826d094612ea4d0c7a10fd600e41ba811f096a03f22d0c01b000e049c2d0499f857a29422c6c0f701fa16340b7499d8c0a17aa35fc1eb20f5185e02786170b6a28f435f4997949a11ba4cac0270229263627d84b292f7111c4bd49898b060fec2b449858c8e08922b3c5830ad101a62b380688e431c840a7498385b604522b3c5670b0628ba117c22f04950a0e01181dc81af0a0c06b4981895e00042fd835a92ff021c24680a306dd0d9e2f48367080525ee28e850c86b70d6c1c84977881a0fda4b9c169010d0d6e1c9835b096125be138896e86430c8436847fb854a1fea4b8c4610da116465058591088124860b4808c8e4f0f0455a45118c161442190c645064118ce319872685cb00a4172475d8bea2482395c75d0e550de6321837892cb17bc4b249358bde24d2421c01310851b8635886e084d718fc13543d78c0a0f5a19fc609067d25be0ab833504c125b60b4814e915b0b6c1534049809219ea2eac02b0baa22b24b3c7570e8525664a480c892af0f140f8871485672054035803684bf182c011825b0baa0acc12f495383da2a424a8c23f0361253e24a89f48c47008c2ea862283f317cc0fc494d8c0e190c47341ff8c8a181c0ff425f8426096c12f861892031184012890081db118407646ed804a1bb22f1c68d0bc525163ab90b6928743444b7839c924319143ab82450cf122c632288b08bc73ff47f9839d124207220ffc5d504b60584109822505e207fc2f1469b877e0dec41687eb0d351b0615886c08f03190c3c046d18c861b4249dc23f008924de30590b085730efc0f684b884bf0ae412f81e28d3318dc140869883f3181c0fc49358e2e1b521bdc7e90fe60dea499d06f06f50c8619081b492631d5c338491f8c82247a121c64104860bac11341cf83ca073a490c1e514710ce619c8638923f091421786748d1b1a3434448c98eae2324503491d8eae1b7248dc2ad1fd924662068da6922b07940e5490f8c8203d2486c6ab0d623caa485cf0512131aac79145798af2068a483c22b049a24b2480c3b505d20ee2279c4f30dfd15f6148857c91e305bc07d481b8e12206a477c6430809210e11d884291d3190c2f548e58e2e1b6a174c9c308c20ba447d47bf8f7e201a471c7170dfd2386322822891bf1aac77a48998e2e070436d80bf817e1b5a0fcc9cd03f206fc44c81bc91b7385c3508e129197258c01e48c98e8622ee196863891631f8c11e859a915b096c14c48ab8dba1b5416e84768b73190c2dc489188162242454c86d0c35229e7b4869f1ecd229670a86a71c2d227e78886a71e1d221673d887b8d4e39f243cc407145d21867d185ed1f49212635886a51dc217f47d3480b84560112400c6a91ebd1ff62f285050e091fe620587ac8efb1df470947ef940623aa3efc4fd07711196232845d06851f367d385ef1f451eb63f5883d0fbe0dca3cfc56102c51e062b084028a23094c288437b83da0dea3bec5f51c210c8637185610641144612c85108ef71ab47aa45c384e20d2c130459588a216522dcc5b90aaa15242e145b9880a16e4201452f938614ba376c46113861e92279c70506661bb21dbc4f3076d14be47d84610a5e0ba409f45398a7240a23b2c7650bf617dc758476d85ae197a3b5c44d121a1dfa325c68f0c951da6270877e8ecb3a142fa8e828ec31d942f987608ecb39442f78e548ec317f4755475f8f521fa23aec5fd0bf639223adc75b1de617e47ea475b8bfa17d477847538ea63bcc2ff8f8c8ea717f42fd8eda8ea31d4477985f31f9d1d462fe85ef1ddd1d3e6e685fd1b391d1e3a385f50bda3dba3a3cf6d0bde3dd23a0c7410bea17dc7c647419f1617ec7ea47399b9217c46df47378e6e3e342f88fce8e6f17bc2fd8f888e6b37342f78dc88e5f3b442ff8f408e5739542ff8e848e533cfc2ff8ece8e4f179c02282f3036a158452183150e911c8618982268c6717f42fc85e70ac201141798403047618ca38ec4170f151c3684e839c8df7085c0dc464d896a193237bca8f103d1bd63eb87e48dc31a943578fdc8dbf1a9478346d18ac21012367c3c10cfd15f63a6857c8d933cf43578f908d8f3d8c3578fd28d3b0efc41788250d370e740e2878a8d2707b42f387e90fe60dee0d1837b13711a1e35886a31edd0ace15981e28d0b07b447546238bce179412d870f0426188c0b0467f94e21b9233ec25b00a519ee0ef81e305a60862335cecf03de3af218ec1f1063919a635886a91e8919961e0839c8cc70f140f888dc8af315e432b46619c1a196e3578e328cab1ab43588e168ca71a8c3588ed28ca31a8c180464f8456281229dc53b104119361e087b88c971a2403389b88c7707b40f88d468c671c743a4462d877e40f480a877303461e2c327861a8c571fb44dc4629846e089a313c5a714b5177e0b480f88b870bdc1a18459080116fe2e9858906dd16ee20284010b4a160c2b345b988be0bda2d1c275011b0214424808c8b37065c0cd808489ef0c3c18684f706ae0c3c18680d90109165e0f881a500721e843f4458b85b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235a0a2c4270c7e19c209bc53707ed023e004808e816b17d44a240ab800e03e204cc3bb0319024e11f849880c718244874035a1fa072a018c1eb034900be01880c11756018c6498035005e12e48498c2f0886037c64d849f191e19342584081896a1ee2017c03100c6324c0608bab006a191c2e7819b032a0d642f083510102326c2ae855b093e0bd46478229044e0f04126802f0802110c04982a912ba31d42e6846e812706540cb819902320454255800101f1020606f85c480c700c40ca8199028a00a464d81170a0a1aa46534035806200d40608baa806b00c401a8bdd0336065c04c8c930126021c2038c970102301c226859b07ea20dc81e871f18b208ac444806318e9024e5ee800500222eac0498c8e813300c401a881d17b902060cd8195010100d6018819b032a00d460380818b9a06cc05a4035813214c40188c970b9e066c0ca85e1033202440558c2f010205146498469089a158c1fc8119022e20e4154802700363ff47f98c751756072c05d8035073902ae04c85310062325c2e781950bae06640988565028a324c226856307f2046408b88390552009c7f98fed18e9026601884b9185e02640a28638813306640ca8031043a31d4013819b0b9a301c4ca82bd097230bc64b85cf0bc2324c0fb8469089a04dc05d8bab000e127c04c80aa843b00c425c8c2f192e173c0ca85e10332070c0d98c93016a301c234844d026e02ec5d5801b1352045c15484e1043904de0cd8195032e22f4462813711ed02d62e785e108ce02d201ac0351165158e2708031028a1dac64940938bba17841ca83e30125138e25581188157066c0cc80aa813317740cd85e1033202641f144b9832a065c0a8449f832e0664266859e8873133422743fb884e0db21c3c38709610e5e04d909503910d7e0f581c883ef17742e7835f032a0d440cc850703ee0afa1b1c63d01e90cf6014841880fb17ec85840318d561ac4018807d19e22edc00d8195033226a408b82a9057a13842828c8119860876003819b0332016402d81e5077612e203ec0310d4a1aac0ca8199028a0cf403e8bb1072e087219ec195033234145e08501043b006c08b407d80621abc35886ab06be066c0ca83510332133c25884af089e14c4270821d1a1a26a42ad82bf19ba1dac2e68c2080631a94355803100fa341426786ab0d5e34344aa80dd189901f635286af0062140422784cf1a12282406e8c4880631ac40ca8199067a009c01480211902304c128807d02320aa46098cc31902173c0cd85e106c60d440cc826108de115446a89130062257203ec6b1067a009c0108c13005213841478cc300fa320219ec6b10d4a33ac3558cf1032a065c0cc8115022e0aa415e84e10a0a1bf437c8c8107f6005419e43fb998600b42ee85e107c632cc39383c118ca12e42fe81e503de18dc6714397828a1404667421d978a14045db419f8996113a055c01b00b5026602c820107c102062e78195032e175c0a8814f05e6158a031c0270102009c001802f00c6005461980dd191d018e0138003032a065c0a8814f05e6018c2ae80150439018e01785cf0bae32cc0318562810300bc0708419191d018e1ac836309c500be017878d003600be21c864706d617842eb87d50456101c1ac8363005e0fec031824b0cda199c04080dd033e127c62c819b032a17341f380ab0c0e026446e837303e220843c78396893f31641b18359049608ac24f863507cd18e606f8c9a8c6b327c3028c750456263c1e08c92893f0f1446088dc872f2fbc4148c18833f0dac2f085d70faa10e401783fb00c60d641b1824b0cda199c2038639010102d60cd819513cd02063238081184e23b463280e118b102061158081016a2f44617819f17fa0384414849f0f1e20840a2897906e5067e0cd8195138617340cf40b58c8e08ac0cd8195032e23b40a7821b016a127c0708bdd180e20a43d3878f0eea1f9c41089571112068c1b98c9f072e31d224fc35f06b20d8c1a889ff138220a43d3878f0eea1f9c41089571112068c1b98ce319020e5e0f283bb0c690206323849e80c710e401783fb06d617842eb87d5080e0204001802900060084031419f98562e940cf8c2680c7191c3a1839700c6127e4d68ba480c717841b585dd07c608ac031896b131d018e0ca819718c2300461383c1029e086c03143978c720e5c06e8c58872f127c0cb819903d60e5c57b4743800623443a149ad91da2edc0708baa92d70f044d680e119252346001822b004e31ec372882520b231540d3849f8522127a21cc36b043b17842eb8439086d00be0ca819702a200bc040821d0c722e923a1c027174d18e606e8baa843b101c0ca819702a2000c849802908861b3c61b80dd192500be017821d04360dac2f085d70faa0d641b1824b0cda19bc31c80210e8523060f881ef18a91d0e31c90930b9e1784014846e8c7306540cb8151005e066c1ac8351015e0bd484985cf0bc20d4417387430c721824237406383360654031409992d62eec1e08cc680c7433c03188d101322302031c19b032a018a4fbc12b09aa03e226cc4d309b20d0a379c0290de527d617089d384f2085a4e7c3bf22751ede206901888ef0f0440c84170f6d0d96309847706c9078e0f0827303c50ffe1ff885f0a2611aa4e6c5230a5212ba06dc27f01b506be6fc844b1bed06ae0d581af0db9) (ReplayFast.packedGroup 6 0xf044b542cf8bca23741b9898f03ca2084792878f1052084c71540e3827e062403680dd01c2295c03585fd0d660b3c3a980c1082a3504366837310421e3c3f08001001a1d3c41480731bde02e40c0863901c602c409585a70a96116c1a147e186e6207c7f98775018235048028aad224237bc7708ec314d607bc3e5c1c9012f025c01b46cd8bce101c20b840107a63672167c13f031201b40708a570bf603041678d5f102a1fa43d486af1f2215843c080e3080e386c4148dbf001a05a44fb8151030a0bda167ca57027e0374070806b00da0304167800d082a18ac0f887ef102918ae0708d15082e260220ac3bf12d50b3e0708a57027e0374035806d018217bc2fe85fb155a44841f2818b059e25ec6a342cf8d6607c41e288150cc613a44ee87e50fd210542848775134212ec01c86cd1096278c3e582cf02410f4e006912d066305a44bf418980da03740708a57027e01ac2f785fd0bea17ec2f38e811d3e393c1e98d95082e198c69a801b000e07f41c09001066206242da85ab0b8e172c22083fc87a70374070800d224225ec730406d81ba038452b813f00d617bc2fe85fb0bce08ac0368e811d3e393c1168d95001a1e6c40e8225224234d4746824d1cc207c4316862a80db04fc11580e114ae17f42fa83d300da1a4e31985a38d5e3bda1e9c22b01ba038452b813f00d608b409f80e114ae17d40368633074f1abc6e8406d801a05a40bb89f705ee155c0c2815080d717bc2fe85f50d661d047788fcd1d4203042d1822b00d600340bb881d200a101c7d28e2d08aa29aa035c22b0d661d042fa85ef1f9a35cc1e285fd1de207c42fd85e71b961854112806b06e6207c3f587750d26255c79386231c5901ae115840700da01ac20084030fc205340a583d3116e0f941d3893f0239168e0608d73078a07c42f3881511ba1f942038ffd0eea100401b80390886047c1ce86391f4a38b440e80bb1b9504fe52b85f501c204fc7dc85ef1f9a17f477886b30e82168c4bd8f27004e44b46e5840d0ade3e941df89808b47295c2fa80e1027e0374750822b008a1abc7ec413f94ae17bc2fe85fb0bce038406e880b1db63e247408f85027e08ac1168dbf001a1e6c0b48225200a168c042413f81ba0384740897b1e26009c8968dbf082204fc3f489978516069a09fc7a9107a01d41fa83f702b2110c2989103027e265684f8e1a9017295c2f785fd01c2037440584070816105c74c8fb71dce37140068177224208ac78f897b851e254a405ca570bfa038406e880b12d60dcc40f88250eea41644bd80290ade3b9c8968dc5045a260614587b492f717bc2fe8ee11d1a3e8c47881f1006e205405c822b045a37044bcc00d02d202124b5c5ef0bca0eec1928fa3078a23c60608d648da703e436980f69017295c2f780e110160f041df80c11ae1202e52b85fd112a038406e8e991dce1abc1458fbf10161ed244ac3730dfb208441d8a3281c718e488180e3200915be2f2889484fb09f42594483890623c2234c5a7000215bc1c6848908d212bc2a182fe860f0c1c19382f4831f190c37e416f831e05ba01fc497007e0362288c01d0a21256e2d3846c928b131425849138d5a1ac473e48f78d461ac46ab48d5948606d2468c30905e20c0a465c2f506520152462c021225912b627f84ac918313e425948bd860e0ca418148b3845a10442bcc68f0af121ae07080df1ce1195e34788eb0cae1e5c435487d81c2037c73c48678d1e14fa24cc235093206e2411ce130ca21abc71783791c811f8e323856105e61d222e2c4cb0b89036e24680da8fab0d5c1a5826104411ebe0c081148cd719ac0f581f11e111e9e6a583bf1a991c4638887a587860f1479c478583da354a3bcc8671e251d7e14581a48e87208c0d34721937e0622389c0df1c8d1bf62a484028df3162407f458b8b160a9a017c015099a00ba365cfc50a021a9c7e1466d804e0af4280900d089d050e2d381428ccf183409f8a1f0b4e0d0a326c5a70b0212fc232834306a621f231cc0210302045a21fc3c1089a10fa31ac4b509c2273a1b8c60500521d547fb84ff05ca0f5c2d38627143e151c1a14051857a1414028413b85d61c82028c609027600ac1b8800300a218d4447862f0e0918d6295870483fb049c08b41fb83f607f41814627895e189c259462586aa0b642c6461981c239b22f0c643120100be01784ae8bbb41b40e4435b83de2582017c02f06b5175e01788ca89b300bc26c45cf805e25ea286c02f0a191716017898086cf00bc1b345b9805e265a2cfc02f134d07e601781f88b3700bc3f14511805e1442232c02f08c9159601785b886f300bc1bc42f7805e0bda26bc02f09ad158e0178a4e82ff00bc0bf4527805e256a25cc02f0ef1127e0178618893300bc3c242e3805e0b8a21ac02f0f5d0b2e01782ca86c300bc3d24249805e092214cc02f0531087e017821e807b00bc01e42e5805e0b921acc02f06c10bfe01782fe86a700bc1a94351805e43b21a3c02f068d0d0e0178342860700bc1814349896e406213ec029005e17941dc85a7143e12bc21a8348843b179401382bd03c21c1431282e10d96149c32f41f7883e10020d9c4270bee000420990c7071d066e01784270bee0e2c1e883cf079a09ac0ec83430b0a19c433c827d0e25066627d85530965065e3af8828832b17ec46b418d8c7a)) (q (ReplayFast.packedGroup 6 0x41984035810a038401a819d0df100d604280e1006a1a943a04035810a038437c808500d603843f085f1010a01ac070801501822ab48909005070a0a141498fcf1c5e3e9c6ba8f290c760f0c01a8953017608ac07f8dcc870b005489080c1010a01ac2f380e10a8e08ac11680ff070a34543c186be8a8f021407085470d4a1cda2a3c97b01c2021403586a51e51025e3ba8ffd0786025c1ce454180d6105607084098d4a3eea042c06b010a422c450408580d6021425784cd11410216042855f056614041fbc6ab0d5e3f2a159c55d056612ca042c08507ee22dc204806b0bee005484584cd200a14c425784e10ed61a9471c4409916e17dc042806b01c21a947ea43f780d60fdc204827d0ea510263f783f7810a03842fb83f7067a3e921fbc5f700d609f43528fac810b102445b8415010a1fa441e801507ee2ab4035840f81c21a947d343f7802a01ac13e908b099a14c42a98547095e0fdc278840708220d0c1c684970d4a25cc6e14409916e01ac0708409081e0054802850b8d4a38ba207c6af0d56005484584cd200a157c2278e428813105404287e9107a1f947fe844d07f214c43b48415010a1fa441e844d07ea102420783f90fca3ff403580e101ba1dfc1ce86af0d4a164c285854119da33a442947698ed212ca45bc06b0fde228635586a50f1e268c7cc480b8042060429a421d8a02087422747ef80d61e3607087e0882b01ac07084150f1a1f863528f8c8f1b1054035878d0a0228243c7c6af0d4a3e6a3c6c41500d61a943558f988ea71a947c14739a00a03c4881441581c2105437cc6a50ea510562ff806b099a113c525427d89fe09f2042c28b0c920fb403581a7034a08ac116808508291b4e1298302810b17c40ce86d3001a1e6c0b48177200a0214046849306ae0d7421b82a70df11b4e2f885e7044e0894060832905d6344c0f58da301e6094c86c4415833a192403580e10c02005407f8415099a113c35586938d4a376a20ac73903da0e168908da481ff0054802879b02d205dc046838506ae0d7415380fe822710cc0bb40e38a8e252a036c4cd12a901ae036806b0a02044c07185fb020a157c09cc6af0d563e72089c0e300da01ac2fd80dd0a021aac74340e38d261054036806b09c20374071811308161d3c27f85010311044e0718693082a01b403584e101ba13fc28086d3022604e40c4c6ab1d29044e036806b0a0213fc07186930bde17f42fd80dd0312392c74a8d91001a000c060912102260f94698818b1cbe07c41e282ad13890626035806d01c61a4c20a84e10bfa03741df86af073e209c80a8375096a0e0c72c8189018234ea369c06d00d613fc0718693082a13842fe80dd1d16393409c81891b261e6c69940e38d261054036806b09c20acc369878d077e04e41cf8827202a0dd425a89550d5e038c6e3478d8da601ac03682b30d56140427f8fa08da71a4c20a806d00d6138420586af0d561d3c28084ff0da51d3e1df89750f151b4e7da86cd899e2552349c06d00d617bc06e86930a021aac75646cb94ba03e2349c06d099e01b403585ef12aa1abc35585011fc5105603685ef0bea037420a8ea9099e2554315c6af1fc11056036806b09fe01ac03685f501ba105428086ab1d65105603685fb0bea133c4aa84150d5e3e5a20dc3c311e5105603685f5099e255420a86af1f5d1056036895500d60acc2fa86cb077e01ac270839f104e40543c5840d0d5e17d40718dd88567179c2ae85cf096101b603584e10bde17f42fa86b301c2037403687411de23f3475080e31b9610547d283bf073e209c3ce903d202a1e2c0608d7303e20aca20ac06d0bea038403585050d563f5a09cc3bf12ea1c72057c52301f101b606e80e100d602bc09c806d09c217f420a8e4f1b2a106c69a8189103a3a3220dc0dd01c202bc20a879b1b29105606e80e100d602bc09c806d0d66038c3a784150182345220ac4e101c206246e085050d56373a0c4c3c503e218b420d41398bf63a040718dbe815f01b42f785fd0bf6038403280af02723b6c010801b0052009c1168e1b1abe3e041f2818b017607c41e188cd136609ec06a4139882e000400d8029004e04e46a083c50fc104e620b822d0cc6359409c8d46815f01b42fe85fb01c203740578e811c9e105c11686630f1a34d2057c06d0bfa17ec07081891db602bc0608d5e815f0384057840708223e1435787811f2102be11688150fd21ea441480731c3602e40c080af049a24b42e68f12831301942fe85f501c203040c48415045a1a4a20ac41700ca01b403584e10bfa179c2f280e1082a35041e28373103e20847fe878f073e20a477089011bdd105607086630c560efc6b28505059f1aac6bb4189882e019403685fd01c2062416784171dce350403c83c5104222843c7883b017601d41fb8def02b214c488142cf8bca03843318d6b0c560efc6b287ad10ee04f20c4c0e1045608b402285a280db03042f780e10bfa3bbc359806b01ba3a7c0718735045a17ec7c48d7100da0b3c1e08fa30a0a1aac7e8413fa07220a2071c00d225a05a408486d280db17bc2fd8f890d66179c203840b082e1b347db406b8bde17ec35985e701c2037452b813f00d601b40c480e31f1203046b88415059e101c20b86cd88020f4c39a42cf8bde17f477785fb1f121acc4c78f25004e44b41678734882b) (q (ReplayFast.packedGroup 6 0x2f207cc0dd00d600d413e830e813309f401a806b01ba0c3c21f809901f213ec270803500d60374085801b024e0b64264852703ca0f840e3c75f0fca3fcc14781ca821700d403580dd038e042c02f83c103d61c9c2b7828508a510fe07c850100d6292a04cc0f90a02138404c85ed04fa017c01a80dd000e003421f8e531c9634a423b8d88887f09f401a80dd038e10fc7488d311b223a540f5822d0c030ab4548443f80be00d403580dd0d4a34e475b82ad0e4d071e01a806b01ba0f8207cc0990bda09f402f803500d6037407c8007001a10fc0e38e671cca34ac72f8d8b052618ca21fc03501ba180207cc4af098612cc2c08099006a037407c843f0c031a943b0443f806a01ac06e81c707c31a9473341c7851612bc25a827d00be00d403580dd038e0c3e3528e92838f0bf4085c6a51a7103e600d812703fa16ac390834301a60f7c02d409984fa017c1b5803500d603747558e511cc63a3c14980f9096612bc2c084b509860bf469b801b000e049c0fe80590b561c840f2834301a6026207cc27d01ba00d4747806b1d560a4c02f836b09c213c42808ead055a1c9c69b801b000e049c02c81e50da5017e01a806b0bca038406e805f061e17c42ff8eab1ca23a7c1498015099a12bc22782d91d5a34dc07c8e6303d6071a07cc027021603f407c8963087d0c3e01a806b01ba1a94742405f806a037402f86a50e55017e06e80350c021a943b2405980be016424b83e085b3049c003801b096212bc07e80f909f60c3c2c382a705b2149a300c19d01ba038403580350c22192430086a51d46133422787358d563ada21fc30f054d0cc600a9120838f0ab4369407b896612bc29884b5203500d6060803500d601ec0e382b30d4a35b201ac331038e10fc270807b056600d403583c1073e209c80a8375096a255421e443f80f6071c159806b141210f635786a51f9101ee0e383310d5601ec280844f141212cc25a853110160304357803500d610f421f86938d4a390221ec06b0d4a360203dc06b0e8600d403d840d038e01ac1d2869280f71cd4198807b038e00d403587431412255427084b50e9e0ddc40f8ffd0efe10f203dc1c700d60604802875100f61d0a3a8c1c700d603c44aa87438d5e1a947f347358662071c01a806b081618d435786ab0d4a3f9c50489550abe138442b87391c7d0cc60e3827d00d61cd214cc2990662000a39ac6af0d561a947d989a31f6118d62808635089d1b4e85781a48c6b102c2c9c4b5096614c480c456f905a1fac1cf854189c228341ba4447941218d44aa43319412157c179810f02ad0a664aa855f05e603c40aa41e1878222520e3c28b01c200d42b78331038e111c2a08029072a17940f087e50fd23fcc3bb82990e6a07ac3fc86d30bda164c1e289b911ea093430e82a9055a015438487fd1b9d0a6607080350ade0cc422381c70a82067403585e70532096412987430ea20c0c12087538d4a37323a8c36b00a203cc30082451b9a1a7c6e7474380d6011437041e18bce17940d281a703ca07ac11581e10e691b4e8968dca8b2744b46e445418052179420687530a821eb43f445418bce17940d281a703ca07ac115822d0a8207860f082b10b17089c11282ef05d61b4a2a0cf250bda3c9a223c06b01c203041c2c6a51ae9026604c805a838f071c2a04331838e01ac07084090ade067401a806b01c2111c1988385018203fc6b28753080e10342c58dc0866300d419884e9889629aa198c035077e15bc03580e1080e10342c98291052637340c88177096a0cc411581f109d1164e01a840d080e0efc035856f01c21a946e6858b833a1e6c8968177004208ac2c584b50e85111e2b7819d006a01ac07085930816103443087510bda3f3c6e482930f3644b401080270b1612d422347518ade00d403580e11faa372c14987508b2715bc01a806b01c20a2c35286e10f9a0114198822b0b251d6e1e081eb18d51d460ce879b225a35cc01080270b163c9c25a82fc8adf071c01a806b01c215bc3a887830042006c07f88490d4a3eec3ad8e2f0f0f102c55847838ade03843c190611dc11e0e01a81c70ea201ac07086a51f761d6c225840b14d51d4607087508adf071c01a806b01c21aac3528fbb0eb63f6c20585050add1da60148505057a046c09a87048e6b3c6c40e8da48c670f0420b87688b270f043da41c78b2601ac07081c70d4a3f3a0e3c6330f0617b42c9803506d601ac2f380e10e6a11040e387508e6b01ac3c086e08c67152c2f38403080a110c21684070bda1cd401a806b01c21b3c19880c10d4218cc6bc478380d6179c50585610dc1111e6b882fd1e49071e060819d06d644b400681690042162c25a844709be1764095836f01ee101c14884f706ee0a9c412835d20b2071c046458b82d200340c884f70b151cd62c980e10e6a1d4635287508e6b0a2c2c9803500d6038435586a50dc23f3c3e68fdb0f022ab400685ed067e101c39a8fd507761da611687b48b27164c145803500d6038435286e106621e042038753878a07c4635459380d6164c07086a51de51d0636887810886101c5354737880e1e020e2c82d0fd60e740e283728c7715843c340ff877e03fa2c9c547033a00d403580e1002644848028849051e1a9441183bf1e5211543c84547805241821c2cee105263e9a198c0c11ae903fe1e28d64810b) (ReplayFast.packedGroup 6 0x1aac3a143ab8d620eaa1e8c5f107a105fe0bf800283fb006c0fe41458bee0512446c5a71311080e004820283ff008c0ff400f801e22c2348c5ef11c90c2e2c2830a8b6f181c34843398b6e0ce2445c7170bde1b5418888e48b5f1c142d7870090f3094c14a48698c8e29a21bfc22d111109d613a837f04c11a6619a832f022918c634c863090c7176415d850690c31b1419b40af8a3a02ba3fbc4b7139d1fc63ab86d68fc309940d1461f81ce053a19bc33706521d12186c5af117502d63ab87e10bea1b5416e80b5061a18f411c830305e21d144708337007912462c185a5068502d631e85f50bd617d43ab86d50c7a19cc30f80b5092218f416645498b4e152422c83428fbf24d43fb82308ddb00a450f4485867e181401482bd090a18bc3f845b9804a18243ef426b8c86156c1fe41f78bee109c209826b036711f443a848909b1066e376863f036607dc0ec826b0826066c2c085b885c717e44c982e300a92176152904490a70efc47541f9804e07e23f8c5050c121c12344c455075a09443f8887f0d11212e25187b882e705cc321855b080e10142218a6a909340e480a807506ee05644de4833845a20ca163c2c709762694425482381c2350208bc721022d204676380e11db519762c7865d08d5202e6d48da51b561b346c547fb90723ff41d043cd88ba00941e683b28fdf107c1a147e18bea2472369c1ed0da505e600082bd02f1193631e896681db0ebc28286090ec2113c13e8ff70c9a03b20fbc45903ed12ae15281b1090e27d436d43c78be200ba0a5c169078d03ee255814b01f51f762fd802e8f9b179436d4541877e13b62a0885c8723116c20040ed805224bc4478a1f0eaa0dc47fb80ed09da150c2dc43878bf6132c1c583870721143628684b28f8706043dac12713511e4644d8376810b02142004783804240ea052c48d0149073e30185ef039d1d9622a89428b5716ac51e476180021d7e30484fd077312cc257817b8772287c2d38581125e0d0a066c0cd0fba05ea090c2c302410a5632082948ea308d43e1830284e709cc1ae834f0c8a127a281c60311c5095e281845f0765077612b81dc8e6b11341ce447780aa247c13b8a7e87a321a444583d10b5a11da395c4b1095e150c27783428b6316c445a40a5814a1202393c451081a0fd22cbc2d1024618542ed803c8a5f004c42181bf038209e4181448780261fea1e5c27f01a90eae35586a51fb50e4e16f821686370f0c1d58814861f011448381b485131034408406b81ba038401a806b1d0200543088289061e0e4423e848f06363a641c99061003600a41f4439388fa101c00a839107760f3c7468ab120c200846f2431b891e005421284290d9604ac0938aad07d10c3e06e80e100d63a0426e80f885130374070806b1d0214bc18780e101ba121c746831b0c220eec14485cb0b920fa400d81fd02e2061c6f284550e190a2606e80e11c9e121c1c9830f06360a241e5439387760374070803500d63a0400a8611023e04ac09383e91a6a123c2cb839305261c9a144c0dd01c2393c0358e81002a0a2415e8e6103da26e43f6903d034a0a4414980fd0e4f1374751428981ba038472786110702046c08c8d350042009c4d781f1147a39840c5832b0d7e0a244da430f81c2037472784871d1a0c6c0358e81002a138439383bb073e20bc83789b9061d1c9e07080dd00d63a04297c1b701f1121e07080dd005201ac20c8e8088ef00541c78391090e136218dc0dd01c201ac7408015063640146f2431b81c203740358e81002a0944187d1211cc101ae06e80e1061e3a3403580210036009c6f28d351cc20c6c14788f486371fcc416894680d701ac32380e101ba0c3c74683bf0a5e110c1ce8827105e40f4837831b1cc218cc393431b81c203741878e8d0a5e110c5358407077e0e744138477006a235c752831b0e4f4184727431b9d1a0c6c0f891251a690c6e3b9903d077e18740d1862d0e1608ac18d8ea08a5f038406e830f1d1a00d4297878b103e20947f9905920c2393c3198e6111ae0f2a319c0bd063307b418c452f90f201aa23bc0e101ba1abc753430f81ba0384014806b0c8e000c89680070026365469a8e4f03e20c3c04c431b816a3a8a187c1f1078a1dd47f98957006e379405c84610a5e02cc18d8e6081331f943af406b81c2037474c80991d1a0c3c03583ca864b00a423b8324861f03740708e9901323a34014840d061d11de0fe811702560faa1e5c6ab1d49026607080dd01323a842748407081a365435786a51d4e1d74751409981ba038420586ab1d4a01ac2748e8c80d70cfc44683ae80bf0f2c447403581ba00d4070805f00d603e202fc03501ba01ac23b805f0d4a3a6a02fc09900be00d403580dd0c6a0f8223bc03500d6037435786a507c23ae4229c5010d71042e15489148133037403580350bce179404c8a9f0d4a3ac206dc1d101b602da04cc0990216087401a806b087f03741f0c6a50e690c3e8968d948133026408542d9818234d215cc01b10c5042e070803500d6037407cc6a51d45026604c80dd006a01ac3528e54813301ac02f809901ba00d407c83bf0ade1fa4436810b095e0b64270839f104e40541ba830f03da0ae418cc28503490c3e733831d1a55042e02f80f901ba01ac01a83bf0ade1fcc25a810b07c1016600d8007024e0162085c319050a)))) (q (q (ReplayFast.packedGroup 6 0x26b250dc98900fa02f24ffc53109c2408a3d6c40d0f5902f605e89ff142b3aec3578e7a942700d44ce4a038bda0f9a4ffc0bd10f527f64c38e5293eb0b1c01c49e7881a1e2a43dc6ab10f5278e6f18d31200636424d9ce9f00d639ca4d6c3e11cf5254e01a8e76817b131c4d989531d2a395c7348e8713c63ab405e8319935a3a9205ec1ed1cf6279c759840b0c5a1e2c3f68825017a416418c49e7877e0d8c75b89e58ade0a4c3f48fee93c739ec4ac83e092a726cc4da86a912a52696203840d0eba36324a9c9530d5639b24a9c4c7134a254c32290b1139e27044e189dd877e15bc1bd49cf8d5639ba4e2c0351cdd270e01a8e7492a7394472583bf12a6394c2058a8892a70d8c4a949c18d5639ca4d9c9b3137f1aa44d649bd81c239d24d9c9b3135e3a924dac6ab1cb526ce85886ab04fa39ca4d7c27d216126b60708e7a934f269485880351cf526964ac8988934700d473649a19cb600d485849898d561a7c73c49598c8a239a3c9c0e11ced16be08a8793023511fe30587010b5e11fc02948e38c162622435c60b133d015e15281b700ae1fde00b88e28bbb115412885dc87a300a41e8473f89ca1fda263c86b098d0876305844f057a087425987070bd616a62d4873e898f3a644ac84c714ae3a6a39fc73f14b5263e2f9807e83f3004c0fc498d806a17aa4c4c1e5133d2606020815f0e7e140a40dc53310360992263c6a51ce10f7e26383de92b33a644ac85011d390f7e1ef834292b31aac738494992b223d235bc0c9129203a230ec6b70c390ee627f802907711d9e14d876692f70f1417449298742112c49449758c060da23b2c2510ec925ce01a8e468a271514289496b877e1e1a4b4c6af1c8d259e270892492a71a7c72a489b89e20d0a3ffc7ff1e0d173e25885cf09651db61e1907d01d116ce32685b311351bfe37f876d0e0d13462fd84d120ad1b9e373809a8cf3351c6b881ed1a8102960528a2e8cef141408e42778cf209dc33b48c986ae0982395c72b0a9e12c213bc5ed04ed0bfe2fd84cb124a0bfc1c5484d802a213426682ff07190d46244835088b7116c464494789fe21321dac001080217a41da49458be20e3a1d8c5cb076113162a1894487fb1314215834307fa12ca426c4cd095d1f6e00b817e8c271f34309835505ba21323e6c7cd128e1b52077c02101dd120601283b288d7124c24042e98d1e0ba2188c13308d60c443ed4947862211aa469c0270036062a174c0e911a6186a12bc64311f60ba412b493f9fae1a3c7e84933948623823f7c60511cd109621287ee8b5b28bc0b28459085510c6302836887fb16942d683fc87b70e2c244840086db10c41ed800b06d9247e47d85830099095e014846104ae107c1d984f5068524562fb802e86b30d0c1ac898c8b27113c28085928ff71fec5194523907e148a1ecc60d095e0f6425948e58aba0d9a45ec1eb11c922de0b6830490b71ac445b47df81ba39821f5c41707d514ee01a8ecc87d714ec1b943b18b9216941f583b08857153c3ef4421885610841a1480981c239e230dc1ef0c351ff676380dd1c911da606f870981c2391a193c0dd1c8908be011841884430cbc193834f069608bc11046f3877e07122bec6910afa24d2019c03303451b5e3ac86d687330c4c04188d50731184613e84ff0eaa42c417386268b03095412e803d117a089a058c5ad016104d601a8db7006a04d42f285e7153e366a1ecc02b0b0104d601a89330bea04d46dc4323896a032209ac709126624541ec80350de617dc6d6832303e217dc6d680c9103e3fcc2fa86110ed204d44f28da0864712d425b83231b651c2649985f70bea24541ec80351b761c2413e8db28e1336b46dc84b70d861bce0ed8d108157049c05546c383e225821ecc91507b21bca132c84b04ca216a1ecc035127e36e448f83d90ffa1b0c01a8db3077e1794404881f1ffa1ddc6dd899f057a079430e870913321c1248fc0351b5d0f6601a8daf0de61ff401a893f077e36e46d984b707b11ff601a893f1b721ff448f80351b75247e49985ed0de60dac01a89150e1636bc1df856f10da18740f281f1123e3442299c1f1078614cc42d47fd843a1b0e48a80351b4200d4379893f03da36e46d783bf0ffa1f9440f81a510120dd46d986c30a6615023fecff303921ddc7fe83bf073a1a0430d46f38de600d46d646f3806a17dc6db41358de604d43fe4943896a44ea49fc5f5126700d46db480f9ffe102c40740418966180c020492f81c23722490c4e10a621daa48fc41d00b1245601a8914923b0f043fa49159b6e17b46da490782e21ed2479c7e90fe60e223a3c00d124119be01a87468a4720944c344918a46124205bc021016d0c5618a866f1485239620b822d032e27a238ac3c50e29238e26e80fc919b282c201842b068523262318342876f0f3c1db48bb85be25a245bc6a30d5a3df2458d059126522860f783ac91070d741aa824b062d1f7e2a183428667102c7ff8373096a0eec3ef40418e2e140c38283330081165612885948ccf0af444145818b0224bc33346378e2e17bc30182150c6e12541f1484b83e2069206dc02101b51da630587688f4f0efc42542c78a2a0b1a3a8c23b0ea112661ae84988f4b1e943d3489b8c7a2322431c5cb10c5199e0158666912b157484541218a1e04820eec02303b9095e01482568e87) (ReplayFast.packedGroup 6 0x1ac6d943878f4207b44f480dd1eca26ec79e81db12ae354218cc13100d63d2a100c0dd1e9506260628319040226cc0c486a90d6217120c4c4c7063203141c389b303121ac42258395101239d44e5847d1cd9186e41689ec870f08041c386b1137e1824737460f9c96182472b4387818a08047468609018a0e1a2e2ce5b0c1639ea27ec4dd01690fc61dd88fc8313391c062831902f90316100818907e2182c48181890ade08041f8860910fa131c27e891306320ec406283e687e324d40c4c4c70402244c0cf81890bca0fc42638201033e0c6444989130312179430786e5136a39b426585c50bca000c492800b09c2206c696460f934e17944c441898312182c3048e5f077e112c2748289080e102c6c58e650eba399c3528e5a8313062437283bf089613a41448407081626843558d970eba3aca0cfc4c704020c6444989130c1e182430d85e513821a940cf85e5005e1a244e1419f901e067c73f461b8762203c15b861b1d21272e1d88e6e8c1f080418c860e938700bc74182b71d09268620589a08c1f070c30786e5134b13fc52b49a1934a39da489c4c704020c644898e8f1cea1a944cf8eaa922718244d08eac912717944898e511c8e270c72583bf08960e74415883b104e405472386a51caa224c4fe49c38c121aac72b43f18c160fc24e0c02f1cd926d6355802f1d0d269e2f2860d07e1062623f860d031239ba489c02f1c91224e05a84b511250e8625f8358863308041d086030632180c48943f1805e39721d0c2010742180c49a43e184a220121d0c2010bca269c01786050c063a542638e871cf60f84225810514ae133c29884e1016a0e84759882b10760fc24d3c2010bca00bc4d349ad924a27fc09249a7898e080430289cf0d5639b422586ab071234b400d8003000a363420689a38f12283c3fd499f820a27fc52b4989805e39fa494c82d107a272a489c9bf13811bbe37886ef125111fe4da8e6887130f0440642b7899e02d2100c2b704020e2215bc9a3056d0e26489838880fb01f415b8201057a08744c4847f0dc12626100807d056e08744898e7290f7113423e42b7856e080443d86af1d7521ee100887a9177005480246958222061c34a48859176086215bc885040301f44c48937006a267c100864501ca203c2638809109639ca0bec0e102f9084e109870f04b60ac415b849e933f01f433b89898c8a080407286e488ff1c5c23f447d8bf613740db847d07762aba425c4cd095e27fc845467780a60af401383af0cee16d452446e5931226b2100c2010c321b9448982008dcb269c10084c70dca038473b840b094e1fea372c07d0dca191412f8369133e009c15e884b00a5269e10086e500fa03840288e6e843f1904011825b0e1e015435a8221043d212e0f185af1176049c10c46e5937e080642589a71d0201f44d98389098e39cc32281ff1bca284c74683691d42102c4eb8837202a1b9469a8201133d269e42589a3843a01f2406c7b9073a12d441584b1107620324b4cffd0cc9254e2708856843b140410e484b92d226cc4258953142901262e6825b042609fc024800292e7009c320825b119e1ad410f495390f6212e4b4807d098e254c7438ead1cf6212c75989af1d2a25ac6f386232161212e31e898c8c3b07c43f4886d0c3a212a4a5c5451295254e4b4807d098e25cc8588623135e268c4a989a10d56377c4b58e6e93431aac73a497386c626224b4c9a7126b21ec50a45d3889619921c3c9c11d4903162e9838680fb01f406289039cd61abc72d40c5934201f603e8809018a17ec2f5807d0c8a244a26bc68f1ced02f626b86d480fb031405e8e73071201f407c40bd818a10e405e45d38b8a418a1c3c5fb070e04942e989248a7b112c29e88ea8ba713e427783e90ba615a20bdc15f0ace1374445865d126903160bd80c5122513ce38b83af0a0a13ca0bdc0c502f60f9a344c1ed0d1e112c45986891b1e37848018d2f078614f434243e79d121abc736417b818a0e2426380c502f602f431a83e68c373a3c0f6840b0d1e22cc2ca89e3078a01e4481861a8adf25a42b78eb892d31a843528e7c8c4f34ec3578d2c89fb25a472c43e79d6a1abc73b417b818a280c0bd8388876307b41d8417b818a02f448783e702f625cc27e86a10adf1abc73c44fd9d7239f474b856f1d5d0ec61df844b073a0b143f0417d80d63a7a0bdc4fd02fa189c257817b14b6007c1d8487d9d2e1abc7374793899e113a1c4cea70d5e39ca062c0c50c320314263887d13860e244de879308161ac42748e6e86eb128c1ba4389938621f40628709098e19144de81ed0d6239dc1c484a31ffd0e2640f88251fe641644f48d8d10aa0e2469649c3818a0d8c4044981801a409243ec0c512b221f2404c6a3101121f6351887c90e71d8c49440c590e626cc85889a3098e02f44398981077242c4062863512a503168588363098e03144e1456f877e2792062c1ed101e0efc225856f058a03124c0ce491ca22604729840b143613a47254a1b89fa01ea4c0c63d12e617aa439c95910e63a8c3528e7290e702f41b490b112a6268c31a84c6901f3a4c3528e6e8e9b207c43983328afb102c2be84b5101e443c3a6829112c9178e280898109650e2e3eb85e2817b02f41c58a148acf1374871438b817a21ea1c3c4cb070e24941c585a50acd02f605e8a1b00fa)) (q (ReplayFast.packedGroup 6 0x9ae7b183c30af1095e06e80df010600440a28f69089a0944107883907f21bbc0a081d6841f09442268ffd1fe61f5c3bf820f1fd9076630185c083670dec7ac41a988aa09441c5418b8c120d8a041c0df01062074100416d8d4636e2041c0df01060cf41004153838607ac33c414581ba3d5a041c08301be28d2041c08301ba037c706814501ba037c0ed85c4828b037406f8db301ba037c0088e0d01ba037c7ab84311ec607b407cc72721320eb2056c377202e1c9a04bc9570dd61cb2045c22d082e2372041c0df040100461bc808b0022190c0e180f906a63bc40568083080a393c2ec8097028a3b840a98eef059a1a3c8018d4103160f0c0f789e107ca1a942688ef282a7190c35286ab1de6057c77a41458022022c05680831c9e025c321890111bd02b6008808b01f2070c0b680ac81f3022c0088315015b244c727408b81f2020c1bc80f9118a022c00880f902a63a0405686431b2a06a474f88b110de417474f82571d1a34d41e181450d0a3a820d4c6430be201fc75281a903d6285c3f6903d03ee0dfc750415381f2022c008815303663a320a9c643071e054a0d9c0ad01f2022c32188bd02f902b607c80ad010715843c086d101060c520d4d05d1a69054e00c8d3481f30de407c808b0022070c0a9816d1bc9054e008808b01f2070c0b681a90c86054c740831902f9054e1a98ea10c8606cc0a98e8c8367190c42a8d3504a225ec35f8e9f05261fbc75141a9838605b473940f9862a022c07c8011015a0de43218d951d0200d40be807f1d4a07dc1568ea1045a2a4441881eb1a6903e618a80f9011600441bc864302a70e3c16c40ad8116004405640f9862a004404581a90c860de47468d951bca054c7508251045a24b474f87ef01f1054e0a9864306f23a3422f81d9036623320ecc54903670f5c0be415382a63a3401483610c0a05f20d4c08b002239cc737818f8ab63fda0a9c6b904d613c427d8420815b0de4739408385e606d402280ad0106054a0b6c5610c860bcc0da87c90c520982008c397002202263c0863b01060112008c1d90e120e5c0ec86430bc210a40088a690806063c221855505961864202905d0366134c81d85f1071a25fc05183bb0a5a05b4044839d090608ac4138291207a22240d48d368c33038432183970bc2030418c81d9059629a42218d2d11e6186c73a42cb8c8610a4201855514d20b2c4e281b28bc307641cb85e10c86038433845e181c2207473744138d9e34f21cbc31503b21c2420988bb072d104e18a85e1072e076430c86430032038420945e183b20e5c39e8643114623ec20380e11cda006473a85e11a591cf632188bd11450e5e18a839701c207646c64397862a1cf4070839703b2190c6ef883103ee00546968e7703d602ec11688f30f421ea401b882907760f0c20389451ce91cf6070839703b2190c18a86719cda0304209c38f1a590e5e0708315072e076419e8e6e872f03840ec80c1072e0c54736439783b20e5c18ac781036a011418a87e2872f377c7378d2d1b1a00a40f580bb075a09443f983970f42110c48183610c0a39d20ecc49d12250516321842703b2104c1c88443059a1db40a2824d0e7a08a214ac175060612e414a448b884e104c0ec873d091619c248fc7eb0e59240630489009227037404b490788aa09444ae870d0552241a2b2c8e1044e09c4130834b12650b2e165856491d31824474490383de1c5204bc08b012d07161e081c4917b181448048939daa057c769409781be3b32045c097118a022a202c64311261004202855505ed224e231845b05ee063a045c0dd01be025c045864306f2224c7b1869b1e7a29a4221837b018220b44f68d5091270de432183191e7a0e3c2bc487d905a23ca40dc0c11a4920260608d528f971a8c7a146898d1236d204bc0971176037c04b808b0c860de406e87cb00320e3c6a846f39ab2057c6ab46899b76057c6dc43f18de61fa204bc08b0d12206c1f880dd01be0de47b180c11c1a20240f68d510fca02ec1e1809721fd0fc61f8881b81ba037c1bc8db287e30fc406e80df06f238321f8c5f101ba037c1bc80c103ee20246a88f650fca1fa40f580bb045a1dd43d4803707e220a2404c1f701823d941bf8d508d131a243e5c0dd01be0de479e475d8ab6422a372c0dd1c0d1a2604580c101be190c1c78379079f03746a8438f878207144794383899e0e0a1c3c1eb0cca0f043e5408b81be022a165c01108520f3c269838c84eb09d411242578c8601342aa891f08c223ec012825705960eca1a9c64302c610bc53f899300aa091439e8276863300442148a69080617c41a9838e82df1aa43588f5281170c641bc83870c0a190c045816f11f6100422180dd1ec636cc70681ed04a20e5c05d8579818235420b7c0dd02dd158e22f8555212505be2038f631b6607b40b78f65084e3cf4203864303b61a220b7c22d0af1022e30286430bca158c2b285d10dca23ec20080dd088604c47b18e0d03da09441cb892d017208ac045816d02dd1b9606e84071ec63cf442a86899aa2178639687eb06f50e1e1bc820086330c641bc82010bc20e1c06e8e0d1b6609440ed8d5103d602ec1cb844300520d822e2cdb31eca3cf445e8d50870f0f5c2b2431986f20e1c18c8fa2870f178409883871c5601ac7064387903a094409889db13721fcc3f6903d070e) (q (ReplayFast.packedGroup 6 0x11340d0828d05e60a6420c8831009e234c0a989d083430044036844d036a011414c830f049a08ac0e6895d10621fb41dd8153207a06dc0d08fce80db01b415541d7868e00140a08011003e06242f880e103ae21041e381b5008a20c4126822b11fe35da0ebc5f10702094422682ad0be207344ae81d70fe60eec0b8883d05e6055c29888fd07e50e0601781b5008a20c4126822b11fe35aa1a3c0050022007c0c4834701ee0a64187833d1f450d1e00281410022007c0c485f10d621aac1a3860521610d1e2f88645053201fc7d442ab861e3eda04ec75712c9001604e80050555033607080cc8557004400f818901ee03360da804505320934115892d1c5500f62af8ff6800b033404e81410022007c0c480050532038470d40058022007c0c480f7007a06d40228299115e09341158e2d11fe102c690800502d241d409384b502960a44887403d836a011414c824d045623fc01e8d20823713843fd40f781c20502066c09d0282004400f818905320384711409d8022007c0c480f70282027406682f3036a0a64070824d001a25b40b88aad132a0a3c0eb40cd8c8a0bcc0da8045012a18a414c822b049a00343e7896d0a9a0cd418181290296177c47f82d1053e357426f851d07010276008801f031203dc0a0809d019a038432282f3115e0c3c04a862905323f3400687cf12da14c40c1901b060612d409485de819b038418782991f6d027607b81410022007c0c4811b0c8a0bcc0da8045115e02543148299045603844cb824d00ca1f943f48ffd0f623fcc1a3844d11fe07240e687350efe026c04e81e705560ef42ce80cc868f1fac006896d066a0c0c55681291f4a27242ef420d8abe2824280830c8367060c4b6411b8022007c0c480f70282038432282f3036a011404a8629053200343e7896d049a08ac2a68559066a0c0c47f81291ad6052c106801b05a2149c08d40f78282004400f818901ee0c3c14c892f008a08ac0da824d053223fc070803d1a2903de0a08011003e06240708035080606d4022830f03660a647c4822b049a103407b8d71024e006c2d080070d3207941a388490fda07221bfcd7103b63e8a0d9c011003e0624022822b036a19140a081c306fe06cc01e8d5f03d601fc3008f8e8367070c008801f03120dfc0da804504e208ac0a080f7007a0e140d984059ae615f416740f783d6065a01ec007024e006c2d08699041a167c01e80f6880706d4126804503860dfc070822b11fe35ac2d081e5124d042e15c810b0701065e206819703450dfe2af838c8367070c0d98260841f00a481d414186fe083c008801f031205041878e0e86b7110c1d788468283083c008801f031205041878f631412157c2808f71061a08e634f8f6e8283050411c825113720d6c3f94239841e004400f81890386011411c81b504c206cc343420f841e0dfe008801f0312070c32282f3036a01142b2827104c20cd44b6435b895220f4341420f8282004400f8189041e10c4704884706fe38541ad8e0d0abe2824186838b8d3e384a1bfc5ed0c7a070c30188651c0e06d4457838d049a3614298838b107225da1adc6a91c29083e31e835b06fe083c30190aa841f070c107838d85e606d44b78044841f14c42af8683041e3da21bfc37f0bda180c2268251071620e434182f30a6212944398a1086ff0cdc12b435b92ea0d6a186ca07061a19321adc3370bda18f44ce8f530d3e3d4219bc2f30ae206d20d9c63d0eae0cda0a0c0111c160504008801f031206d4022827104560934179839503860984423832f066a053c0b481591b6201bc3da8d4e8283004400f818903863d2401482f3036a0114001827104c20cd44e3869881db1824858408388a20fd200fc0110106050400f81b301da11d40ea80dd1c0e383c266802f095e113c2fd84e11c2a384c385853281db06cc00f8141010603b41e386e503ab0f040ea42c589c2283422b41d5889620320d9c14101ba030468d40ed8022050423a401f8282020c00f8445036600b4076827d09fe00bc2578a57096a1b9406e8e131c1e0d6c70a41b3810600440a083710889007e0a08083003e347407684ff1a4a295c34f8d22803f05040418131003e11120a0c0c1010600440a081d5036607ac1bd41b38022020c060814103aa03741bf8f590c8a0b1426684af0366138420d42c583d60b121bfc1eb078e0b1679d8395110e0eb4832866483ab03740ea8d4f1aa60b146a58323899a422c49084ae83ab03740ea837e80f7254c03d41d5878e352c4cf8d570d3e356430183690c6a35520a0c0dd0182020c00881d5071a07ac0a08322872f1a7c7a943239e923d64450827d09fe1fcc01784af0fd60c8c79d438d86fe075406e878502810dfe06e8d4e83ab07540f5837f02830944228814107590dfe06e82ca83ab03741bf41418fe6075441e809d02821a0a1bfc3711a990dee1d685dd0fe6138441e84b30a621a0a1a9c69f1e85083e10788388633138441b84af202a25f2162c1ed089a0efc16287e10e69007e00f8ff709fe049c16c85510e410b6627f81fc85970dc47a4429380fe38c2135c7450b0a1b1212bc6a90d463dea0e9c6a31ea1020e06f89df0022037c041814504ae03740e98f6304d607b439a882f20de0eb20e9c6450c06219479e844d04a242ac7b2840b0d9e28cc42b8d51107213840fe87b103a5) (ReplayFast.packedGroup 6 0x75e0df89d30381067e7cc86a11f39059e14d8166807b075c23a8059033e00f46f5419f83ae11d402c8211007a251c763403d83ae11d41f680dd007a067a108c1d708ea084402c83ed0532067c06e8ecf09fe00a47fb8251095e14c425a87b70d6e366c4918d3c89a31aac3578e4288eb269423a860906e911d610883ed08e912fe7b986a11edd11fe76986a11dad11ce357869286eb1d0c22f41d788fe18341ba83ed0eaa075c30b84ff08e5075e1f6860d0eaa251c0eb44a59e8a1a9c7a3447f894a11fc26884bf1e1d134623f84ff0d3e295c786447f894a11fc25fc609135d11fe06e84a509fe282423f44a5894a1016202889e8957004c0bf44a58c120ee224cc6ab0d4a38fa241c60d08eb1d5427f86ed08da16d4239c9470649117e22f86a10d3e3dfa22fcf7b0d4e3df222ecf790d423dd2222c6ab0d4a3cca218c6af0d4a3cd220dcf010d563c5a202c6ab0d5e3cda1fec4bf07f90c96376832482a706740a944038bca1f321f9c2df0c490f6e30284f286d3181c1b443cf883e0f6a188c58f06210f361ab8498828716940a143c7800225fa12bc6b104ad0ede3018a0280af015c24343a18c120eda02cc19d00b10e5e2f9889886ff17f425543758c0a0ee21b8c0dd1e210b6606e8ec684731a9c7a240f18056000c30284ff21ea1bb4236895b030a054407884ac84230fb41b841d789fe1bb4014846d0b92061416c888e8197172c28d40758d463bea035c0591d9a237c03580590c1214ec858406b80b23b34770806b1db60efc2258a6b0f721a9420584b51de602d4778406b80b23b84766805900d620c46a0406b88961db412681b500d501661088075002208e402c83971f6d016611c80cb042201d400281c306ea0e541d0829905e600840c0841912da3e246e4805903ae35c21bac0cb000a00441ba82390196084403a81e706fd0e86065801104a90dd606e8374872f032c00882858532095606e81888473032c0bec1ed038d033606e817c819708e412a8285000a032c01088c50c8a106400c8dad019a3442065c005004210640088005072e0e84032839500ea070c322805901950e8601084191e750e5e03283b106d60e5403a80050022070c32280cd00b2353a1bac1e903110a1612a823900ea0014010828508323cfa142c645019a202212ec7eb09d9095611c821100223d5c03a8f63000a09546d9878307623cf212ac0050c8a008410880111eae01d47b188b1104a279c20c8f3c8473004411c81890532001412a821100ea3d2c012825d1ec508e6142823904aa00141ba894b083a23141ac8daf08ba13fc2dc8a57070b36ec34f8db886eb252c20e835906ea26bc27f8ff70c1212bc52b83cd0a6212d43db835386a63d121bac0210c8a006420c8d4d1e721e94479840d13a90ae67fb854509fe0f341d042858472095410880051e96009412ec645225a006420c8db31aa23cf4479840d123d08e6108807502623d8c7a6861109fe18247b88a570471095612a8211002200147ab8f49004213fc00184af096a19144588825002a006479d80c91a9d095600880751eb10846070825480b3001c093805904e6084202cc127000e016415c85d10a3e149431c86ca8423084431282d30f850956142800500ea004406f818905e606d40228181029e093412e825504560c4c18188ff0d52354c7b8812d056a26a2187c81f06e90a16008830f03410516206814482b714c41798732814f112c23e4075814e001403a8019050a011411581b5049a0a640ad88ff0709056e0708284814f001403a8019050a011411581b5049a0bcc14c80a7072e056c07088ff080a357a0adc00500ea06d40228019050a08ac1268299002223fc0ad433986721d12142c075008a08ac0da824d000a0a64142801911fe0ef647b8d50873305bc7a5428580ea011411581b5049a001414c8645003223fc1428d50872f06d412e8757052a0cdc14f8964850b1acc14240a7883213742b380a7016a0e640a743818d563ea210ac1d9129e0852142c8ff0d521bca0f4c55f0e7225520f3c1eb038d075e1e081eb081a073e3ad8373050a1bda0adc0e11ad5051625184a9203101d600288bb002206240eb814500ea191406e8f3b0182032e6a5844b125223ca03ac14503ae00440c480050122191406681cf01ba00644a5841d118a0d646888473081a0e046aa8523045a164c3d590590346069c03a80731ab207a40f3815b01961a7c14b90b30f750e062f682b700fe0aae6ab82938d3e35620e7c645019a037400c8d4e819b23cc06687eb058905160e78011031228d432281d7039e00440c48145018203746a888f3105a174a085ca3315121fec41c83bb09c23fcc08542018756229a0ebc20105ca00141008293002206240eb81cf146a19143028025079e03744c088f30f5a36ca100c293002206240eb8005040226dc15580dd1ea223141a3cdaf081a0b2e2c983968557191415588f30fd620f44c380dd056e3d3a155c0dd1a9908060e7801104020622149c0190009075e008818901ba075a146c6a51f8d075e00881cf05963d5a0e7c0110343037c0c441418776073a066c87d103101b66a790031b61007e14c8d64800b0504008801f031201b4066806d000a0504008801f031203842f8864505321aac14940f7915e38b2036c347072a00140a08011003e06240eb80f700da))))) (q (q (q (ReplayFast.packedGroup 6 0x11e033804701c205c4765844b030e1c4c0108645030206d409d84b9056a05d408a8ed1025a102c20941878c8a3b2c22583951daa139406f818905e606d40b08733049a3af42ac83d30fa505d60ba8021036a060425c81290229040e15a830280c3061c081846709120182023c0e1008e0d1475e41e38782006469e4047872a1474323825b0d6a26140b080470bb60ac417a8303030209ec2e640478c8e084c303825b0d6a26140b0825f1282118c14182f504f20d3419580470431019e0338ec700ce3b3403384c10a3a3b2c45d8deb0c8a078c75e851f1daa219476783d90615147e27280df0ed60624298838c83c71aa40f18ed48a3b120c3b444c182e23b3216ac0f30c0e0b521a5c64502c2096c17886c105290af61468a430496048c1a782f480cf20441a580670842191443280e11dce01ac76186f911ad078e40980270c160af40f1864511ae17dc4358865064e086402282f320760d54499441b9d8a106c77c434b80ce108440884830c8e219406643278c160af4029886b004e078c44285ae855b191c1a5835704c21ad205ec5fb0e3202f2033c81100ce0c9c1988255064e038477a8ec31dce22ec156844b071a37bc7f685310dd10c9e008848306620c9a241c0890629019e033881088c72414231848280cf038477b8ef506623b0c00a900500ce37ba1e9c2a90905019e48d806707a50fbe26083ee8a0f112c1c48d3c89ff350c1e08a89081a23146cf41fd824e006c28081f303fa153c39044ed8a02014c0f985ab0ccd131e2708942897b1574896816902a2043c45a41798a0205e4227412f8aba02c639c84b0808f006c4d4893d025e011c058850681eb18fc07a43e387c618c2256c73706e512560708eca890700840c089f3125511e6358817088cb426c04d44458f661ec441588390fa110be22d88ee88531ac446f44218d5e1ac477b43e18d461ab477e43d388aa0f821b7c015085205a41e9847906de29a424b85e710e909de13b89928617030469e427794fe10bc02a8163048a0c2c13b43fd945e1b2c4e6842486db130c39540c99d963af40648345802205c63568ed6823b28dc07740c99d963b247668ebd00223b3c76b80c91bd61154128876d1a7a0d1476383bf0d4e25743868ed5055205c400d850102390d1622a8ecf04a21db469e801100161084768863f084e0db41fe83448843094422a868f1316259c23f40c99d9e22ec76380111dae006469e9005077e07bc25e881f01921a9c25a844f1da9106e6f883d91a850f6e31f845b084210021ecc45504a21db202fc609067e141415e805e87570384167c00102a600d416786092162168a167c00111be054e1d580590386054c00082cf07b60afa1d5c1530c0a000435783ab057e256479643ab890a0b3e3028001015225641d54153859e00040ed8153038d0b3e00083d91e4a0fb40ed8d47059e182435782bf1e5a018c3228f2701ca09543478f130c9e01121ecc3b300a20b3a1eac6450ba90cf63578d78859f0cf400082cf04ad0d662068096859f0004167860d00561aac1ac818f1fae3f4449f83c50ff207c445442cf83b6000416743b3805610621b1c3ed04a90d6600083ab06c602a219cc6af0d623e4219bc4b911c10b9617981b5008a191419b8a4302761d6419c42d981c23982055c15901550b561818259119d01ae03580591ddd0afe35286e11e52016477942b98d1e165212bc90d1e0d080612b8200831f19a47c786ab1e7900060c78001004a1d7c4d2837484fb009483042218c7224ac16a8221057d063e000802520c2269413e8059031e000401284ff095e12d41ec82e50ebe076c5258d3d1daa3b3c769866b12c109f6000802520c2269400084ff07b20b940c784af096a00943af81db088a3af47878f091a8a1b0c786418f800200948308001004a13fc3af83d9095e0ae413e835900b228240c782d901890d6678b869f1e2909f6000802509fe12bc15c84b30a8a26bc2f483d905ca1d7c13e84c106b211941d983bb07aa125424b848f016624c4126841b09063e4c6b082e91f29120e24186ab1e7d120e3558d4b05d23d02222c4ff00020f64012875f088911b64fc891887731a9c7cd4329899e0d9436c430d847a09d438f428d8c8e261430a832911920c1208bca090abe0c32078c28d1ebd03ae35386ab1ec100f606e84c68003151c00040058d560012000c9470001001634f8f5c8003001400088e5077100060028aad00020ee2002c005155a1d8401e8f5f095a1a9c7b0400186ce153c00084ff01d500160028aad0ec2000408b803d1c4e386427f846d0c0a18342578e251bf212d415689490182347a002caad000a03c41ca86ab0772239406e860e81e31d84000803d1dd63b6427f846d0c0a18342578ee91d8212d41568949000e34fa002caad000203c400284830d5e1d8435583b911ca13b2075c0eb095d120e3578251007a3e1c27f846d0c0a12bc7e084b50d6e03046b7446d89fe1bb43aa846d12b6120a078caad01e2045e1bc800109fe0ee44728367095e153c08b85290b5a10ac446848f076503c65568761007a03c448444ad89fe2ab40008a09096612bc2a880eb81d6045a241c4ad0b6a14d2078c48301e2134a28dc8e5121d13ce06e8e5889e3157408244ed81ba3aea269c0dd0189134606e8eca88eb133c1bf421189a2229201ec5470079) (ReplayFast.packedGroup 6 0x400c82e85b70245084e7aa81a18d4e3d4a091c1230d4e3dc47a2811d1b75048e7b98dbd1e8e047620684e880ef01b4024816100df117c03786a71ab207544d68f4480df26b46ad81d51e8d01b60b0804907da01ba024c161009201b403b811d1ebe0adc002411d82c201b4269816103d201de024806d02c200044b9894100ee084a036c16106f2047409140498342012403686b304ce00147af41a180921acc1ba407d818a3b22024c04900da3d740b0806f800201dc269406d82c20de40374049809206840b08001045e0a147a48f5b00fa3cec32281ff04b608947ac822b077e1a3c50283eb00d90ab61e08a09098e2552142c0490342058436684d284cf0a140b0422f809206840b08001018a3b7a0d0c37902c101f63ee81608093058403e804881d703ac1fb8f5e80fb181c26785e5096212bc03e8585115501f62f281a0809301f411781610002008c387804900ee1a5203ec22f02c2099c03e80dd01d63d7a133c00100ed08be03781608343100c309871b06c9058615683d50342011c156864504b60894115816105e2097c0ff802312820af414a833304ce106416b8f691ec63d2c79e8f67077e1c2c00383e5045e3544522868114090af612d82ad128206840238645044a08ac35a81ff004605240598443057a0b5c7b18f4b1eca08bc79e83bf0d1e248c1f58db285af07fc12d81b501990af6011825b055a191411286b5128205240598443034207fc023822b036a4174066822f9ec6354418d8f4a83430b5c12d832f055a06d411788bf0342096c32282250456097c0ff80c501c23dc47a282bd0696356216bc25b055a06d416b88be8667096c322816105e20a54133862306650b5e12d82ad036a0b5c0d04333853e1fc216bc2ad065e0b5c07081ff04b606d4322862302c221e424580df1cea39b439f8e78865f096c15681b5117e008c12d82ad0c8a089435a8941029202cc0da8443045607fc0628019065e0c6c07080df1a590cbe06f89bc865320b430e40758d5201d202ec13d00ba28ca16fc4a70952408a0b5c16b02a90b5e05a84d509b60f6c2aa842e857b0fc440a42b59f7e0b3c7b542ad8cfa02a213bca6b1ec501a60348ecc808f011c770426785c20b5c141421384b6008c2f4860702c21ad4133412384b6008c32389410246084c35a860704cf0bd41a6834f04ce0cac4af41e38d621dea0a1c6e11ed61a847b3412f9ec63cf47b2871d1b65047603788e512e5036e2fa88d680d30b3c773404d804a191c230804d11f616ec034848102860df481240d38d4e3b8a064c11d0fb101de03b818101a6036a062c04705be0324062812f0a0e078c75e801b0216248c2068d9a83c704bc28389911b3610345198837202a1e2c767836903fe3b4403d8dea825f0a641b140c5808e0314064c0c9025e011a0acc979119504be4cf82b4819304bc0ac827702b2078c76b83950192078c6cd812f1bd6115476582df008e0ab48928d3c855b191c1e086650176209c415879d0f6600dc04d81e5049a048c35a8027118e099c47282f482b3078c76586471dae0e54156847b02b10ab60f18395008e3b2c09782df1da237ac22a8d9b055a105c892841283c704bc0f182bd04ef0e542248276857b078c09782df057a1abc0608df108aa106c6a183b70cca419419742bd825e0b7c02386af1dda37c46cf8455057a44946a142bd8782199405d8827105603743ce87b31cb200dc04d88e511b10ab632382ac83c71abc0f142ad829e0ab415e421f8c8e053a0f1c12f008e0e547768647029e13ca097c2df025e112c1948ed70666087c75e81e31b36400c02a8d3d049a19943b6882b1d9e21fc1db88051da9078e225840d03c62a12199ced708963b4420584132006366c3e28837056a1a9c80a88711daa1c741998ece875302844bc432985be04bc357832886cf0f041a2c40d15110ca600c84fe81a724140c080b10b4e17340698466819303241db8328843f087c30583298d4e3b520acc0c90d421a9c449412f825e09dc0238159056904be0238277118a191c0978883056a191c010810514ae133c20e85430a0210ac22d83910f7a124c0598581065217bc36e432f9dfe246c76242df808e0b7c14c87fd05be011c4258047018b0a641bc84d101890b7e16f8ec70d5e3b7216fc2b50fba011a067c647019d0ad623f86a50d5e3bf213bcecb0d5e3bb20efc64704e1036e010825b0752173406d848d03be17a41314077830240141d485cd091a01dc2338553220509c62ae85ce84ab00542668419098a422c234854f10d20ff210cc64104ed056648783670a86153c1f783da829f15744768ab3141611bc2e385b1112a04960a881690881033e2fd84cb024a249426283cf0a9e226a037c6470046058412d8213130a1ad4472860705ea0d341a782670656086412580cf0b99011e02382551d9a37bc22a82b500ce03740c482f3036a0114126822b04e20b7c1308335065e053c4b687b502b236740378d4085bf00d449b8428857f090c0ba42b59d9a0d140334255808e11e428e80e11bd63b2c25384a90ed5061e12680f282eb21e416a40f381e6181c32388cf093e231a023c0471d9a061c1a28ee70c8a00841e9867d1d8601ac12a8181036a011409d84b9057e0ad40ba811505be08521e9c4291d990d16241899a830f011c033412d88161b3a033c4211d99)) (q (ReplayFast.packedGroup 6 0x50c1b4832680a7034c00380df1aa23d5c2268015004e40ec6d980bb02aa3d942fb844d088a026c1268053040104be00380d30c8e061c3598331025e020c0bc819b09da06520d0c1f110cd06561ca871106f2127422a81710f72209c25a879d202a12bc1b984e10aea06540f889f504c906567b886a71ee505e606980071a96354c0b98178825f0cc4323800701a6065406f8f3d0782009c03c912d1ed21a9c22a81711ed61ee4413894d096a405405a812e832b037c6a84187832a061a0cdc3791e8e13b411c419586f213b41ba4187800e034c0ca8647072a0cc40cd80df1ece3d9479e8449078236cc05d845502e207143dc882b0fd221b418e87b31ec6061c04d419b800e034c0ca80df1e7a009c8968db3082e1154367419581be35441bc81799ab613b43538d5882e3115433240d3804e034a0b7c5e7005d045e358850a81e735d41e08f8c81a7001c06e818901a60de407986af1bd103ce1ca80d304aa44b41bc84550c4e1abc6cc8e8901761994413882b0f3a1ecc4ab809b030e3aba069ca210832115406980e1019a44b47408d9501e6199405d824d08c9034e0708d3480f3057c19340518d621aac718400780a201e40038ee51d920384770866d01a501e6028800100f23b340038170812f00340ca405182de014408b8e09000e025c23d8daf224a35347a48f55110e05547a7819b1e720d640bc419b8fba065e3508f50812f05bc08b8051000e11ec8928d4d0c8e38246d78197112a2acc79c821f080e025c0bc41979eaa13b40d041958bbe22b40c841799e9a3d541db81a082df014408b800702931dec7a54117822e014400386af029105563e28a311065052633686ab1f6904fe3038a02824713bc31b411780a2038400380c38d5e3eaa046c00d0c8221e412289930e8e22dc04640ab845a105c039406d8c16243a028c05100f2001c70b80010d5a3832028c0510002001c0914051818601e4015800700a201b489681db000201e46a88f571b6600047b183591e7a07c430688b313763d92036c6ad01850146015860d00021ab47b1824906c21a9c12684431ed2014481d806d1e7a3d9405589911aa10146306802b06c2110c124824d0002191c6d981171aa2204c0284117822e3cf40ca81428187001c06180010247121405440c3800e01e40158f7301863d840ed8d5b024644b46de412380560d6420c8f4681873dcc015860d04920d841268443018640ec0368f471ef202ac4c88d5a81873dcc6de80c31e8e0924126860d00560d84221811703b6356a08bc95701761b9a061c60d00560d842218249049a066c4098f791ab608b486886f5102902ce070865a80f301e4000800701c21abc15a40ab878a07c405940798c1a00d4173406d88ee17d410c405f8c7a17d446b8116803f109c3c0401d8c8615843c0859102a9001e00f805f066201b47a58e091d923ce403c8d4d132236bc00e8379000e3d2203cc3791e9201e423d8dae80f30d647a683691e9e148c3d5883280db3ce470480791e9202ac0618d4d01be39bc0da888700da0254288816e80db06d412c824d008a00746d782e50e4e01b43058511107212d42eb82430fae1a447a790d11e99030e76480df1cde0114115847b1b5e0b94471819681573d247a884b70156353403689911b5d02ae25b8f4901be39bc022822b08f636bc2068791105101e624188be80bf007c1d980ab00be381c0008e0d0c8a01e470787ef0ca101e60ed8d1b1c1600047068deb0c1a030c35990b10efa102c03c8663104208ac41d80450a720622061c00101731944706405f83b6017c32287ef0171017e05581db0056000402f8f3d00d23d8c7ab8d5106b244b46d9405f83b600ac02f80c282233d647ad8f3b1a9e1a3c0f889ea8187030c055802b01be062489682e48187076c05cc02b00be000410040b3a1a2030c47540ab8906158c1248a3d000219dc0558200815b037472540838c0e239a00fc331015a007c05980e1005644b416780831b8902ce070847b1b81007e05680dd01c200d400f860d2161020e01a89370056183412483610906094c37180cd07ae0b542a482ed018d007e7468f811c3e120c02280271f3e08ac2068083000e20dc09f801e81572534124825304b2183401583610c8a1464192830309ea0bb43ac85490e91022e1e281f10115017e242805e80e305bc1c04007824e001c20684510e4e0a2441b83bb2072405402d8377017212d40558070815b037403bc29906f20622036c40d015901860b0802302f22502024c4c70961008e03b804907da058400080230c8a07fc12d89410d6a0894115806100da04447648f531e9a353440a81f10fca1f9c3bb87970d3e3d4419985131e9e052409e88eb0166101c17f8710822301b402483ed00ee018412d8645044a08ac0b088e105e207fc06281fb0222015414a822f0fd2068c0f282b105050446011912d0046096c03b86450d6a05844a08225029202cc22185cd009201b41f68061018a07ec091822b03fe0004117824b13f61fa443b827303ba0fd432c81a7022220e435d8a571ffa099c6ab422f907a08bc5198d11081a352a0fdc1610c4600ba030c25b11c20bc432282250d6a05844a08001004607ec141834b0292173403080b284cf1c441ce422f8896075418d8f3e824735540ea8f4080ef01b40b080010426096c036804900ee) (q (ReplayFast.packedGroup 6 0x5ee0a1817b0151068635686b11ef1066e1808e2e82e7015c0b9813e833322ec033413f8362121c09f82790725065611a818785de0c0a0b9c4dd036e121c40182a50c5e0c4436c404d800201320b3c36b08d903c619c819a80d3000403440bd8b9202f2002c00501e1058623988da82ab06741d54153833a054a09fc2a50fed044600685de80c3018400340238046001a06dc20902cd01d60b0800680cf019c03a8def000203146f6407591f2019e05680c500ea3b840038ec300ce00440344067815a01d403340cb8b8e032a03ac111018a205c23c80750ed2207409f806305c901d6062881707c2004424a83e1015a01d40ed881d01c220443b48d3d1da6366c02280bb096e103411580da827f001c02281b50b86235203ac07507c200441e8860900520cfc28283af0742245c1a886fe825f09444bd4111800e06b207bc011092903d633280bb08c901f60ef8e4b01ba000403e40ad8002031407a8ec900020a6405640f5818a000477286af1d9103ce837802681b722741bb40d3877e2032013c825105e1502003c007004e031204acdb30d4611f46dc40818d620e9a03cc6b10ea5009e892802680df0e2c70a406d83320d0a02fcdb90d4236f2029c6b10679009e02983ed000e009c02f8d1b072a211c03683310712381a036c02700be383402982df000d014e013805f1c16014c003802700be346c036855d112a27c47038155103e3ff44cc84b280db001c013805f00a6346c706833113e2381c040865480bf001c036844d012a0cc4013805300de01e41c4844d00be04ba053cf470d423d0a02fc39500be0da47a18f3f0e220ca41334079800e014c0138331012a01b4037844d02220f0403c82890782113433287b91056128c41d887f1b663dac1fc873107ba1a2a03cc3c1089a0a241e086651ffa0c3c4578db280df0b7c6a8866d05be354414c806e80db014c03c80950662001c013839501b6029c1e080d3110e1ee425a89551ec21a9c3508f5f00da3d72069c63f02aa034c47640a7814e3cea06dc0531a9e029e31f827081031b4409f878080f30254198802700a6001c05380db078201e404080a90c1603d40ee407980f2050a06dcf3b1e7a1f2c079819a81030e5405a80b3010101e61e08395016619944139015095a01e2053cd4f1aa218fc05380db11ed02561988007004e014c07b8094825f19b425240f781ee0a64336806e81ef03dc09782df1ec904be041811185be3cf204ac331004e001c0298395012a06540b9818703be3cec44380eb078204bc3dc886d096a04442f78170830f077c6a74173830e0de40b94195812a0cc40138007032a033c0cd81dd08aa06820eecf570d5a3d820d0c3c10cca3ff4054830f1eca191c0af81a11ec5066e7a386ad1e790656198802700a6061c00383950166120c79d8f5b0d9e105c23d8db0830f120c6a740958662009c0298007012a050c0ef81799eba1a847b041759aae1a846ad414390b6050a04ac09506f2353c0b9c2ad1e7503de16f8d50819f35443568d5a8167110c3688886815720047ab40a79aa21aa46ac4095812a02667ae86a31ead009e0b98099004e014c00380a701561b3435586af019d02ae05980ab0d62014470d83c1008a08ac225866505120c6c7fe8d871c561d3407b40a782e6009c053800682e7009c0b980530132001c2788d1f0fba386415686af1c51026601380070132267c013809900a60a64278866d01d505c638b86d511160ffa097c3c1105a1fac162839a81e717d42b086d1031a16ca04cc053000e05cc07980e106620cf407086c9010605c47fe80990d5e07c409740f3804e00d4079805282e7014c01a802701e600d407080a90c160b9c0abc6af1f7d03ce322847b11ae0b92067c66d1c85009e0298027026201dc3368374804f045c3528007004e0cc407080f31f1a1134144847b1b99009e070840900a6001c01380ce81a7110c06941558aba115c25a84b0804f15741bc8395043e0594121857710f2090c2ae86471416424c47282b3004e05d4166867b08de19cc2d8821b02ad04fe20384430cfd04be7ec82bf1fa5033e06786e081a725a440f40cf80a6025604a879f0629025618a8781085a1584321809505e61b143a440ab81c23482046ca5712420412041c44d025901e67ae8f57123a3cea029c0d3000e0e540298ddf1a5a0624323808d00f239cc06780831cda39d40f8869d0f4611544ab853f1b1a112426b407980a60624323808d00f226fa046c00701a6014c6968189011a39cc1bc856e811b39e46ef83311cda0f043fa881f1ffa05c2029c0d3000e014c68d808d0156382c06f8e0d135a075470340ab811a001c0698d1b0c8e289406780831c0e383c0f88173038a21b4429821100da3842046c0d31c26023406f8e0d043a1a7c70a408d81a6037c706837911b5014e0698007025e014c198808d133e353c79d8a57004e13848968db1103202ec413879d2072255c0558f59027e3d6a046c0df1eae3cf46a883c1089a1e1c3dc82891eca12d46d980b50119014e097800701a6014c198815502f207547a1821d0d3e3d120bccd57043a0a4a0aac4551a9e3d7479d81550782209c013821d0f7240f480a8773225a3d7c18e83731b621a9c7ac84171ec20da47ad41559a9e05c479d405381a6014c06f8f3d1eae001c6a883c11ece1e1c34f8f651ed2) (ReplayFast.packedGroup 6 0x1446a5824f0572381a028c395005e070c01683c303de0f944ec8273036d00f601a800f80a20de40e18051012a0004017800f007a020c79c8f51068e3d22041c03d001e01440e18095005e020c0028353070a10340ea810b0555020e01e800f00a200044228233108e026407a808301a636d204cc1c300a22114119803d10860254009802f1e763cfc703837b07b207946a58093034900f6028829903860254000803d01ba203a01ec0510532070c04a843f1086003c0288299038602540098845007a112c055809903320bc409287710126088c06381e5049a14c437481c881331a940598dd30132345a059c0a303aa35ea055c0510532070c3528095005e037474240a3881a0efc3a78911205902661478204812b133c06c81d2810710342c94071889604b2028c08300a2004c0bf8843001e190c01780710362121c152822b046a079404a8321031e02647b28db3082e000c1f9858d1092040429788d10ea21fb40cb40998642037c4df409580e2121c0d8823500a2004c0bf800f012901c60418051002605fc4218643005e080410c8071024a01fc0cc8209077a07140f7886d10a602e204ac02f03860252041c6b10d560144041832103f5020e0e1802f00a2020c24381b1046a004c0bf800f012b23a4059809481071a94358801302fe210c0078643040208646e68fd511d2049403f819903ba3f3c07f81c10d1e08ac1f54071840223a405d405d82c61f0453f80a31171014600981c300ba020c0d8848704f2014400780710c8a0e640ed899d216206dc10b9025036901c6017808312a2003c02880990362121c0f2822b00ba004c05980ed1e9a3ce46d78f4f081a03e432b8e0920021e92028c6b101561aac04c8083090e079402e8013001e02f40388dcf204a03e402840bd801e020c35880ab0132121c0f2805d002603b46e080f9200a387a059c9510c8a267405e40ab80ba00bc7c080ed031d026602e80991e9203b4055409980ba1aac3588fbd01da3e7a041c05d022d01e620a809880bb003c017808300f2056c4a881b1090e08ac0f2805d016605b46da8db7077e14f20b6c44b081a0b7c13b40b39eb23d6c0598db080bb3cfc79d8f4113f601720adc079010600bc10c80cd813208241df8345013b05b46d94079810600bc03c8951036208ac04e848703ca06c411586b1019a112c0ad8dc91b960efc205865682b7070c3c484b503a503367dc8fb71b8a02ce20b83bf0cad02763588f891b7e3e147c5841100b901e635286b1043201e47dd8fcf081a0efc558902d019a056c04d4083872a004c01780db043a210c059822f12a2121c04e81e50416020c05582df1b6603e470640838d561ac47eb8fbd00a2020c6bb422f840204cc181817f024908760c78219013b0a9404e80bc84331e343e58f3c840b03cc47a41f1883a14040f980430dfd03d60078db101ea08cc7ac8e0b077e009c3d18903120e353a07ac00f1b62000400980b3108e382c12880f51a9e082c0f84203899e217206cc4cf020a06c424382a503561b6c39d86210bd5012e3e3804b14fe22e4102845901b107ee06e8ea4836b0b240da41358816103409a401d85e600720fbc8d1066d074e152801313de0dfa04ad005018202540dbc3f3042d069609281999086080c3b38302824b191417887710249058e53f88b91186058a08ac1810042045209fc2bb0a410496135874a817b121c102820b054a036c2f986030d221c5c26a86d706061dc4281870110c60f8a04ac6430ac21e043688a0b08de16d42e38124805f02f402c8095005e17fc0cc4095817a016409f8067002a025481288171dc104fe04a80bd038617fc02b8117840203b405dc40f03a63d2a05ccf750d463d9204ac8bb012902ce42180db026612e418182f111c1025605e80590386019c2ff80570136003c04a409b822e02e204ac0bd072a04fc0e1805900ce015c10085ff034a00540db80b304a2026404a8445013602ec1de8843040605fc0fd41b780b2019c2ff82010d621a9422a8251036e1fcc44083ad0d1607943b182f30c8a05fc4d881be836f11541ca882d107a0e743e883bb1f760fec0db41a583ee06da02bc1a500ad083e2b0838c83f706d4322838d04c2435c43041f18b4206f20dbc781083e07c423786d080af137402b837e834b17fc26e81b7090e0a9450c413f817a016403385ff002a1914421813f00ae1d9c101820106060bc43b8874b0e8a435c0bf86c4827f069405e805900ce070c09f80cd077a07ec104c6871ec507ee1ec80b883e3171c2aa876f0a2d077614d81dd037a09cc10b41dd8c8a08d43a888d11361069605e805900ce19140d2805900ce211410041a5836e0f24243419783960724154824d067505ee2ff816f0b3505e606e8196817b02f43ee8375087202f20b9c43d02f102f60e180bd028625440b94133846a081450040bd8266191c0fb81430bf613740db880305ce0f3c3de80a902f6182405e8834826704cc0abc1dd0d62055a099c143033202a40bd81fb0d8e07c4060819902f61b1c0f680a9036e200c24784dd0bf60fa429580bd0db604cc148829f054619740d287e51fe60eb433081ff8b0208920f8c803080e00540a980631eca0ae40f841fb9006101c0db83bb03f62a240f141fb8d5a05ec3588f7303da02a40318f791166083c6de41f1a04a383207ec12901f9)))) (q (q (ReplayFast.packedGroup 6 0x1261e08048831f3c3435884311e520a6406e8e668213295c084811081eb03d478f890b0f263c843528f048307060c78f4149818a3afa02ec05d0291060e2058f2682f317e411f86410b1607d44b181ba82c7058c17c416d83d6102c1e081ce80df066c0b680051c0219b40378e410d4e38fa0b0c06f02c105b670980071c02019c06081e71a45058e0378e050d5e37ca037c06f02c600040b6866d1c4105b6000806f0d563822037c37902da05e44cf806e82f3389c3558e0a82db19b40b1406f893201ba0b1c00102ba37dc0b18df50eba212c6fc416382c605740b684531bf105b60ae816d1bfa05740b189750c6a37fa0b6c3ed02ba00046fb80d302ba00040d7416382ba058c700816d070637e20b6c15d02c63804000899f1bed058e0ae869f1c050576002805900cd056e78f800500b23b9a09ac13504f6213a0acc0e11e5904fe1688982826b1f6442c884e82673c4406e8e6a822f045c003412f9e1608b46d0412d8182351a092c0050021048e18a80ec822f097c011410b9e06038478d401f86f2007c78940ff81ba3c0a03bc0050756016400280e101ba01dc02340fd80b202ca07cc0e11e2103d60708f0481e71aa43588f0e81db1ffc06e82d881d33c7c78d8f271e263c944b58dfa81cb1cac1b684c9068610ac46040db8c82264c12282750ada056206cc60901c903560608d48819b1ac43578f2c818f212c78040c38f263d4205dc6550cc102de3568f728167001406240ab82460102047c19f011e0ee2053c6b10d8d028e6ac86a71ab502761e284a9205901c670e8e3d00e2349a02ec6b100b9026e04d823504e606f204dc645013608ec0fb409b83fe070204ac2070539024e138856e802f005c802408f8d661a7c0cf408384160854047407983423d92036c0530d5e00046b440518a020102024c0490965013e064849301dd003e2fe800e80971e3c053403d82d20c32002c0c10009003e421895107fe133c15286dc800b08cc027805105360d54007802f009617cc2fc85fd0bce001400981c3007a029c04182b306ea11740b989fb0b25014602585fd000a05840178005009617f402780a700a2013c0e180050096179c2f9800f0bf217f42f2800100da3d443508f5480db01b425f845d12d605ca036c375083a01e4280865f0542026c2cb870480a3013c0e180050096179c2f9800f007a17f4017819d013a0acc04a824d02c2000402887291e720f646a540518002028c25f805f02e635340f78050809f00d4025c04f0156070c002800f009e012c0b081c3000a003c027804b0186004c017806d0166075c04980a703860014007804f0096030c000856f097e11740b9896b02f23d52059c06d108604cc181804f000a003c0e1804b016e0dd2036c1c3000a003c027804b1086004c3238317046a1d4418185db00da03d40eb406d800a013c32381c3001e012c4c78374809f003c0008005002600bc0bf80b300da02ec421804f0199024e3208092816f180c4c78501089e07cc15d80c68097012c23a406d86ba036c14d8129016e03541f280f2809f004c0bf80b301d210ec000804f02660f9403640ab8e4a02aa049c59b002608fc049857b050206da061c0d9038603b40078475000a030a07ac3750a02113c0ae870281db003c000801301b200bc0bf80b307ca03b41ae829b025202dc06a80f3837e130c26482d301d210ec07983430d2e15ca079c4fb030a0462076c1c3001e000400980b302fe036423a802f07ca210c00280e90876013c03680cd860603341ba406d802602cc11a81bd07960a0424d80e3083a01b2074c001043d0366002800f01760dd406d8843000a003c05d81330606030c066c2ef0a02113c15d81830c3e0462051c4bf014605d2025c4cf0362121c0828a57040606ac18985a51476161c42f804b0ad1031e2d48706818703742b740bf8d4a1abc7d940bd8d4a1abc6c040bb8026133c152834114ad02e62828890807b08f444b912d007a089418283a9016502de009829b01f9003e06081c3002600140bf80a9001e050a059c23d002605dc4bc874704fe11ac0de85e7044902ae009829b07e606fa04ec23b05d61f5204dc30705ea0cb4290409985ea0cac05b81d1091a098a04ac229032a0892041c1290b1901e600983cd00f20d341aa812905ea225c2c64079842e06e411d8751027e0c0a02ec0c31e95003e1528487036217f40098397001d012e025805c807b004c1ab83550542091c37d400f83ae0dfc17080be800b00141bc800f002600bc2fe8219200a17cc2fe85f9013600f405d87c7006a082405c812f077900f604d8035041202e41df8764800b003c2fe85f9005e00f4002807900023ce47a78f511e92102c1654079800a00f400785f30bfa004c01782190176082403c81db204a0ef404d81ef00a2207404e4051878a1c543758794800b00f400785f30bfa17e42f385e50026014404a8005047a089412680990146020c3cd82aa814703cc07440998bce08f4112824d012a17f403c80990f360ef204cc44b0ed900161df80cd000a04d40518ab1200a3612002cdb1000a3d6c20b8a6b200a0d6a04ac5f30bfa17e47ac86871ec63dbc7b6869f0816164c7b84051807a003c2f985fd0bce1794017821906a60144041c1f1112d0146017800f0bfa086414c803d1e7617cc0ce87290bf21cbc009843b13f6) (ReplayFast.packedGroup 6 0x3e01a801f002e0de400e800b000200fc35786a1025e0524007818e807f030400b801d019200d41bc800b0002007c32384050d5e1a846d08f0b1e063c046a2818f082e07140af8877027a3c2200ec0c1001a005c896801d046e090401f8a2f078e011c02a8501089e039c02b81190bb6040a02bc1650a9e24e41374055806a005c1bc8404808f005c01f8379006a191c1c880e5080900fe00b842d0846191c20e842b0a190076006912d06f2191c112801d0ada0c5a00ec0a108d6029200bc01d006a005c01f8da4802f007401a8f07006a005c03281230199005e00e8035003e3c9c323819d00aa004c00b8f1300ae093c8128d47010e07141e08f07010a011c486886d10ee063c0af809f1e49015e02b803501d9015e00e8035041e3c1c01a80cc802f007401a8f0701ba398400b820f0199015600e8035003e3c9c2038417086a3c4a00fc01d006a007c783801d006a007c3ef84ab0906007401a801f019a3c1a00fc035003e0de4267844f0809007e01a818f06f2007a01ac6470b7a045a00ec01d093a16f403a401f8d42002a00ec01d093a03b424186ad00150076323801d008e166a00ec01f093a1ab40058035003a03b200fc0570329001e003815d00aa007c07a4055800e05740328122803f001c0ae816300ce01ac78d844d05120eec20689d7106e40541bb809102ba40f4535885709423c9412b801f0346069c0f286bd03b2063a00fc22d003e3c9a024c00d1b49002e02a801b0016248c6d5400b80163c6405b804901ea10342c984048017015405b80011e3a012407a80cb001640040b14055816e012407a80011e3a352402a884b1e31012605b80491e320dc444a8e6a809304cc058855d00920352064c015098a422c0b784cd112a153c36589cd084a213420040b181623c72027c0ef009e032424b83b48127024c0a140d18002053a067c139094902d605e817480a7014c067409580222352004c0090129008e011822080ab0f040f0844b068a101c2058665016a36ac798882b1e5e0154122864110fe17b4126868d0ce9032e19180b781f23cb205ac7a701a63cb2058cf1100020562053c0a704fa06b2053c54700cd025e0af8f508113191c1c740879dc2001478d407780021de2035c001059e3c1a023c0050bfa063c35086a5010a0de47884035893a007e0768011803e17b40538010805736e47ae8d5706ce3d0a008c02b0022007c2f6863d00fe03ca015c93b0022007c2f6863d010e00ac01a837900fe2432015c01f0bda021c008863d1e0e01fc1068f0f0d3e063a008c00500b20044015806902ba07a4023402b800a0164008849500b2001400f85ed0c7a01dc062899d1d91007e05a801f000200ac03580e1016a007c000802b00d60164058897103b6025c0448ec71d9e3b2c69e88af013b02746cd402b803e0e5405a802a8163007c1ca80b502ba00ae01580011e0e0214079818b1e19025e2a3801f816a022400f83790162025c01a8f01088e3c22058c01f0abe02c40ae401f816a007c04b800500b2205c0354097812e3c0a00fc0fd016a022400f8f011e1202dc07a811d001a368205bc0890e823c0200fc0e1016a03f401a8781080e1b44221801f14d63c92035c005002201ac0ad40b5816a17e403040b59276021a01ac00d006902be0f08d46806b00d4391813101c21a94405403581ea038404486a5031e00d43668f12806b02d425a802b081a1bf41bb402b8c7a00d40158609131900ae01a802b00022432015c00100ea18340158178806b025c0228035047e021a053c1f9010d025e07082991e35022601785f70fb6021c04484fd031d02262fb87db010e24540424087831a008a042c6a30dbd018e1db8170808703d4206818305c6369201fc00d01d900f60548063028500ee36380a7016d003601e803b09ba025c006896d05e6050a006c03d0076137404b903b0202052c0c284d9022608f485682dd021a043c219800d02d2021c0428237007e1e643828200807700f481d8111020204440c882db007a021481d809702d225b40a882f305d60bbc1818197046e10cc24889790076010c2358107044a17a438380a8810b1e0c01ec00d007a4484044403d810a1e6c01e809702d20034088814b015e08dc120824506060b4414f81150b7e15ac26f40af829604443cd803d12f205dc0718589086e0154320846b0b02008416887ae8113021401e8169001a04a404482f305d60c0c0cb823701c6034406d84370b060664896408992da0404896408585de06ca01ec169001a191c462803d02a2424c50585b5155a11ba01ed12d0112191c04b803d029a1854114862904820cd4181817b02960a7c0a1403d8aae152c4628647225a025c0b4800d02764484060808506de0bdc4fb80af0256066c08c82d1007a0a9a04bc4bd118a030404b84c30992133400681690212032c1a180e3047a025c00684cd02d2042406584cf098613241a180e3001a000c1d2817b029642b416e816905a2061c087834d09ce1c0c1ba418789c605420bdc129020225b41848237030d0426122897902ee11ac02a40e392f2124c0bb4097801a000c07188c50212025a071c169047a1c7c171817702f6038c2bf419b832228a40a54199820205420cbc169001a021c13d8176832b1a8c0c7403b92f200ec49140ff81fe397a04bc00d012e0644088812709ed)) (q (ReplayFast.packedGroup 6 0x44128864b097d00ce0098021089e12d4011800d000200ac22681f30a620fe441b90151ffe015c00180591e860144128864b1e7d00ae01180210c82005c02b80010006004c02c800d00de1f740138e0700a20112013c05700de1f7400980010006016400686af1c3a01c43cd80488047190400b8003002601640118e110d5e38f2011c0210c82008c006800100ae000c009837b03d6009c0608d7e804f004c00181ed03ca0164020862a8047008432080570002000c0098059001a3dd4028837b03da3db2010c0210c82005c001800100260164006821106ea00743ee825120de033c0e686ef003e3dda010c641002e0004001801300b20034108874300421f7400f8138802f000c00980590056009c01980170c82008635786ab1fc9005e009802b00c2009c46280910006016400c805b049a01740c0813b0042089c11588ff002d0086001801300b2231401580270032016c10d8021000a0c5c25c8181004604a409f80fb020a1d0a019c061004e00ac0488003001a0004009816d002f1aac000800d002e00ca013c8c500c2003422784b503e614c43db802b0182009a024c00d089e12d400981f30a621edc02b8001000601643578ddd0bc60122013c0130002009c02b800d0006133c68b816d00a90186015805f8006004c02c802f0f1e1e4c09c405d800600341f6800509a5016e11282290d6a04d404c402b8032000c0178057000200341f688c5133e00aa02bc057001a000c00986b3000201640b080c1089a00bc05a83890095015e35280130d66000c02c800d06ea113c0f98439118a12d4298804b0f6e017a019c81b0032231468c40018066000c0098059000202fc01980030026079c26780570002113c0608d6680af1aac019c0010006004c02c803280831f74001801300b2000402040559ba60edc6eb40418156000c00980590bde010403181d909f213bc1ef40498006004c02c800d004e05b46ea879b1af9011e0008e090026003400183b7008b0ec4707401380060014056400d8006001400680c5008a000c092800d0026077c023802f0096022405a801903f9011e3c98013802601140018125001a011c04480c10145011e0018045024a011c017808e808f011400181250fba033a009c013008a000c0928047005e012a023c04503be004c00181250fba03741f340138026000c0228647024a03740494013800601140928647001a022434d86af0d5603040094045808a000c02c81730006011402c804700a203aa023c00d008a01240238027000601643578fc0804f000c013905920de18ca023c0490006011402c80470fba1abc7c3404980923d6c001804500b200340b980eb0fba3cec02a80511eb101560f683bf0c5a214c413825d10d9012602280470fba012479d800300b2190400680eb02be006c7ac40498006011402c80490d5e05f47e04049808e1904001804500b2057c07540478006011402c8172808b0034021c0b3000500fe0178002801b0034000803f0182358a01fc001001a3d24001800503ce3b7a006c0030002049400680339eaa1a840618212801b000c000800d024a00cc28d80be806700cc00780010182010a019c003000a000403e400d80060014000807d001a0304323803301a2000400780428067000c092801900da003e0f38002801b000c01780011e9e3ce400680191a9a23146d7808b007d003600180011e9e04943238033001a003a021c0dd1a6100fe3238003024a0004007c00f1e9900ce0008e08803b1134417883f08e21dfa00dc9dd000500566da879b1aa5004e6c1815f1af900460d4806e801f3d5410986a1012d00360018251000a019c32381250386192c496844304560174476828c801700040a180bb015200ec03c825101b225ec078400980021fbc0a140078006191c09280f10d3600ea001c00700264484001400780c2000e008803f0006003c07a8015000e401443d8162800f005400e8003001e03d4789800702fe010c057801d1e0e00fc004801d001e000c1ca800b01d2020c486400b807e17f400e809b0199001e00a801d007e000c00780f5008a00cc024800d081a006c0938007023618e2003c40d02c6001c2268a6b00160a2479286a707763cac11880d700b5011600e80ed000600746a383c1001e03d41a28048802b0074001800f01ea03b40248015025a0d9c789403f803a02140c74033803a03b2008c003001e0b7c07a4003807e00a400780470006062406f80548007015401f80a7007e000c02a800f01ea076c0088015225a01dc0b3805700ca011400580e1026e3514785812f0065019600780f5002200fc8968003002a01dc0b3805500ae0d240c781db0456019400580e1026e351478580339b4220dc8179039207a00cc03940658456003c07a8167007e076c32287ef02aa35143318f0880af0154023800f01ea14c429b800b008a0bcc0b58094802300fc00e801100790156023803f001e01ac07a40478a8e00fe085801d8002007401f8001003a002c3578f02807f0a6407f403593ae0c6442b401f881601ea00ec00f01ea00744cf818e803b003c00e801f006a00340c440358182003c07a844b01ba35141c480c6803f003c07a869f0d4a36847878017089e1334780401d803a1a9400780c701e9007600780f50896034c350869f0d4a3c2400588451e1d005e206844b1345) (q (ReplayFast.packedGroup 5 0x1440840078002002400180070182002c02c80528017000c002830a800f00240018005000e019c00c8001000600140048823000f0004001805900a61e6c000800300b20dac02980a902860204003815703b6103400884e9068a00ec0a081c6800f00040018059028602a4323815f03b6001c008400980120034008800b028a2074001801300b2002400786ad1b79004e00680110006001403380090d62194c23c86450fde260404e8ece80170004004800d0022000c00980590d62055c42d803d0152191c480815f0015004e0048003000a03dc0068011000600140338025005a0054026912d002500560018005092a002600080170c8e005400680110006016401e80a900122404005803b01761abc1e2825105d23f6200bc001001a00440148003002a016400b8153007a02a47b286090171005e0008003002a07ac0e38f56802b00340088003000a01a40068011000600140338981005a0494009804c801b000c00280c5003600541e0800303d6005c33286cf104e20bc2ba879d207a41bc01c80310346072c28a82c30d7a0bec143800c802f000c00d8015003e0f0400e83730aea1f9401886bd03d60b1c01c87a10f3a1fcc413835f03960e7c18f82c10de20a1c2848599002d007e1e08003002a006c00e837303d63ff43ba8ff3073e0e1c01c8037039613842848599023e0aa400f819304d2048200fc0011356305200ec1eb0782207c4128ffd0eea3fcc82c839f0072072c01881a30d7a14242cc82c30de20a1c17d84eb0f7e0a5a00dc0150782000c02183a305fa07ac22b87b9103e16643ba8ff300720d7c0e5850f05860c7c3788287002f13ac157814710a1005625183c1094e44ea009c461009e4092008c0130022000c0028ec9000601640f1401380023d2c008c0e10002000c0e18087001e23c2006c297097609b440340018002003400b808d007e000c00980590096000c006801300b2000400b844d002203041c480bc8023000c0178011001a005c02b8001011a3d0a008c001002e0034009801d20de113400183890036004402b805901a600d4337840d002a01fc05182511fda1e6c3778688802f006c00b80570006004c02c806f0fba007c7088e07008e084200fc01700ae01bc00880030026016410886af02be0a2c14786d31c6d006e00b800300260164324801f0036009c108401b8006000400b801f00ae01bc3ee801300220164703801b1c1e057c108401f8042007c02b8003004600bc7a14023800202340064011804600ac008802180be007e000801f00190046006801300460004015844d0042179c2f4801700ae000c02c81f30a620fe441c80330fba) (ReplayFast.packedGroup 0 0x200fc0038003000a01640784005800600bc00080070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37086 : (runProg 6 (evenMask 217) (s37086,get4 s37086 0) p37086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h57 h69 h74 h75 h85 h89 h97 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37086 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z5409,Z1025,Z1025⟩,⟨(R (R Z1920 u69 69) u97 97),Z6114,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2574,Z7104,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨(R u96 Z1245 96),Z5616,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6422,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2797 55),Z7446,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u75 Z543 75),Z4900,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1533 32),Z5768,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2231 75),Z6684,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3047 u121 121),(R Z7578 u89 89),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z761 75),Z5264,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1753,Z5865,Z1753,Z1753⟩,⟨(R u112 Z2375 112),Z6882,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7734,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3635,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5482,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1953,Z6162,Z1953,Z1953⟩,⟨Z2663,Z7143,Z2663,Z2663⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨(R u74 Z1350 74),Z5669,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u9 Z2087 9),(R Z6512 u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7469,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5027,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1578 32),Z5793,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z6741,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3104,Z7609,Z3104,Z3104⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5298,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5956,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R Z6960 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,Z7774,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,⟨(R u85 Z1129 85),Z5543,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1976,Z6324,Z1976,Z1976⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7171,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z359,Z4774,Z359,Z359⟩,⟨(R u32 Z1414 32),Z5706,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,Z6572,Z2165,Z2165⟩,⟨Z2959,Z7493,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z631 9),Z5137,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1629 32),Z5819,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2318,Z6799,Z2318,Z2318⟩,⟨Z3147,(R Z7692 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z934 u81 81),Z5337,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z7002,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3432,Z7807,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z192,Z3762,Z192,Z192⟩,⟨(R Z1199 u119 119),Z5565,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2016,Z6366,Z2016,Z2016⟩,⟨Z2771,Z7416,Z2771,Z2771⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4854,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1457 96),Z5741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨Z2999,Z7532,Z2999,Z2999⟩⟩,⟨⟨(R Z693 u10 10),Z5191,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1654 96),Z5846,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2341,Z6846,Z2341,Z2341⟩,⟨Z3210,(R Z7711 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R Z986 u81 81),Z5378,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1865,Z6062,Z1865,Z1865⟩,⟨(R u112 Z2485 112),Z7072,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,Z7836,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5414,Z1030,Z1030⟩,⟨Z1927,(R Z6128 u89 89),Z1927,Z1927⟩,⟨(R u113 Z2615 113),(R Z7119 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3829,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u9 Z1260 9),Z5624,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2061 112),Z6440,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7452,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z547 75),Z4912,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1547 96),Z5776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z6706,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,(R Z7582 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z774,Z5272,Z774,Z774⟩,⟨Z1757,Z5870,Z1757,Z1757⟩,⟨(R u112 Z2385 112),Z6932,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7748,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3644,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5499,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1957,Z6296,Z1957,Z1957⟩,⟨Z2671,Z7151,Z2671,Z2671⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨Z1360,Z5683,Z1360,Z1360⟩,⟨(R u57 (R u9 Z2102 9) 57),(R Z6528 u89 89),(R u57 (R u9 Z2102 9) 57),(R u57 (R u9 Z2102 9) 57)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7474,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5053,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1600 96),Z5803,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z6779,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,Z7615,Z3109,Z3109⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5306,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1799,Z5980,Z1799,Z1799⟩,⟨(R u112 Z2430 112),Z6968,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,Z7780,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z179,Z3713,Z179,Z179⟩,⟨Z1140,Z5550,Z1140,Z1140⟩,⟨Z1988,Z6338,Z1988,Z1988⟩,⟨Z2734,Z7401,Z2734,Z2734⟩⟩,⟨⟨Z377,Z4779,Z377,Z377⟩,⟨(R u32 Z1426 32),Z5714,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),Z6580,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2985,(R Z7513 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z648,Z5147,Z648,Z648⟩,⟨(R u32 Z1642 32),Z5826,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z6817,Z2329,Z2329⟩,⟨(R Z3156 u121 121),(R Z7697 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5359,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z6026,Z1843,Z1843⟩,⟨(R u112 Z2473 112),Z7016,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7816,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z262,Z3794,Z262,Z262⟩,⟨(R u32 Z1216 32),Z5574,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z6380,Z2025,Z2025⟩,⟨Z2777,Z7421,Z2777,Z2777⟩⟩,⟨⟨(R u74 Z499 74),Z4863,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1490 u21 21),Z5745,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2211 u11 11),Z6641,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3006,Z7540,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z702 74),Z5211,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1658 96),Z5851,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2345,Z6855,Z2345,Z2345⟩,⟨(R u55 Z3226 55),(R Z7716 u89 89),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z991,Z5388,Z991,Z991⟩,⟨Z1869,Z6072,Z1869,Z1869⟩,⟨(R u113 Z2511 113),Z7081,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,Z5453,Z1037,Z1037⟩,⟨Z1934,Z6140,Z1934,Z1934⟩,⟨Z2628,(R Z7123 u89 89),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1307,Z5642,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6496 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2843 55),Z7456,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u75 Z557 75),Z4951,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1558 96),Z5784,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),(R Z6720 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,(R Z7587 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5284,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1762 u97 97),Z5882,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2389 112),Z6937,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,Z7753,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,⟨(R Z1119 u21 21),Z5505,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1962,(R Z6308 u89 89),Z1962,Z1962⟩,⟨Z2675,Z7156,Z2675,Z2675⟩⟩,⟨⟨(R Z348 u69 69),Z3886,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u75 Z1394 75),Z5694,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6540,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7480,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z618,Z5062,Z618,Z618⟩,⟨(R u96 Z1604 96),Z5809,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6784,Z2295,Z2295⟩,⟨(R u57 Z3117 57),Z7626,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z923,Z5312,Z923,Z923⟩,⟨(R Z1812 u97 97),Z5994,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2434 112),(R Z6984 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,Z7794,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z183,Z3724,Z183,Z183⟩,⟨(R u55 Z1167 55),Z5556,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1993 55),Z6346,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2754,Z7405,Z2754,Z2754⟩⟩,⟨⟨Z382,Z4816,Z382,Z382⟩,⟨(R u96 Z1440 96),Z5726,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z6596,Z2176,Z2176⟩,⟨Z2990,(R Z7517 u89 89),Z2990,Z2990⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5164,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5831,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,(R Z6832 u89 89),Z2333,Z2333⟩,⟨Z3181,(R Z7702 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z968,Z5365,Z968,Z968⟩,⟨Z1847,Z6042,Z1847,Z1847⟩,⟨(R u112 Z2477 112),Z7021,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,Z7821,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3810,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5583,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),Z6398,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2781,(R Z7436 u89 89),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z503 74),Z4874,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1507 85),Z5752,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u75 Z2219 75),Z6646,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u57 Z3015 57),Z7547,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨(R (R Z1734 u2 2) u33 33),Z5856,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2351 48),Z6863,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3250,(R Z7721 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z1005,Z5394,Z1005,Z1005⟩,⟨(R (R Z1892 u33 33) u53 53),Z6080,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2551 113),Z7094,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,Z5473,Z1041,Z1041⟩,⟨Z1946,Z6146,Z1946,Z1946⟩,⟨Z2648,Z7129,Z2648,Z2648⟩⟩,⟨⟨Z320,Z3863,Z320,Z320⟩,⟨(R Z1333 u10 10),Z5652,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),(R Z6504 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2890 u119 119),Z7461,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5003,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5788,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),Z6729,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3081,Z7596,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5289,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5930,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z6945,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7766,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3663,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1125 85),Z5526,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1972,Z6316,Z1972,Z1972⟩,⟨Z2679,Z7164,Z2679,Z2679⟩⟩,⟨⟨Z353,Z4758,Z353,Z353⟩,⟨Z1404,Z5700,Z1404,Z1404⟩,⟨(R Z2158 u10 10),Z6552,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u57 Z2952 57),Z7487,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u9 Z624 9),Z5072,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1608 96),Z5813,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,⟨Z3133,(R Z7688 u89 89),Z3133,Z3133⟩⟩,⟨⟨(R Z930 u81 81),Z5332,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1817 u97 97),Z6004,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2456 48),(R Z6989 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3393,Z7798,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z188,Z3758,Z188,Z188⟩,⟨(R u85 Z1185 85),Z5561,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2004,(R Z6358 u89 89),Z2004,Z2004⟩,⟨(R (R Z2759 u50 50) u53 53),Z7410,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z404,Z4825,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5731,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),Z6612,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2995 u121 121),Z7523,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨(R u96 Z1650 96),Z5835,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2337,(R Z6837 u89 89),Z2337,Z2337⟩,⟨Z3191,(R Z7706 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z980,Z5373,Z980,Z980⟩,⟨Z1854,Z6050,Z1854,Z1854⟩,⟨(R u112 Z2481 112),Z7030,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,Z7826,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z285,Z3817,Z285,Z285⟩,⟨(R u96 Z1238 96),Z5597,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6412,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2785,(R Z7441 u89 89),Z2785,Z2785⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4879,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5764,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2227,Z6664,Z2227,Z2227⟩,⟨Z3035,Z7556,Z3035,Z3035⟩⟩,⟨⟨(R Z746 u11 11),Z5248,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1749,Z5861,Z1749,Z1749⟩,⟨(R u48 Z2361 48),Z6868,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R Z7726 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z1019,Z5404,Z1019,Z1019⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6096,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z7099,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3564,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z1027,Z5411,Z1027,Z1027⟩,⟨(R (R Z1922 u69 69) u97 97),Z6116,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2603 113),Z7105,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5617,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6424,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 Z2807 55),Z7448,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u75 Z544 75),Z4901,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5770,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2233 75),Z6688,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3048 u121 121),(R Z7579 u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u75 Z762 75),Z5266,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1754,Z5867,Z1754,Z1754⟩,⟨(R u112 Z2376 112),Z6883,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7738,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5483,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1954,Z6164,Z1954,Z1954⟩,⟨Z2664,Z7145,Z2664,Z2664⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨(R u74 Z1352 74),Z5671,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u57 (R u9 Z2093 9) 57),(R Z6516 u89 89),(R u57 (R u9 Z2093 9) 57),(R u57 (R u9 Z2093 9) 57)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7471,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z590 u11 11),Z5028,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1580 32),Z5794,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z6745,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,Z7610,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5303,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5960,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z6961,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,Z7776,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3675,Z176,Z176⟩,⟨(R u85 Z1130 85),Z5547,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1977,Z6326,Z1977,Z1977⟩,⟨(R u113 Z2724 113),Z7172,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨(R u32 Z1419 32),Z5707,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z6574,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2962,Z7494,Z2962,Z2962⟩⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R u32 Z1632 32),Z5823,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2326,Z6805,Z2326,Z2326⟩,⟨(R Z3152 u121 121),(R Z7694 u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z936,Z5339,Z936,Z936⟩,⟨Z1828,Z6020,Z1828,Z1828⟩,⟨(R u48 Z2469 48),Z7006,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3433,Z7810,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z193,Z3763,Z193,Z193⟩,⟨(R u32 Z1209 32),Z5568,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z6372,Z2018,Z2018⟩,⟨Z2774,Z7417,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z496 74),Z4857,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1458 96),Z5742,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2197,Z6630,Z2197,Z2197⟩,⟨(R u57 Z3000 57),Z7537,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z694 u10 10),Z5192,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1655 96),Z5847,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,Z6848,Z2342,Z2342⟩,⟨Z3211,(R Z7712 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z988 u81 81),Z5379,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1866,Z6064,Z1866,Z1866⟩,⟨(R u112 Z2487 112),Z7073,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,Z7842,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5415,Z1031,Z1031⟩,⟨Z1930,Z6130,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z7120 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3830,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 (R u9 Z1264 9) 57),Z5631,(R u57 (R u9 Z1264 9) 57),(R u57 (R u9 Z1264 9) 57)⟩,⟨(R u112 Z2064 112),Z6444,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7453,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z548 75),Z4916,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1549 96),Z5778,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z6708,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3054,(R Z7583 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z777,Z5276,Z777,Z777⟩,⟨(R Z1759 u97 97),Z5871,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2386 112),Z6933,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,Z7749,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5501,Z1095,Z1095⟩,⟨Z1958,Z6298,Z1958,Z1958⟩,⟨Z2672,Z7152,Z2672,Z2672⟩⟩,⟨⟨Z345,Z3879,Z345,Z345⟩,⟨Z1371,Z5684,Z1371,Z1371⟩,⟨Z2110,(R Z6530 u89 89),Z2110,Z2110⟩,⟨(R u57 (R u49 Z2908 49) 57),Z7476,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5055,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1601 96),Z5805,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z6780,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3111 57),Z7616,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z920,Z5308,Z920,Z920⟩,⟨Z1800,(R Z5986 u89 89),Z1800,Z1800⟩,⟨(R u112 Z2431 112),Z6970,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,Z7781,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z180,Z3715,Z180,Z180⟩,⟨Z1147,Z5551,Z1147,Z1147⟩,⟨(R u55 Z1989 55),Z6340,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2748,Z7402,Z2748,Z2748⟩⟩,⟨⟨Z378,Z4780,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5720,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z6584,Z2170,Z2170⟩,⟨Z2986,(R Z7514 u89 89),Z2986,Z2986⟩⟩,⟨⟨Z654,Z5156,Z654,Z654⟩,⟨(R u96 Z1643 96),Z5827,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,(R Z6829 u89 89),Z2330,Z2330⟩,⟨(R Z3157 u121 121),(R Z7698 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5360,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z6028,Z1844,Z1844⟩,⟨(R u112 Z2474 112),Z7017,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,Z7817,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z263,Z3795,Z263,Z263⟩,⟨(R u32 Z1218 32),Z5576,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),Z6384,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2778,Z7422,Z2778,Z2778⟩⟩,⟨⟨(R u74 Z500 74),Z4867,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1500 85),Z5746,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2212 u11 11),Z6642,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3009,Z7544,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z703 74),Z5217,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨Z2346,Z6856,Z2346,Z2346⟩,⟨(R u55 Z3228 55),(R Z7717 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z992,Z5389,Z992,Z992⟩,⟨Z1870,Z6074,Z1870,Z1870⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7084 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3616,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1038,Z5455,Z1038,Z1038⟩,⟨Z1936,Z6142,Z1936,Z1936⟩,⟨Z2645,(R Z7125 u89 89),Z2645,Z2645⟩⟩,⟨⟨Z308,Z3860,Z308,Z308⟩,⟨Z1316,Z5648,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R Z6498 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,Z7458,Z2866,Z2866⟩⟩,⟨⟨(R u75 Z558 75),Z4971,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1559 96),Z5785,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z6721,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z7590,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5286,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1763 u97 97),Z5895,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2402 48),Z6938,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,Z7757,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z160,Z3658,Z160,Z160⟩,⟨Z1121,Z5507,Z1121,Z1121⟩,⟨Z1963,Z6310,Z1963,Z1963⟩,⟨Z2676,Z7157,Z2676,Z2676⟩⟩,⟨⟨(R Z349 u69 69),Z4743,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1395,Z5697,Z1395,Z1395⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6542,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2946,Z7481,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z619 9),Z5068,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1605 96),Z5810,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2303,Z6785,Z2303,Z2303⟩,⟨(R u57 Z3118 57),Z7630,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z924,Z5317,Z924,Z924⟩,⟨(R Z1813 u97 97),Z5996,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2435 112),(R Z6985 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,Z7795,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z185,Z3733,Z185,Z185⟩,⟨(R u85 Z1175 85),Z5557,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 Z1994 55),Z6348,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7406,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z4817,Z386,Z386⟩,⟨(R u96 Z1444 96),Z5727,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z6600,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2992,(R Z7519 u89 89),Z2992,Z2992⟩⟩,⟨⟨(R Z667 u73 73),Z5167,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1647 96),Z5832,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2334,(R Z6833 u89 89),Z2334,Z2334⟩,⟨Z3182,(R Z7703 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z969,Z5368,Z969,Z969⟩,⟨Z1848,Z6044,Z1848,Z1848⟩,⟨(R u112 Z2478 112),Z7024,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,Z7822,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3811,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z5584,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z6400,Z2030,Z2030⟩,⟨Z2782,(R Z7437 u89 89),Z2782,Z2782⟩⟩,⟨⟨(R u74 Z504 74),Z4875,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1512 85),Z5757,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2223,Z6648,Z2223,Z2223⟩,⟨Z3018,Z7549,Z3018,Z3018⟩⟩,⟨⟨Z738,Z5231,Z738,Z738⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5857,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6864,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3260,(R Z7722 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z1015,Z5395,Z1015,Z1015⟩,⟨(R (R Z1893 u5 5) u33 33),Z6084,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7096 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3620,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1070 85),Z5476,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1948,Z6148,Z1948,Z1948⟩,⟨(R (R Z2651 u50 50) u51 51),Z7130,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3866,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u74 Z1347 74),Z5658,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2079,(R Z6506 u89 89),Z2079,Z2079⟩,⟨(R Z2891 u119 119),Z7465,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5007,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5789,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),(R Z6737 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3094,Z7598,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5291,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5934,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2407 48),(R Z6948 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7767,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,⟨(R u85 Z1126 85),Z5529,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1973,Z6318,Z1973,Z1973⟩,⟨Z2680,Z7165,Z2680,Z2680⟩⟩,⟨⟨Z354,Z4759,Z354,Z354⟩,⟨(R u75 Z1405 75),Z5701,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2159 u10 10),Z6560,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2953 57),Z7488,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u9 Z625 9),Z5083,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1624,Z5814,Z1624,Z1624⟩,⟨Z2314,Z6792,Z2314,Z2314⟩,⟨Z3139,(R Z7689 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R Z931 u81 81),Z5333,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R Z6990 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,Z7800,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z189,Z3759,Z189,Z189⟩,⟨(R u85 Z1186 85),Z5562,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2007,(R Z6360 u89 89),Z2007,Z2007⟩,⟨Z2764,(R Z7412 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z405,Z4839,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5733,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2181 74),Z6620,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z2996 u121 121),Z7524,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z679,Z5185,Z679,Z679⟩,⟨(R u96 Z1651 96),Z5836,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2338,(R Z6838 u89 89),Z2338,Z2338⟩,⟨Z3206,(R Z7707 u89 89),Z3206,Z3206⟩⟩,⟨⟨Z981,Z5374,Z981,Z981⟩,⟨Z1857,Z6052,Z1857,Z1857⟩,⟨(R u112 Z2482 112),Z7034,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,Z7830,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z287,Z3818,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5600,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6414,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2786,(R Z7442 u89 89),Z2786,Z2786⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4880,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5765,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2228 75),Z6668,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3043,Z7564,Z3043,Z3043⟩⟩,⟨⟨(R Z747 u11 11),Z5253,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨(R u48 Z2362 48),Z6871,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7730 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1021,Z5405,Z1021,Z1021⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R u113 Z2556 113),Z7100,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,Z5412,Z1028,Z1028⟩,⟨(R (R Z1923 u69 69) u97 97),Z6120,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2604 113),Z7106,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3827,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u9 Z1257 9),Z5618,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2050 48),Z6428,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7450,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z545 75),Z4902,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5773,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2235 75),Z6702,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3049 u121 121),(R Z7580 u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 Z763 75),Z5267,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,⟨(R u112 Z2377 112),(R Z6890 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7741,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5487,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1955,Z6168,Z1955,Z1955⟩,⟨Z2669,Z7146,Z2669,Z2669⟩⟩,⟨⟨Z336,Z3876,Z336,Z336⟩,⟨(R u74 Z1353 74),Z5679,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u9 Z2096 9),(R Z6524 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u57 (R u49 Z2902 49) 57),Z7472,(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨(R Z591 u10 10),Z5035,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1582 32),Z5798,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z6746,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3106 57),Z7612,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5304,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z5970,Z1797,Z1797⟩,⟨(R u112 Z2428 112),Z6964,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,Z7777,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z177,Z3708,Z177,Z177⟩,⟨(R u85 Z1131 85),Z5548,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1978,Z6328,Z1978,Z1978⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7398,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z372,Z4776,Z372,Z372⟩,⟨(R u32 Z1420 32),Z5712,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6576,Z2167,Z2167⟩,⟨Z2965,Z7500,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z637 9),Z5143,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1634 32),Z5824,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2327,(R Z6807 u89 89),Z2327,Z2327⟩,⟨(R Z3153 u121 121),(R Z7695 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z941,Z5353,Z941,Z941⟩,⟨Z1834,Z6022,Z1834,Z1834⟩,⟨(R u48 Z2471 48),Z7009,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,Z7811,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5571,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z6374,Z2021,Z2021⟩,⟨Z2775,Z7418,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z497 74),Z4858,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1482,Z5743,Z1482,Z1482⟩,⟨Z2203,Z6632,Z2203,Z2203⟩,⟨(R u57 Z3002 57),Z7538,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z695,Z5198,Z695,Z695⟩,⟨(R u96 Z1656 96),Z5848,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2343,Z6849,Z2343,Z2343⟩,⟨(R u55 Z3222 55),(R Z7713 u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z989,Z5381,Z989,Z989⟩,⟨Z1867,Z6066,Z1867,Z1867⟩,⟨(R u113 Z2506 113),Z7075,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7848,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3595,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1035,Z5416,Z1035,Z1035⟩,⟨Z1931,Z6132,Z1931,Z1931⟩,⟨(R u113 Z2617 113),(R Z7121 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u9 Z1266 9),Z5634,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2065 112),Z6448,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z7454,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z555 75),Z4920,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1556 96),Z5779,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6710,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3068,(R Z7585 u89 89),Z3068,Z3068⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5280,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1760 u97 97),Z5872,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2387 112),(R Z6935 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,Z7751,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z1114,Z5503,Z1114,Z1114⟩,⟨Z1959,Z6300,Z1959,Z1959⟩,⟨Z2673,Z7153,Z2673,Z2673⟩⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,⟨Z1375,Z5686,Z1375,Z1375⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6532 u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7477,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u75 Z599 75),Z5056,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1602 96),Z5806,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),(R Z6782 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3112 57),Z7617,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z921,Z5309,Z921,Z921⟩,⟨Z1808,(R Z5988 u89 89),Z1808,Z1808⟩,⟨(R u112 Z2432 112),(R Z6982 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,Z7788,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z181,Z3716,Z181,Z181⟩,⟨Z1148,Z5554,Z1148,Z1148⟩,⟨Z1990,Z6342,Z1990,Z1990⟩,⟨Z2749,Z7403,Z2749,Z2749⟩⟩,⟨⟨Z379,Z4789,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5723,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z6592,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2987,(R Z7515 u89 89),Z2987,Z2987⟩⟩,⟨⟨Z660,Z5160,Z660,Z660⟩,⟨(R u96 Z1644 96),Z5828,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,(R Z6830 u89 89),Z2331,Z2331⟩,⟨Z3158,(R Z7699 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5362,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z6030,Z1845,Z1845⟩,⟨(R u112 Z2475 112),Z7019,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,Z7818,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z267,Z3799,Z267,Z267⟩,⟨(R u32 Z1219 32),Z5581,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),Z6392,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2779,(R Z7434 u89 89),Z2779,Z2779⟩⟩,⟨⟨(R u74 Z501 74),Z4868,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1501 85),Z5747,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2217,Z6643,Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z7545,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u74 Z714 74),Z5225,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1723,Z5854,Z1723,Z1723⟩,⟨Z2347,Z6860,Z2347,Z2347⟩,⟨Z3234,(R Z7718 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z993,Z5391,Z993,Z993⟩,⟨Z1871,Z6076,Z1871,Z1871⟩,⟨(R u113 Z2549 113),Z7086,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3617,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1039,Z5459,Z1039,Z1039⟩,⟨Z1941,Z6143,Z1941,Z1941⟩,⟨Z2646,(R Z7126 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨Z1329,Z5649,Z1329,Z1329⟩,⟨(R u112 Z2073 112),(R Z6500 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2887 u119 119),Z7459,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4992,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1560 96),Z5786,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),Z6724,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z7594,Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5287,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5922,Z1765,Z1765⟩,⟨(R u48 Z2403 48),Z6939,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,Z7761,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨(R u85 Z1122 85),Z5508,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,Z6312,Z1969,Z1969⟩,⟨Z2677,Z7161,Z2677,Z2677⟩⟩,⟨⟨(R Z350 u69 69),Z4750,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u75 Z1396 75),Z5698,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2136,Z6544,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7482,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z5069,Z621,Z621⟩,⟨(R u96 Z1606 96),Z5811,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2307,Z6786,Z2307,Z2307⟩,⟨Z3121,Z7631,Z3121,Z3121⟩⟩,⟨⟨Z925,Z5329,Z925,Z925⟩,⟨(R Z1814 u97 97),Z6000,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2436 112),(R Z6986 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,Z7796,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z186,Z3741,Z186,Z186⟩,⟨(R u85 Z1177 85),Z5559,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 Z1996 55),Z6350,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7408,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z400,Z4818,Z400,Z400⟩,⟨(R u96 Z1445 96),Z5729,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z6604,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2993 u121 121),(R Z7520 u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5177,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z5833,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,(R Z6834 u89 89),Z2335,Z2335⟩,⟨Z3184,(R Z7704 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z971,Z5369,Z971,Z971⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z7026,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7824,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3813,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5585,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6406 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2783,(R Z7438 u89 89),Z2783,Z2783⟩⟩,⟨⟨(R u74 Z505 74),Z4877,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1515 u89 89),Z5759,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u75 Z2224 75),Z6652,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3031,Z7550,Z3031,Z3031⟩⟩,⟨⟨Z739,Z5234,Z739,Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5858,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2359 48),Z6866,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3261 u119 119),(R Z7724 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1017,Z5396,Z1017,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6092,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2553 113),Z7097,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1077 85),Z5479,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1950,Z6152,Z1950,Z1950⟩,⟨(R (R Z2652 u50 50) u51 51),Z7136,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3868,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z5661,Z1348,Z1348⟩,⟨Z2083,(R Z6508 u89 89),Z2083,Z2083⟩,⟨Z2892,Z7466,Z2892,Z2892⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5020,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5791,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z6739,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3101,Z7604,Z3101,Z3101⟩⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5942,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),Z6952,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z7768,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z173,Z3668,Z173,Z173⟩,⟨(R u85 Z1127 85),Z5531,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1974,Z6320,Z1974,Z1974⟩,⟨(R u113 Z2712 113),Z7166,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z4760,Z356,Z356⟩,⟨(R u75 Z1406 75),Z5702,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2162 u10 10),Z6564,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z2956 57),(R Z7490 u89 89),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z628,Z5087,Z628,Z628⟩,⟨(R u32 Z1627 32),Z5815,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2315,(R Z6795 u89 89),Z2315,Z2315⟩,⟨Z3141,(R Z7690 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z932 u81 81),Z5334,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨(R u48 Z2458 48),(R Z6991 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,Z7801,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z190,Z3760,Z190,Z190⟩,⟨(R u85 Z1188 85),Z5563,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2010,Z6362,Z2010,Z2010⟩,⟨Z2768,Z7413,Z2768,Z2768⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4848,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1452 96),Z5737,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),Z6622,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2997 u121 121),Z7530,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z680,Z5186,Z680,Z680⟩,⟨(R u96 Z1652 96),Z5837,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,Z6840,Z2339,Z2339⟩,⟨Z3207,(R Z7709 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z983 u81 81),Z5376,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,(R Z6058 u89 89),Z1860,Z1860⟩,⟨(R u112 Z2483 112),Z7035,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3464,Z7831,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z288,Z3820,Z288,Z288⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6416,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 Z2795 55),(R Z7443 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4882,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5766,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,Z6672,Z2229,Z2229⟩,⟨Z3045,Z7565,Z3045,Z3045⟩⟩,⟨⟨Z748,Z5257,Z748,Z748⟩,⟨Z1751,Z5863,Z1751,Z1751⟩,⟨(R u48 Z2363 48),Z6873,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7731 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1023,Z5407,Z1023,Z1023⟩,⟨(R Z1918 u97 97),Z6110,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2557 113),Z7101,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3569,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1029,Z5413,Z1029,Z1029⟩,⟨Z1924,(R Z6126 u89 89),Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R Z7118 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3828,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1258 57),Z5621,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2058 112),Z6432,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7451,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z546 75),Z4903,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1546 96),Z5775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,Z6704,Z2236,Z2236⟩,⟨(R Z3051 u121 121),(R Z7581 u89 89),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u75 Z768 75),Z5269,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1756,Z5869,Z1756,Z1756⟩,⟨(R u112 Z2378 112),Z6894,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7747,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3642,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5490,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1956,Z6294,Z1956,Z1956⟩,⟨Z2670,Z7150,Z2670,Z2670⟩⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨(R Z1355 u89 89),Z5681,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u57 (R u9 Z2099 9) 57),(R Z6526 u89 89),(R u57 (R u9 Z2099 9) 57),(R u57 (R u9 Z2099 9) 57)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7473,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5041,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1599 96),Z5801,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z6747,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z7613,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5305,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z5978,Z1798,Z1798⟩,⟨(R u112 Z2429 112),Z6966,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3373,Z7779,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z1138,Z5549,Z1138,Z1138⟩,⟨(R u55 Z1980 55),Z6330,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7400 u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z374,Z4778,Z374,Z374⟩,⟨(R u32 Z1425 32),Z5713,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z6578,Z2168,Z2168⟩,⟨Z2984,(R Z7512 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨(R u32 Z1636 32),Z5825,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2328,Z6811,Z2328,Z2328⟩,⟨(R Z3154 u121 121),(R Z7696 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5358,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1839,Z6024,Z1839,Z1839⟩,⟨(R u112 Z2472 112),Z7015,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7815,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u32 Z1215 32),Z5573,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),Z6376,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2776,Z7420,Z2776,Z2776⟩⟩,⟨⟨(R u74 Z498 74),Z4860,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1485,Z5744,Z1485,Z1485⟩,⟨Z2206,Z6636,Z2206,Z2206⟩,⟨Z3005,Z7539,Z3005,Z3005⟩⟩,⟨⟨(R Z697 u10 10),Z5203,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1657 96),Z5849,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2344,Z6854,Z2344,Z2344⟩,⟨(R u55 Z3225 55),(R Z7715 u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z990,Z5386,Z990,Z990⟩,⟨Z1868,Z6068,Z1868,Z1868⟩,⟨(R u113 Z2507 113),Z7080,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z7852,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z5417,Z1036,Z1036⟩,⟨Z1932,Z6136,Z1932,Z1932⟩,⟨(R Z2626 u119 119),(R Z7122 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z299,Z3858,Z299,Z299⟩,⟨(R u57 (R u9 Z1270 9) 57),Z5637,(R u57 (R u9 Z1270 9) 57),(R u57 (R u9 Z1270 9) 57)⟩,⟨(R u112 Z2067 112),(R Z6494 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2841 55),Z7455,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R u75 Z556 75),Z4932,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1557 96),Z5780,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z6712,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3074,(R Z7586 u89 89),Z3074,Z3074⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5283,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1761 u97 97),Z5879,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2388 112),Z6936,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,Z7752,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨Z1115,Z5504,Z1115,Z1115⟩,⟨Z1960,(R Z6306 u89 89),Z1960,Z1960⟩,⟨Z2674,Z7155,Z2674,Z2674⟩⟩,⟨⟨(R Z347 u69 69),Z3881,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1383 u11 11),Z5692,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6536,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7478,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R u75 Z600 75),Z5058,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1603 96),Z5807,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6783,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7622,Z3115,Z3115⟩⟩,⟨⟨Z922,Z5311,Z922,Z922⟩,⟨Z1810,Z5992,Z1810,Z1810⟩,⟨(R u112 Z2433 112),(R Z6983 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3382,Z7790,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z182,Z3722,Z182,Z182⟩,⟨(R u55 Z1155 55),Z5555,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u55 Z1991 55),Z6344,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2750,Z7404,Z2750,Z2750⟩⟩,⟨⟨Z380,Z4803,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5724,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),Z6594,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2988,(R Z7516 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5163,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5830,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,(R Z6831 u89 89),Z2332,Z2332⟩,⟨Z3163,(R Z7700 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z967,Z5363,Z967,Z967⟩,⟨Z1846,Z6032,Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z7020,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,Z7820,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3800,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5582,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),Z6396,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2780,(R Z7435 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z502 74),Z4871,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u85 Z1506 85),Z5751,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2218,Z6644,Z2218,Z2218⟩,⟨(R u57 Z3012 57),Z7546,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z721,Z5227,Z721,Z721⟩,⟨(R (R Z1733 u33 33) u50 50),Z5855,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2349 48),Z6862,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3249,(R Z7720 u89 89),Z3249,Z3249⟩⟩,⟨⟨Z999,Z5393,Z999,Z999⟩,⟨Z1873,Z6078,Z1873,Z1873⟩,⟨(R u113 Z2550 113),Z7088,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1040,Z5472,Z1040,Z1040⟩,⟨Z1943,Z6144,Z1943,Z1943⟩,⟨Z2647,(R Z7127 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z310,Z3862,Z310,Z310⟩,⟨(R Z1330 u10 10),Z5651,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),(R Z6502 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2888 u119 119),Z7460,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5001,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z5787,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),Z6728,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z7595,Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5288,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5926,Z1770,Z1770⟩,⟨(R u48 Z2405 48),Z6944,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7762,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3661,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5524,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1971,Z6314,Z1971,Z1971⟩,⟨Z2678,Z7162,Z2678,Z2678⟩⟩,⟨⟨(R Z352 u69 69),Z4752,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u75 Z1403 75),Z5699,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2144,Z6548,Z2144,Z2144⟩,⟨(R u57 Z2950 57),Z7486,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z622,Z5071,Z622,Z622⟩,⟨(R u96 Z1607 96),Z5812,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,Z6787,Z2312,Z2312⟩,⟨(R u57 Z3124 57),Z7632,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z927,Z5330,Z927,Z927⟩,⟨(R Z1815 u97 97),Z6002,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2437 112),(R Z6987 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,Z7797,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,⟨Z1180,Z5560,Z1180,Z1180⟩,⟨(R u55 Z1997 55),Z6352,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7409,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z4822,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5730,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z6608,Z2179,Z2179⟩,⟨(R Z2994 u121 121),(R Z7521 u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5183,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5834,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,(R Z6836 u89 89),Z2336,Z2336⟩,⟨Z3189,(R Z7705 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z972,Z5370,Z972,Z972⟩,⟨Z1852,Z6048,Z1852,Z1852⟩,⟨(R u112 Z2480 112),Z7028,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,Z7825,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z284,Z3816,Z284,Z284⟩,⟨(R u96 Z1236 96),Z5586,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6408 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2784,(R Z7439 u89 89),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4878,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5760,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2226,Z6656,Z2226,Z2226⟩,⟨Z3032,Z7551,Z3032,Z3032⟩⟩,⟨⟨Z740,Z5242,Z740,Z740⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5859,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6867,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3262 u119 119),(R Z7725 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1018,Z5399,Z1018,Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6094,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1083 85),Z5480,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨Z2659,Z7138,Z2659,Z2659⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨(R u74 Z1349 74),Z5668,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2084,(R Z6510 u89 89),Z2084,Z2084⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7468,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z565,Z5024,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5792,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),Z6740,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3103,Z7605,Z3103,Z3103⟩⟩,⟨⟨Z894,Z5297,Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5954,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6958,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z7769,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,⟨(R u85 Z1128 85),Z5537,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1975,Z6322,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7170,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z4767,Z357,Z357⟩,⟨(R Z1408 u89 89),Z5704,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2164,Z6568,Z2164,Z2164⟩,⟨Z2958,Z7492,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z630 9),Z5092,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1628 32),Z5816,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2317,Z6798,Z2317,Z2317⟩,⟨Z3145,(R Z7691 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R Z933 u81 81),Z5336,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1821,Z6012,Z1821,Z1821⟩,⟨(R u48 Z2461 48),Z6994,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,Z7802,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z191,Z3761,Z191,Z191⟩,⟨Z1191,Z5564,Z1191,Z1191⟩,⟨Z2014,Z6364,Z2014,Z2014⟩,⟨Z2770,Z7414,Z2770,Z2770⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4850,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1456 96),Z5738,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6624,Z2183,Z2183⟩,⟨Z2998,Z7531,Z2998,Z2998⟩⟩,⟨⟨(R Z692 u10 10),Z5189,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1653 96),Z5842,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2340,Z6841,Z2340,Z2340⟩,⟨Z3208,(R Z7710 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R Z985 u81 81),Z5377,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1863,(R Z6060 u89 89),Z1863,Z1863⟩,⟨(R u112 Z2484 112),(R Z7071 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z7832,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3821,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5608,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6420,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 Z2796 55),Z7444,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4888,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5767,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2230 75),Z6680,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3046 u121 121),Z7566,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z749 u11 11),Z5263,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1752,Z5864,Z1752,Z1752⟩,⟨(R u48 Z2364 48),Z6875,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7732 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1024,Z5408,Z1024,Z1024⟩,⟨(R (R Z1919 u69 69) u97 97),Z6112,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2558 113),Z7102,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37086 ok37086)
