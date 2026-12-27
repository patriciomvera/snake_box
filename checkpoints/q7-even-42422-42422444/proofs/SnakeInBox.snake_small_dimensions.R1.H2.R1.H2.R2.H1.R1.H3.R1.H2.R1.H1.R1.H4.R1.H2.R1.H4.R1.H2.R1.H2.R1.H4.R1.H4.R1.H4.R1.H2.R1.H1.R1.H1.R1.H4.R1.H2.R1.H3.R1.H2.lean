import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s27295 : Store4 := (node (node (node (node (node (node (lf 1220745) (lf 3473791) (lf 1220745) (lf 1220745)) (node (lf 9002857885867424759956) (lf 9150666024534118629430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 135249863294996) (lf 134705007206549) (lf 134705007206549)) (lf 66528440295481)) (node (node (lf 14429905055) (lf 8855364980474223640600) (lf 14429905055) (lf 14429905055)) (node (lf 9224218816401005428890) (lf 9298276037806919712880) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356763) (lf 111062620389426) (lf 138003676356763) (lf 138003676356763)) (lf 140204578889919)) (node (node (lf 29140078370853) (lf 9372080982320913285148) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 15838748780) (lf 46734412161093) (lf 46734412161093)) (lf 1777825) (lf 3260709)) (node (node (lf 97318524510351) (lf 9371900844932887904296) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920488879407095882) (lf 16375677044) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 13503584176538449985582) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 9371648630159615164432) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515577) (lf 9150566947541339553850) (lf 1515577) (lf 1515577)) (node (lf 16577667287) (lf 127553684439066) (lf 16577667287) (lf 16577667287)) (lf 69827377979483)) (node (node (lf 1269787) (lf 6715371533333206204444) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1056780) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 115462277578826) (lf 14832853205) (lf 14832853205)) (lf 2105585)) (node (node (lf 128105521160357) (lf 7896107270340352737310) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416069) (lf 1157552658992398378) (lf 5436416069) (lf 5436416069)) (lf 1621361843598065704) (lf 3277107)) (node (node (lf 3288702993) (lf 9371864818334892130348) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 882795691481792524) (lf 5436448841) (lf 5436448841)) (lf 132507192107241) (lf 3260771))) (node (node (node (lf 927837191354318991) (lf 8855337954478412857360) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622825) (lf 8855419050058031251528) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 107763145932836) (lf 16711885015) (lf 16711885015)) (lf 140204578660539)) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 10335821850) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 135255500439656) (lf 6376054815) (lf 6376054815)) (lf 3375377)) (node (node (lf 1342130966965370923) (lf 6715398561528040243240) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 58829174317131) (lf 1157555960211685458) (lf 58829174317131) (lf 58829174317131)) (lf 8255266891) (lf 3178821)) (node (node (lf 32439284441139) (lf 7600959373956556062766) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 1044928579017981964) (lf 50033618231379) (lf 50033618231379)) (lf 68727329169461) (lf 3457393))) (node (node (node (lf 1243039678521868309) (lf 7822131139562495524888) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 138001394393259) (lf 9372081009808703979598) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694811) (lf 8781713118765142343716) (lf 67626072694811) (lf 67626072694811)) (lf 139105067180253)) (node (node (lf 10671579279) (lf 9298059818845317169180) (lf 10671579279) (lf 10671579279)) (node (lf 1564861) (lf 11945787425) (lf 1564861) (lf 1564861)) (node (lf 778273) (lf 7748542331546732412970) (lf 778273) (lf 778273)) (lf 3244315)) (node (node (lf 97318390292645) (lf 8855274917277769089064) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 9933226004) (lf 59928551710733) (lf 59928551710733)) (lf 139104396091597) (lf 3260747)) (node (node (lf 93091568025198314593337364) (lf 9371765743541136310324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045637) (lf 15838855276) (lf 64327672045637) (lf 64327672045637)) (lf 69826975031351) (lf 3187075)))) (node (node (node (node (lf 1613973) (lf 6198790635077291409424) (lf 1613973) (lf 1613973)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 9002776801278559600660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 113643749955257345633878072)) (node (node (lf 117659959279768) (lf 8855401009271242670104) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107771) (lf 141303082745889) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 130853829984306) (lf 138003407790235) (lf 138003407790235)) (lf 9445881521099734106334)) (node (node (lf 160532187676709) (lf 7822176178857304195102) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521434181) (lf 15972966510) (lf 178126521434181) (lf 178126521434181)) (lf 2900074) (lf 3457321)) (node (node (lf 131404458746027) (lf 9371909852132142661672) (lf 131404458746027) (lf 131404458746027)) (node (lf 131406606491851) (lf 1071950178930245674) (lf 131406606491851) (lf 131406606491851)) (lf 132507191861423) (lf 3293535))) (node (node (node (lf 42334217707533) (lf 7600815242275805528080) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 9298239979323086733370) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 135250265948186) (lf 1777753) (lf 1777753)) (lf 68727731871803)) (node (node (lf 50031738740763) (lf 7895963154052764991516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 141303619682316) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 134153975529546) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 1044936280432255140) (lf 9298086841542593069086) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107132035269) (lf 1157562554597195818) (lf 128107132035269) (lf 128107132035269)) (lf 16712016073) (lf 3359031)) (node (node (lf 7583703057) (lf 9372026947921477763116) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 11945787404) (lf 7583965201) (lf 7583965201)) (lf 132507057856721) (lf 3211625))) (node (node (node (lf 1225023082331373585) (lf 9298086833846011674640) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 33539064487979) (lf 9372062992111659581512) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 129753378816036) (lf 14564368537) (lf 14564368537)) (lf 139654822838458)) (node (node (lf 85837127663781805736280084) (lf 7896026204447548293148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 1157536165243994138) (lf 17114325175) (lf 17114325175)) (node (lf 105785658223678075989245982) (lf 135255768875116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522833)) (node (node (lf 12483674283) (lf 8043564134837543878696) (lf 12483674283) (lf 12483674283)) (node (lf 1486246157188956235) (lf 1157559260223012968) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 68727060930667) (lf 3293509)) (node (node (lf 102816619602099) (lf 9298059828740921819182) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 738675010813853722) (lf 120410953392339) (lf 120410953392339)) (lf 1675407238955171892) (lf 3178869))) (node (node (node (lf 117108525703317) (lf 7379481339386699038744) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610995) (lf 9298239993616737894484) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584816600607743361050) (lf 9224471005331995918372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445872513900345131196)) (node (node (lf 14966579343) (lf 8855364982673246896156) (lf 14966579343) (lf 14966579343)) (node (lf 2105535) (lf 13154394180) (lf 2105535) (lf 2105535)) (node (lf 663585) (lf 8781596028473365381162) (lf 663585) (lf 663585)) (lf 3375389)) (node (node (lf 130304812884139) (lf 8855337967672552390696) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793849541) (lf 1044919785072951322) (lf 121509793849541) (lf 121509793849541)) (lf 138554573168812) (lf 3162451)) (node (node (lf 134702591025331) (lf 8855337975369133785142) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 16778379386) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1684415537855774774) (lf 3309947)))) (node (node (node (node (lf 11342585993) (lf 9297843639466133225488) (lf 11342585993) (lf 11342585993)) (node (lf 1396180759832100919) (lf 8043699252721969889338) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1761367) (lf 7453223280784909303834) (lf 1761367) (lf 1761367)) (lf 136905641238745)) (node (node (lf 1261056277933719577) (lf 9372026936926361485336) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107757) (lf 1114241) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 111063828348996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473)) (node (node (lf 12148121765) (lf 9371729702649489375262) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 16510099574) (lf 14295867589) (lf 14295867589)) (lf 16510730472) (lf 3244331)) (node (node (lf 1071961176731410602) (lf 9372026945722454507560) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1071978771065200842) (lf 1163276) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 140203773255855) (lf 3440993))) (node (node (node (lf 1207006484530069517) (lf 9371720687753653223440) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639529) (lf 7822347338732888768584) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 8781415875692177211418) (lf 5973385289) (lf 5973385289)) (lf 67627146502203)) (node (node (lf 1270064576834289691) (lf 7895981168451274506268) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309039) (lf 1163393) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 129756465823826) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 8560118009301034107016) (lf 9298113863140357341214) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044953874766045380) (lf 1157552660737228868) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1117024664621220008) (lf 3350935)) (node (node (lf 16174686383) (lf 7822239238048180518958) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 15570108428) (lf 14027448465) (lf 14027448465)) (lf 9445818464107210014896) (lf 3342701))) (node (node (node (lf 114910844559497) (lf 9298122862643030704144) (lf 114910844559497) (lf 114910844559497)) (node (lf 67623924949035) (lf 9372062994310682837068) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150562459341049888920) (lf 137449960325156) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 68727329366077)) (node (node (lf 8117414157133615939732) (lf 7379535384781250838556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516153) (lf 1157559254988521498) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 137454926381166) (lf 14967070879) (lf 14967070879)) (lf 3326229)) (node (node (lf 33538124898341) (lf 7379517376979811090472) (lf 33538124898341) (lf 33538124898341)) (node (lf 119860593524939) (lf 1157562559026380908) (lf 119860593524939) (lf 119860593524939)) (lf 68727060930637) (lf 3375433)) (node (node (lf 12483739827) (lf 8855392014166615818286) (lf 12483739827) (lf 12483739827)) (node (lf 14631485651) (lf 1107975677817045028) (lf 14631485651) (lf 14631485651)) (lf 138555110105268) (lf 3211639))) (node (node (node (lf 12147990677) (lf 7600959361861928157208) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 9371927891819419615318) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 115460130095146) (lf 138003542139083) (lf 138003542139083)) (lf 2089087)) (node (node (lf 270365) (lf 8855392004271011168284) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 17248632906) (lf 1515697) (lf 1515697)) (lf 1827025) (lf 3359007)) (node (node (lf 1062946280693907620) (lf 7822347321140702724136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629957) (lf 11409621034) (lf 130306960629957) (lf 130306960629957)) (lf 1957999) (lf 3293523)) (node (node (lf 134702322573477) (lf 7822347328837284118582) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785989) (lf 97866467393556) (lf 121510330785989) (lf 121510330785989)) (lf 136905775308983) (lf 3441021)))) (node (node (node (node (lf 13490266249) (lf 7822122127965194256400) (lf 13490266249) (lf 13490266249)) (node (lf 16577405111) (lf 9298086856935755857978) (lf 16577405111) (lf 16577405111)) (node (lf 7986733143) (lf 97866870046746) (lf 7986733143) (lf 7986733143)) (lf 9445854497302006923448)) (node (node (lf 14563877013) (lf 7895918118056491204636) (lf 14563877013) (lf 14563877013)) (node (lf 12685107357) (lf 141303082975340) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 130855037943876) (lf 8389369941) (lf 8389369941)) (lf 1056881)) (node (node (lf 57728185999397) (lf 8855256897381701435422) (lf 57728185999397) (lf 57728185999397)) (node (lf 712777) (lf 16778272890) (lf 712777) (lf 712777)) (lf 62129453998121) (lf 3457325)) (node (node (lf 3288719401) (lf 7527109346167288709164) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 1098959680723648524) (lf 5436465229) (lf 5436465229)) (lf 62129722695729) (lf 3539297))) (node (node (node (lf 113811198828687) (lf 9371783738148436525072) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639129) (lf 8855392028460266979400) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 9224281848650087874586) (lf 5973286937) (lf 5973286937)) (lf 13946306040904549089338)) (node (node (lf 119857371906203) (lf 7895990175650529263644) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341871) (lf 1157540562887917588) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 137453047332946) (lf 6376087631) (lf 6376087631)) (lf 3244301)) (node (node (lf 58827831894059) (lf 9371927861033094037534) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044953874766045320) (lf 1157554860163170378) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7315742763) (lf 3473729)) (node (node (lf 11879653521) (lf 7600896323561772761134) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 16509747212) (lf 16174948553) (lf 16174948553)) (lf 2007157) (lf 3309935))) (node (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 9298122896727891165262) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626341195859) (lf 9076707901557701165092) (lf 67626341195859) (lf 67626341195859)) (lf 114852675792889672121417788)) (node (node (lf 1288063580436160538) (lf 7600959364060951412764) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 1056825) (lf 17248321572) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 7231925411090868355114) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 59927477723179) (lf 9297978760649094119464) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 1114124) (lf 1679437) (lf 1679437)) (lf 13429788193594314408012) (lf 3539273)) (node (node (lf 29140480991253) (lf 9150666020136072118318) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 13154500676) (lf 64327135158341) (lf 64327135158341)) (lf 2023543) (lf 3424633))) (node (node (node (lf 954862087519273109) (lf 9298059816646293913624) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7010609527555859234970) (lf 9372081014206750490710) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003676356819) (lf 134151828045866) (lf 138003676356819) (lf 138003676356819)) (lf 115457138711704186097745982)) (node (node (lf 1319069) (lf 9371909845535072895004) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 15570108449) (lf 2105521) (lf 2105521)) (lf 1810641) (lf 3490079)) (node (node (lf 1433647) (lf 9371873823335123632168) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 14093975634) (lf 1695823) (lf 1695823)) (lf 69826438094895) (lf 3424597)) (node (node (lf 134702859460757) (lf 8855392018564662329398) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319253) (lf 127553281785876) (lf 134704470319253) (lf 134704470319253)) (lf 1144050661371592886) (lf 3359103))))) (node (node (node (node (node (lf 1351817) (lf 3506559) (lf 1351817) (lf 1351817)) (node (lf 9002839869819446395028) (lf 9298239977124063477814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 137448886583316) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445950943320)) (node (node (lf 12215107736) (lf 7896161310237346398232) (lf 12215107736) (lf 12215107736)) (node (lf 9224227823600260169882) (lf 9372063014101892137072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 115460666966066) (lf 138003407855819) (lf 138003407855819)) (lf 140204578824415)) (node (node (lf 1315079681447624741) (lf 6420223629252828135454) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 17248911468) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105553) (lf 3309861)) (node (node (lf 131403519221931) (lf 8043744278822639026216) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967755) (lf 16509894774) (lf 131405666967755) (lf 131405666967755)) (lf 17114734831) (lf 3359067))) (node (node (node (lf 900812294652559497) (lf 6198817656675055681552) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655861) (lf 9298140900131284402234) (lf 3825655861) (lf 3825655861)) (node (lf 14967038163) (lf 129752707727386) (lf 14967038163) (lf 14967038163)) (lf 69827377979451)) (node (node (lf 32437673631771) (lf 7379454319987958022172) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 2105356) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 127556905664586) (lf 14832853197) (lf 14832853197)) (lf 3187075)) (node (node (lf 128104447385737) (lf 8855337962174994251806) (lf 128104447385737) (lf 128104447385737)) (node (lf 5973286981) (lf 1157554858015686698) (lf 5973286981) (lf 5973286981)) (lf 16712081641) (lf 3309875)) (node (node (lf 7583703085) (lf 8043708252224643252268) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 1044925280483049484) (lf 7583965261) (lf 7583965261)) (lf 132507192107217) (lf 3309923))) (node (node (node (lf 113261375897743) (lf 9298059812248247402512) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622809) (lf 9150566955237920948296) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 111061680865316) (lf 14564384921) (lf 14564384921)) (lf 139654890217690)) (node (node (lf 15944730714125) (lf 7822230220953321111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 17248239642) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 137454523727976) (lf 8523604047) (lf 8523604047)) (lf 3440913)) (node (node (lf 102816082665643) (lf 6862972514117985091624) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 1157559258746617938) (lf 58829979639883) (lf 58829979639883)) (lf 8255266859) (lf 3195205)) (node (node (lf 168228903354419) (lf 7822320302841473335342) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823237144659) (lf 1098976173398310924) (lf 185823237144659) (lf 185823237144659)) (lf 1675407239156768852) (lf 3482023))) (node (node (node (lf 1243039680132513813) (lf 8855193843688383250456) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393243) (lf 8855401042256591503444) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 9224434976534976888868) (lf 67626072629275) (lf 67626072629275)) (lf 139105067180221)) (node (node (lf 105014032031887) (lf 9371864809538799108124) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 11946696754) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 8560199070791429079082) (lf 761945) (lf 761945)) (lf 3277083)) (node (node (lf 130304007577771) (lf 9150422822457658785832) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 738675010411200538) (lf 59928551661581) (lf 59928551661581)) (lf 132507057627309) (lf 3293515)) (node (node (lf 93091568025198314593222676) (lf 9371864822732938641460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 15973073006) (lf 64327135043605) (lf 64327135043605)) (lf 1684415537923154006) (lf 3219847)))) (node (node (node (node (lf 1613989) (lf 7379382255796850196496) (lf 1613989) (lf 1613989)) (node (lf 65424767508531) (lf 8855337977568157040698) (lf 65424767508531) (lf 65424767508531)) (node (lf 9002984002601856041108) (lf 7453367392674450538516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905775554793)) (node (node (lf 14362787998) (lf 9298122867041077215256) (lf 14362787998) (lf 14362787998)) (node (lf 4094074925) (lf 17248092172) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 134152364916786) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099733975230)) (node (node (lf 99517413531813) (lf 7895963155152276619294) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466949) (lf 17248927854) (lf 178126521466949) (lf 178126521466949)) (lf 1958121) (lf 3522857)) (node (node (lf 131403384971407) (lf 8855419032465845207080) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439694991) (lf 1107978975949275178) (lf 122609439694991) (lf 122609439694991)) (lf 17114718415) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 7822176171160722800656) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 9372062984415078187066) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 137449289236506) (lf 5973401685) (lf 5973401685)) (lf 69827243630683)) (node (node (lf 1270046982769180699) (lf 9297915703657241051164) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341815) (lf 141304022384652) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 135253487173706) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 1044931881915941000) (lf 9371873817837565493278) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668906181) (lf 1157552659529269298) (lf 128107668906181) (lf 128107668906181)) (lf 16712016041) (lf 3424567)) (node (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 13153894412) (lf 14027448525) (lf 14027448525)) (lf 132507057856689) (lf 3178861))) (node (node (node (lf 10035389090458612408332) (lf 7896161305839299887120) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 34638576115755) (lf 9372081006510169096264) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 130852890460196) (lf 16711885001) (lf 16711885001)) (lf 2072701)) (node (node (lf 85837127663781805736230924) (lf 8855256896282189807644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 1157540563290570778) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 137454792163436) (lf 14967070935) (lf 14967070935)) (lf 3178773)) (node (node (lf 1417261) (lf 8855220874082240544808) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972619) (lf 1157562558757945448) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 68726792478797) (lf 3342661)) (node (node (lf 102266796671155) (lf 8855364992568851546158) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130461395) (lf 10335928346) (lf 119861130461395) (lf 119861130461395)) (lf 136905641074869) (lf 3277173))) (node (node (node (lf 12147957909) (lf 8855256894083166552088) (lf 12147957909) (lf 12147957909)) (node (lf 105015911211163) (lf 9372026969911710318676) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 97867943788586) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345000124)) (node (node (lf 122608365592719) (lf 9298086840443081441308) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548473) (lf 17248583748) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 9002956957358282653738) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391773)) (node (node (lf 130304007577765) (lf 9298059825442386935848) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 11006967844) (lf 130305886871749) (lf 130305886871749)) (lf 131957301805228) (lf 3195219)) (node (node (lf 103915996995749) (lf 9150485880549023481910) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 84672327663636) (lf 119311307530437) (lf 119311307530437)) (lf 17114800375) (lf 3375485)))) (node (node (node (node (lf 13490069641) (lf 6198808649475800924176) (lf 13490069641) (lf 13490069641)) (node (lf 1396180759832092722) (lf 9298077849736501100602) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 7986683991) (lf 7748371185964799000602) (lf 7986683991) (lf 7986683991)) (lf 136905641238713)) (node (node (lf 10330573028833030774804) (lf 9372080980121890029592) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 2105480) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 115461874925636) (lf 6241869909) (lf 6241869909)) (lf 1056895)) (node (node (lf 98967590600869) (lf 7379517371482252951582) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924391109) (lf 16509837430) (lf 116561924391109) (lf 116561924391109)) (lf 1908841) (lf 3260715)) (node (node (lf 1071961176731410574) (lf 9372062974519473537064) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 999913480378728590) (lf 738671705165299724) (lf 999913480378728590) (lf 999913480378728590)) (lf 1144046262788145326) (lf 3473761))) (node (node (node (lf 1207006484530167821) (lf 7379481334988652527632) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639513) (lf 8855365006862502707272) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 9002776804577094483994) (lf 8120901717) (lf 8120901717)) (lf 13946306041455445885018)) (node (node (lf 120409073885339) (lf 9371720694350722990108) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 2105486) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 130855977467986) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 1400875) (lf 8855401012569777553438) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 1157554859760517188) (lf 972891882211803272) (lf 972891882211803272)) (lf 7449976939) (lf 3375425)) (node (node (lf 11879686313) (lf 8855256906177794457646) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 15838576652) (lf 14027432137) (lf 14027432137)) (lf 9445818464107209818288) (lf 3211631))) (node (node (node (lf 936845490254913678) (lf 9298239956233342550032) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 67623924949019) (lf 9372081008709192351820) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 7748542328248197529636) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804)) (node (node (lf 990895282853224602) (lf 7822257242551085383708) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516129) (lf 1157562553523453978) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 135256305746036) (lf 14967038159) (lf 14967038159)) (lf 3375385)) (node (node (lf 24741897609229) (lf 7822239234749645635624) (lf 24741897609229) (lf 24741897609229)) (node (lf 13826097355) (lf 1157560360137310318) (lf 13826097355) (lf 13826097355)) (lf 68727060930605) (lf 3424585)) (node (node (lf 1482805) (lf 9371900848231422787630) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1125990076326559780) (lf 1744981) (lf 1744981)) (lf 136355885252788) (lf 3252619))) (node (node (node (lf 14295474325) (lf 7822320290746845429784) (lf 14295474325) (lf 14295474325)) (node (lf 138001260109995) (lf 9150666042126304673878) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 127554758180906) (lf 121510733373595) (lf 121510733373595)) (lf 69827243729007)) (node (node (lf 270361) (lf 9371900838335818137628) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 14093533217) (lf 1515681) (lf 1515681)) (lf 2105567) (lf 3408159)) (node (node (lf 1062952877965025450) (lf 7896134297435675148328) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 990906280989769924) (lf 11946491954) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826572574799) (lf 3342675)) (node (node (lf 134702322573461) (lf 8855364996966898057270) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206611) (lf 107762072190996) (lf 134705007206611) (lf 134705007206611)) (lf 17114783959) (lf 3473789)))) (node (node (node (node (lf 92919001391241) (lf 7895909104260166680592) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819292339) (lf 9371873833230728282170) (lf 12819292339) (lf 12819292339)) (node (lf 12618104422856315822162) (lf 107762474844186) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 9445854496202495295672)) (node (node (lf 12416393353) (lf 8855148809891132719132) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 141303619846260) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 134153572876356) (lf 6241820701) (lf 6241820701)) (lf 2105599)) (node (node (lf 1333122668064800809) (lf 9297978755151535980574) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 712783) (lf 17249026170) (lf 712783) (lf 712783)) (lf 66527500509225) (lf 3359023)) (node (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 10334978060) (lf 5436465225) (lf 5436465225)) (lf 111225898279995991998988336) (lf 3162467))) (node (node (node (lf 95668115996815) (lf 7600959357463881646096) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622839) (lf 9298113886230101524552) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 9224443978236673507354) (lf 8120901657) (lf 8120901657)) (lf 140204713140443)) (node (node (lf 981886983952629915) (lf 8855220867485170778140) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 1157552657516003348) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 129757942218856) (lf 8523604059) (lf 8523604059)) (lf 3260685)) (node (node (lf 1342104577880981547) (lf 9298239963929923944478) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8560262142083443753096) (lf 1157555959674814538) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8255299691) (lf 3506497)) (node (node (lf 16174686377) (lf 8855274920576303972398) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 16778215436) (lf 14027399313) (lf 14027399313)) (lf 68727597867093) (lf 3375473))) (node (node (node (lf 46731190542357) (lf 7822122132363240767512) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 8855419053356566134862) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626341195803) (lf 9224281854147646013476) (lf 67626341195803) (lf 67626341195803)) (lf 114852675792886373586534460)) (node (node (lf 10551960982613844549658) (lf 7822320292945868685340) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 401441) (lf 1157559255659610148) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 7748515309948968140842) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 59926403964941) (lf 9371765736944066543656) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 107761266884620) (lf 44535388921925) (lf 44535388921925)) (lf 13429788193594314407980) (lf 3162443)) (node (node (lf 64324987412517) (lf 9298239972726016966702) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 13557153866) (lf 46734814781461) (lf 46734814781461)) (lf 69827109511255) (lf 3449251))) (node (node (node (lf 12282224793) (lf 9371864807339775852568) (lf 12282224793) (lf 12282224793)) (node (lf 9224227824150620029098) (lf 9150666044325327929434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066907) (lf 135251339690026) (lf 122610245066907) (lf 122610245066907)) (lf 115457138711701987074490430)) (node (node (lf 1319065) (lf 9371927859933582409756) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 15570313320) (lf 2105505) (lf 2105505)) (lf 2105565) (lf 3522847)) (node (node (lf 61026184060971) (lf 7896161319033439420456) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436465227) (lf 15570370664) (lf 5436465227) (lf 5436465227)) (lf 13503584177088541573198) (lf 3473749)) (node (node (lf 134702322458773) (lf 9298113876334496874550) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 129752305074196) (lf 134704738771141) (lf 134704738771141)) (lf 2039929) (lf 3383707))))) (node (node (node (node (node (lf 1613961) (lf 3539327) (lf 1613961) (lf 1613961)) (node (lf 9002857884217955877012) (lf 9372026953419035902006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 7231889370199221420052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643749955258445950943288)) (node (node (lf 14362591384) (lf 8855392002071987912728) (lf 14362591384) (lf 14362591384)) (node (lf 4094124085) (lf 9372081028500401651824) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 127555295051826) (lf 120410684874907) (lf 120410684874907)) (lf 140204578824383)) (node (node (lf 160531650773029) (lf 7379454321087469649950) (lf 160531650773029) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 15972810785) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1712289) (lf 3326245)) (node (node (lf 131403519221903) (lf 8855401018067335692328) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 16778330234) (lf 114912858300559) (lf 114912858300559)) (lf 16175194319) (lf 3391835))) (node (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655849) (lf 9371927876426256826426) (lf 3825655849) (lf 3825655849)) (node (lf 16577650899) (lf 130852219371546) (lf 16577650899) (lf 16577650899)) (lf 68727732002907)) (node (node (lf 50029859676187) (lf 7600815248872875294748) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 141302814277644) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 129755928952906) (lf 16980353243) (lf 16980353243)) (lf 3252619)) (node (node (lf 128104984289417) (lf 9298059819944828796958) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047028805) (lf 1157555957527330858) (lf 7047028805) (lf 7047028805)) (lf 16175145161) (lf 3326259)) (node (node (lf 3288670225) (lf 7896161321232462676012) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1098968476816801804) (lf 7583965257) (lf 7583965257)) (lf 132507192107185) (lf 3342691))) (node (node (node (lf 1187857) (lf 9371864802941729341456) (lf 1187857) (lf 1187857)) (node (lf 9150418326558640242840) (lf 9298239987019668127816) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 115459727441956) (lf 14564368585) (lf 14564368585)) (lf 139654890217658)) (node (node (lf 33537051025429) (lf 7896017197248293535772) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 1157518573057687578) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 130857722298476) (lf 6375989279) (lf 6375989279)) (lf 3457297)) (node (node (lf 11678351531) (lf 7379481348182792060968) (lf 11678351531) (lf 11678351531)) (node (lf 1486237360290627659) (lf 1157554862176436328) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 7181262891) (lf 3227973)) (node (node (lf 168229171789875) (lf 8855337970971087274030) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505580115) (lf 9933275156) (lf 185823505580115) (lf 185823505580115)) (lf 1675407239156768820) (lf 3506545))) (node (node (node (lf 10537345173) (lf 9297915701458217795608) (lf 10537345173) (lf 10537345173)) (node (lf 105015911276715) (lf 9298122900026426048596) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 9224443983734231646244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104664527069)) (node (node (lf 122606218076303) (lf 7822347314543632957468) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 17248436274) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 8707773023381373927466) (lf 761937) (lf 761937)) (lf 3293467)) (node (node (lf 103915460059301) (lf 7600959370658021179432) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 10335879194) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965) (lf 3342667)) (node (node (lf 101716973740197) (lf 9372026952319524274228) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 16375726196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1684415537923153974) (lf 3244411)))) (node (node (node (node (lf 107763146588296) (lf 7600743184681767469072) (lf 107763146588296) (lf 107763146588296)) (node (lf 65425170161715) (lf 9150485882748046737466) (lf 65425170161715) (lf 65425170161715)) (node (lf 9003002017000365523092) (lf 9002920916466635718676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775554777)) (node (node (lf 1253401) (lf 9371909843336049639448) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 141297177395220) (lf 8389107765) (lf 8389107765)) (node (lf 8191345281055680184474) (lf 135251876560946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881521099197104318)) (node (node (lf 11611218085) (lf 8855193846986918133790) (lf 11611218085) (lf 11611218085)) (node (lf 117111747322053) (lf 17248977012) (lf 117111747322053) (lf 117111747322053)) (lf 2023657) (lf 3162411)) (node (node (lf 131404458745999) (lf 9150566937645734903848) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 1044932979212484658) (lf 131405532717199) (lf 131405532717199)) (lf 17114718383) (lf 3375457))) (node (node (node (lf 1206988891270283277) (lf 7895963147455695224848) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639541) (lf 9372080998813587701818) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 7231889373497756303386) (lf 5973401673) (lf 5973401673)) (lf 69827243630651)) (node (node (lf 1270064574955225115) (lf 9371702679952213475356) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341807) (lf 1163297) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 137452510462026) (lf 14832803997) (lf 14832803997)) (lf 3416479)) (node (node (lf 1044936279962452104) (lf 7896161313535881281566) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 1157559256599134258) (lf 128106595131529) (lf 128106595131529)) (lf 15638012073) (lf 3522871)) (node (node (lf 11879702697) (lf 6863008546213539004462) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 13556596748) (lf 14027448521) (lf 14027448521)) (lf 132507057660081) (lf 3244397))) (node (node (node (lf 97316511015049) (lf 8855391997673941401616) (lf 97316511015049) (lf 97316511015049)) (node (lf 67624193450027) (lf 9371900864724097204300) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564270233) (lf 134151425392676) (lf 14564270233) (lf 14564270233)) (lf 68727732084845)) (node (node (lf 846764701413228692) (lf 9297978754052024352796) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 17114325167) (lf 1157554856941944858) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 134156391448686) (lf 14967070927) (lf 14967070927)) (lf 3277077)) (node (node (lf 26941055131685) (lf 9297942731852075089960) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 1157555961956515948) (lf 120410416455883) (lf 120410416455883)) (lf 68726792478765) (lf 3211591)) (node (node (lf 12215287987) (lf 9150512897748741242926) (lf 12215287987) (lf 12215287987)) (node (lf 14363033811) (lf 11007016996) (lf 14363033811) (lf 14363033811)) (lf 139104664330421) (lf 3309941))) (node (node (node (lf 14295441557) (lf 9371765728147973521432) (lf 14295441557) (lf 14295441557)) (node (lf 138001528610987) (lf 9372081013107238862932) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139091) (lf 107763548586026) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513899808129212)) (node (node (lf 8191210140627843104910) (lf 9371873816738053865500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 13556596769) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 9224254840246463135794) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 130304812884133) (lf 9371846801737359360040) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629963) (lf 882795696045457444) (lf 130306960629963) (lf 130306960629963)) (lf 138554371571884) (lf 3227987)) (node (node (lf 134702859460787) (lf 9371846809433940754486) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 90169885884436) (lf 134704738771155) (lf 134704738771155)) (lf 16712130775) (lf 3391869)))) (node (node (node (node (lf 11342651529) (lf 7379400270195359711248) (lf 11342651529) (lf 11342651529)) (node (lf 12416639155) (lf 8043708259921224646714) (lf 12416639155) (lf 12416639155)) (node (lf 65427317907539) (lf 9224110711864247484442) (lf 65427317907539) (lf 65427317907539)) (lf 136905641107641)) (node (node (lf 10268876937) (lf 6715326497336932417564) (lf 10268876937) (lf 10268876937)) (node (lf 12685107381) (lf 141300398620740) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 127556503011396) (lf 6241869901) (lf 6241869901)) (lf 1056893)) (node (node (lf 1384489) (lf 7600878300367170224158) (lf 1384489) (lf 1384489)) (node (lf 5839118409) (lf 17248993398) (lf 5839118409) (lf 5839118409)) (lf 66528037642313) (lf 3309867)) (node (node (lf 1450033) (lf 9372080988917983051816) (lf 1450033) (lf 1450033)) (node (lf 1071978771065200782) (lf 9932275724) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 1974385) (lf 3490145))) (node (node (node (lf 113810124972175) (lf 8855220860888101011472) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 9298086864632337252424) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 7231925402294775332890) (lf 5973385241) (lf 5973385241)) (lf 13946306041455445884986)) (node (node (lf 120409073901723) (lf 7379481341585722294300) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 10805739540) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 134154512400466) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 32438747504683) (lf 9298122870339612098590) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249731208) (lf 1157540566511796298) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8255283307) (lf 3408193)) (node (node (lf 11879686289) (lf 9297978763947629002798) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 15972810764) (lf 16174948557) (lf 16174948557)) (lf 9445818464106941382832) (lf 3244399))) (node (node (node (lf 936845490254913672) (lf 9372026932528314974224) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 67623924883483) (lf 7896161339924160348238) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398278219) (lf 8781559996377811468324) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658419772)) (node (node (lf 990895282853224596) (lf 8043618171436002656284) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1056829) (lf 11006148641) (lf 1056829) (lf 1056829)) (node (lf 17114587351) (lf 137455329034356) (lf 17114587351) (lf 17114587351)) (lf 3408153)) (node (node (lf 59926403964965) (lf 8855256902879259574312) (lf 59926403964965) (lf 59926403964965)) (node (lf 14631403723) (lf 1157562559160598638) (lf 14631403723) (lf 14631403723)) (lf 62129722466349) (lf 3457353)) (node (node (lf 31339638579237) (lf 9298122879135705120814) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 11409670186) (lf 48933972369477) (lf 48933972369477)) (lf 138554908508340) (lf 3277175))) (node (node (node (lf 117110136348821) (lf 7896107267041817853976) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001260109979) (lf 9298239994716249522262) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 129753781469226) (lf 138003542139035) (lf 138003542139035)) (lf 69827243728959)) (node (node (lf 270353) (lf 8855401011470265925660) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 14093918290) (lf 2105529) (lf 2105529)) (lf 1826977) (lf 3440927)) (node (node (lf 1062952877763674276) (lf 8855364989270316662824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815690) (lf 13154451524) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69826572574767) (lf 3375445)) (node (node (lf 134702591025317) (lf 9298086854736732602422) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 111060607123476) (lf 134704470319301) (lf 134704470319301)) (lf 17114783927) (lf 3506557)))) (node (node (node (node (lf 110511187435657) (lf 8855139796094808195088) (lf 110511187435657) (lf 110511187435657)) (node (lf 16577388723) (lf 9371900854828492554298) (lf 16577388723) (lf 16577388723)) (node (lf 135804250415315) (lf 111061009776666) (lf 135804250415315) (lf 135804250415315)) (lf 2056315)) (node (node (lf 14563877001) (lf 9297870667660967264284) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 141297579147276) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 135253084520516) (lf 8389369933) (lf 8389369933)) (lf 2105597)) (node (node (lf 10920940896786848227364) (lf 9371783745845017919518) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 179226167328840) (lf 1157522972178006058) (lf 179226167328840) (lf 179226167328840)) (lf 1621361844068098120) (lf 3162419)) (node (node (lf 7583703087) (lf 9297996777246626889772) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 11006148620) (lf 7583965263) (lf 7583965263)) (lf 111225898279995991730552880) (lf 3195235))) (node (node (node (lf 113260302041231) (lf 7822320286348798918672) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622761) (lf 8855401035659521736776) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 93469494558756) (lf 14564384981) (lf 14564384981)) (lf 140204713140411)) (node (node (lf 119859250954395) (lf 9297942725255005323292) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325111) (lf 1157559254585868308) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 130857453863016) (lf 6376054863) (lf 6376054863)) (lf 3293453)) (node (node (lf 1342130966160048171) (lf 9372026940224896368670) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1663051) (lf 1157562556744679498) (lf 1663051) (lf 1663051)) (lf 7449960523) (lf 3522881)) (node (node (lf 16174686353) (lf 9150422825756193669166) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 882798990016725004) (lf 16174948497) (lf 16174948497)) (lf 68727597867061) (lf 3408241))) (node (node (node (lf 46732801187861) (lf 7895909108658213191704) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 9298140911126400680014) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694859) (lf 9224317882944665042980) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245805)) (node (node (lf 10551960982613844549658) (lf 7896107269240841109532) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1056817) (lf 11409825834) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 9002893906963499352106) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 59926403915789) (lf 7379535391378320605224) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 127552476479500) (lf 59928551710789) (lf 59928551710789)) (lf 13429734148749316948012) (lf 3195211)) (node (node (lf 64324987412501) (lf 9372026949020989390894) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 14094024786) (lf 64327135158293) (lf 64327135158293)) (lf 69827109511223) (lf 3473785))) (node (node (node (lf 14429708441) (lf 7822347312344609701912) (lf 14429708441) (lf 14429708441)) (node (lf 9224227824150620029082) (lf 9372026973210245202010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356811) (lf 137450362978346) (lf 138003676356811) (lf 138003676356811)) (lf 140204578889967)) (node (node (lf 1319057) (lf 9298239962830412316700) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 17248878696) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1777873) (lf 3178789)) (node (node (lf 61027123585067) (lf 8855392010868080934952) (lf 61027123585067) (lf 61027123585067)) (node (lf 6375989323) (lf 15838806124) (lf 6375989323) (lf 6375989323)) (lf 13503584177088541573166) (lf 3490133)) (node (node (lf 6936804533563976614036) (lf 9371900852629469298742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 130851816718356) (lf 134704738771093) (lf 134704738771093)) (lf 66528440393833) (lf 3408255))))) (node (node (node (node (node (lf 1351829) (lf 5756068777307456864272) (lf 1351829) (lf 1351829)) (node (lf 9002857885867424645268) (lf 9372062982216054931510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 7748398204264028389396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 113643749955258445950812216)) (node (node (lf 14362787992) (lf 9298113859841822457880) (lf 14362787992) (lf 14362787992)) (node (lf 4094124061) (lf 9372081032898448162936) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 129754318340146) (lf 138003407855771) (lf 138003407855771)) (lf 140204578693311)) (node (node (lf 160532187643941) (lf 7600815249972386922526) (lf 160532187643941) (lf 160532187643941)) (node (lf 178125984563269) (lf 15973228654) (lf 178125984563269) (lf 178125984563269)) (lf 9445732885817342951584) (lf 3424553)) (node (node (lf 105015105904783) (lf 9298122875837170237480) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 909820592344612906) (lf 131405666967695) (lf 131405666967695)) (lf 16175194287) (lf 3162463))) (node (node (node (lf 42333143965709) (lf 7379454313390888255504) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 9150666026733141884986) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101266) (lf 134150754304026) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727732002875)) (node (node (lf 50031738724379) (lf 7822176177757792567324) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 141303082745868) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 130855440597066) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 828759099802157192) (lf 7896134291938117009438) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12101532535098593321028) (lf 1157559256062263338) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 16175145129) (lf 3391797)) (node (node (lf 7583703081) (lf 9298122878036193493036) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 11408850956) (lf 5436416017) (lf 5436416017)) (lf 132507191877809) (lf 3178857))) (node (node (node (lf 10035389090458612408332) (lf 7822347307946563190800) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 127554355527716) (lf 16711885013) (lf 16711885013)) (lf 138555311210682)) (node (node (lf 51129237069845) (lf 7822239228152575868956) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 1157522971104264218) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 134156257230956) (lf 8523603999) (lf 8523603999)) (lf 3490065)) (node (node (lf 12483657899) (lf 7822203205952626606120) (lf 12483657899) (lf 12483657899)) (node (lf 1486246156383649867) (lf 1157555961688080488) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1941613) (lf 3260741)) (node (node (lf 168229171806259) (lf 9150485876150976970798) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505596499) (lf 1071938084704993300) (lf 185823505596499) (lf 185823505596499)) (lf 1675405039931916340) (lf 3539313))) (node (node (node (lf 99516339658901) (lf 7895981166252251250712) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015911276699) (lf 9371909876321398472788) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 9076897052742051069988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664527037)) (node (node (lf 12819095695) (lf 7896134290838605381660) (lf 12819095695) (lf 12819095695)) (node (lf 1564833) (lf 13153894433) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 9002920928561263624234) (lf 729169) (lf 729169)) (lf 3326235)) (node (node (lf 130303739125925) (lf 7896107275837910876200) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 882790198487318554) (lf 130306155323595) (lf 130306155323595)) (lf 138554573168844) (lf 3359055)) (node (node (lf 101716973740181) (lf 9372080995515052818484) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 16509943926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1684412239320891446) (lf 3277179)))) (node (node (node (node (lf 10268844169) (lf 7895891089861657165840) (lf 10268844169) (lf 10268844169)) (node (lf 1396149973103861810) (lf 9371846811632964010042) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 9003002018649834291348) (lf 90170288537626) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905775325369)) (node (node (lf 10330573028833030774804) (lf 9298239960631389061144) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094009373) (lf 1114145) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 137450899849266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881518900173848766)) (node (node (lf 12148088997) (lf 9297915704756752678942) (lf 12148088997) (lf 12148088997)) (node (lf 13758963909) (lf 16509747233) (lf 13758963909) (lf 13758963909)) (lf 2023663) (lf 3195179)) (node (node (lf 855780697969082510) (lf 9298239969427482083368) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 131406606491791) (lf 1099005861554978920) (lf 131406606491791) (lf 131406606491791)) (lf 16040714415) (lf 3408225))) (node (node (node (lf 1207006483456327693) (lf 9297915697060171284496) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825541145) (lf 9371864833728054919240) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 8560054946807259938842) (lf 8120901719) (lf 8120901719)) (lf 69827243499579)) (node (node (lf 1270064576834273307) (lf 7527046286976412385308) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341791) (lf 1319054) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 127557442535506) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 1044936280432255112) (lf 8855392005370522796062) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 1157562555134066738) (lf 128107132035209) (lf 128107132035209)) (lf 136905372803273) (lf 3359035)) (node (node (lf 11879702673) (lf 7379517380278345973806) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 14093533196) (lf 16174948559) (lf 16174948559)) (lf 9445818464107210014928) (lf 3309933))) (node (node (node (lf 114908697059465) (lf 9298113855443775946768) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439015923739) (lf 9372026965513663807564) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 135250937036836) (lf 16711884953) (lf 16711884953)) (lf 68727731888189)) (node (node (lf 990879889489084564) (lf 9371765730346996776988) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325151) (lf 1157555956453589018) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 135255903092846) (lf 17114587355) (lf 17114587355)) (lf 3293461)) (node (node (lf 59926672416811) (lf 9371729708147047514152) (lf 59926672416811) (lf 59926672416811)) (node (lf 119860593524939) (lf 1157559260491448428) (lf 119860593524939) (lf 119860593524939)) (lf 59930564993069) (lf 3293511)) (node (node (lf 12483723443) (lf 7896161322331974303790) (lf 12483723443) (lf 12483723443)) (node (lf 14631469267) (lf 909817294212382756) (lf 14631469267) (lf 14631469267)) (lf 138555110105300) (lf 3342709))) (node (node (node (lf 117110136316053) (lf 7379535382582227583000) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610971) (lf 9150566962934502342742) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439131) (lf 111062083518506) (lf 121510733439131) (lf 121510733439131)) (lf 9445872510601273245884)) (node (node (lf 270367) (lf 7896161312436369653788) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 13557047370) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 9002920942854914785348) (lf 1827033) (lf 1827033)) (lf 3490077)) (node (node (lf 846773498580123812) (lf 9371864816135868874792) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 130306155323589) (lf 1044925282631090212) (lf 130306155323589) (lf 130306155323589)) (lf 1135039063399170220) (lf 3277139)) (node (node (lf 99517816152213) (lf 9371864823832450269238) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 93468420816916) (lf 119311307530389) (lf 119311307530389)) (lf 16712130743) (lf 3416479)))) (node (node (node (node (lf 13490135177) (lf 7600761199080276983824) (lf 13490135177) (lf 13490135177)) (node (lf 135802102669491) (lf 8855364999165921312826) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667603) (lf 93468823470106) (lf 7986667603) (lf 7986667603)) (lf 9445854497302812229816)) (node (node (lf 12416393365) (lf 7822131141761518780444) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 141302814539880) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 129755526299716) (lf 8389369947) (lf 8389369947)) (lf 1056889)) (node (node (lf 57727649128485) (lf 7822239229252087496734) (lf 57727649128485) (lf 57727649128485)) (node (lf 647241) (lf 16778535034) (lf 647241) (lf 647241)) (lf 66528037642281) (lf 3326251)) (node (node (lf 3288719405) (lf 9371765739143089799212) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 801722100888010764) (lf 1712209) (lf 1712209)) (lf 62129856946281) (lf 3514795))) (node (node (node (lf 113811198713999) (lf 9371765723749927010320) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 7896161336625625464904) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 9224254827052323602458) (lf 8120901705) (lf 8120901705)) (lf 13946297033705294348346)) (node (node (lf 102265185861787) (lf 7822203199355556839452) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228243487) (lf 17248190484) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 135254024044626) (lf 6376087639) (lf 6376087639)) (lf 3178765)) (node (node (lf 58827831877675) (lf 9371909846634584522782) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874296242312) (lf 1157552661139882058) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7315742795) (lf 3440961)) (node (node (lf 16174686381) (lf 9371765740242601426990) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 16375513100) (lf 14027432081) (lf 14027432081)) (lf 9445818463007429755056) (lf 3285391))) (node (node (node (lf 1220629) (lf 9372080975723843518480) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 8855392031758801862734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905995) (lf 9002920925262728740900) (lf 52232909905995) (lf 52232909905995)) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 9371783744745506291740) (lf 1302559) (lf 1302559)) (node (lf 466993) (lf 11006910500) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 137455463252086) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 33538124898317) (lf 9150404808059149271080) (lf 33538124898317) (lf 33538124898317)) (node (lf 14631420107) (lf 90169080578060) (lf 14631420107) (lf 14631420107)) (lf 68726792233005) (lf 3490121)) (node (node (lf 33538661834789) (lf 9371927869829187059758) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 11946541106) (lf 51132995625029) (lf 51132995625029)) (lf 1135043461982617780) (lf 3408249))) (node (node (node (lf 14295670933) (lf 8855337958876459368472) (lf 14295670933) (lf 14295670933)) (node (lf 138001260044443) (lf 9372026971011221946454) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245066955) (lf 130853293113386) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711704186634616894)) (node (node (lf 1319071) (lf 9298122869240100470812) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 17248698450) (lf 1450145) (lf 1450145)) (lf 1810649) (lf 3473695)) (node (node (lf 1062952877965025444) (lf 9298086847040151207976) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815684) (lf 13557104714) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856700463) (lf 3391829)) (node (node (lf 134702859460773) (lf 7896161326730020814902) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 115458653700116) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871) (lf 3539325)))) (node (node (node (node (lf 110512261177481) (lf 9297861653864642740240) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311026) (lf 8855419042361449857082) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564384979) (lf 115459056353306) (lf 14564384979) (lf 14564384979)) (lf 69827377979499)) (node (node (lf 7969822190145161560200) (lf 9371657643955939688476) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058205) (lf 270348) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 137452107808836) (lf 8389369885) (lf 8389369885)) (lf 2105593)) (node (node (lf 128104984289445) (lf 7822320294045380313118) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 1157536166317735978) (lf 1646665) (lf 1646665)) (lf 1621357445551554600) (lf 3227955)) (node (node (lf 3288703017) (lf 8043699245025388494892) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 801730896981164044) (lf 5436465169) (lf 5436465169)) (lf 111225898279994892218925104) (lf 3228003))) (node (node (node (lf 113261375783055) (lf 7896107262643771342864) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622837) (lf 9298122893429356281928) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 97867541135396) (lf 14564384969) (lf 14564384969)) (lf 139105067032763)) (node (node (lf 119859250970779) (lf 9371729701549977747484) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325103) (lf 10335035418) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 134155988795496) (lf 8523604055) (lf 8523604055)) (lf 3326221)) (node (node (lf 1342130966965354539) (lf 9372080983420424912926) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033081294923) (lf 1157552661676752978) (lf 50033081294923) (lf 50033081294923)) (lf 7449960491) (lf 3547567)) (node (node (lf 1466419) (lf 9371783754641110941742) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 945849385739436044) (lf 1728595) (lf 1728595)) (lf 66528305913909) (lf 3441009))) (node (node (node (lf 1243022086335823893) (lf 8855139800492854706200) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 103916399583387) (lf 9298239990318203011150) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 8707908128071660404772) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245757)) (node (node (lf 1288081174635479071) (lf 8855337961075482624028) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 96718788214909369626001440) (lf 17248370730) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 9224254835848416624682) (lf 778329) (lf 778329)) (lf 3162395)) (node (node (lf 90673421238059478307651596) (lf 7822257249148155150376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1163400) (lf 42336231399437) (lf 42336231399437)) (lf 13429788191944845393964) (lf 3244363)) (node (node (lf 64324987297813) (lf 9372080992216517935150) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 15570419816) (lf 48933972254741) (lf 48933972254741)) (lf 66528440148023) (lf 3506553))) (node (node (node (lf 14429905049) (lf 7896134288639582126104) (lf 14429905049) (lf 14429905049)) (node (lf 9224227824150619963546) (lf 9372081016405773746266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 107764085456946) (lf 122610245001371) (lf 122610245001371)) (lf 140204578889951)) (node (node (lf 1351717) (lf 9372026939125384740892) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 15838576673) (lf 1613893) (lf 1613893)) (lf 2105561) (lf 3227941)) (node (node (lf 1360147564766560303) (lf 9298113868637915480104) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 7449731147) (lf 15973023854) (lf 7449731147) (lf 7449731147)) (lf 13503521126143666798638) (lf 3539285)) (node (node (lf 9002857885867424759972) (lf 9371927874227233570870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 134150351650836) (lf 134705007206597) (lf 134705007206597)) (lf 66528440295513) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p27295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c149865b09ca1fb416b823104661ab44ad886d0f7a027c2cf8021074a27b2590c69b0d3e281c34e8a0909fe13ec2dc85bb081227f2272c293093e182432d87d704031fbc3f641038d421a746e085470d361a7c5038a0514121a4427d82fb05de040c4ad8231034e35a402b8201164218243eb87d90d5a1abc3f687bf0b3e139432d82931b852c866b480570d361a7c50384ff05f60bd421b843b13da21b400b809e840335a402b81030d421a742b4814b0ace370434d869f140e282427f84fb05ea0bbc2dc85bb0b7a27f44f0840f0402081c1b5830d03a2353c298824716422cdc2a28d1c9ad31a6c34f8a070206256c11883bf0d3a370450486911b2227f46b48dc71b962a3454b83f71a8d372e34d86a1140a069c34f8a07046237042a38691023a1c1c38486af0d621efc36c859f09d20e941d4809313da20dc00e886c9b8f1a4434e869b14121a7c5038dc1077e040c4ad82311b2235a43508a05034e151c273859f0f7e1abc383811c9b2316ec21984990c120f946c887d69ad3040c350869d0ace0d642b4814b1b821a6c34f8a07141227f46b48abb07f20fdc5a48b310b7a35de354830a9ad31a6c4fe869f140e0d6434e8a090d4214c418f830d1ad2074c2de85d1161935a63a48aea964f14246b4879a8e930c0c354c74b03ff35bc08441038d421a742b383590ad2052c34f811503fe173c2e883d307ea074c0858ad902061c0c354874906162baa4dbc7030a5b1e2c3a441ff8d361a7c503852d13da10dc3508a05074a1a742b48a0905ea0bbc6e389e103fe042c10381d100ae2c342dd89fd00de26dc43647058e0a35dc18549b78d3a1a6c34f8a07046603cc3508569021637042a38a050d22024c36b86af0f7e167c0ce89b7164d371e34d869f140e1a746e48a088a5b14b434d86a10d3a159c6e58dc10d3e281c5048b490b7a371c4f04dcb8d3e1a7428184ff0b9e0c3429683309b9316f45864dc78d421a7417c82f50ad2042c00c81309b831a6c3508a050d3e281c28a89ed0d3a159c1878dc09b8b1f6c3f846dd8d6a1b726e1c0d5119d370634d869f140e1a84502851513da145c4ad85130a0613fc00c833a9b7f042c0944dbd814e18a45694dbb860e35162848741165b1f843cd4b278d3a1a8417c82ef15b705bc2b44ad18d360bbc27d82fb01aa233c55e8ad11a8a2c9a568c69b09f60bec17a82ef15a236ec55e80d5119e351456d820716592b46554869b09f60bec1778ad101a6233c0618abd1b77000454d49b7828626da596c9e103b22cb46dcc2710395351634d84ff05f60bd46a2800313fa027c02d886c964f2c9c554869b05f20bbc56d816f02a6265a6dbc27503a136d629e85089b6709d405b4db181c202e268ac35f1a2936be27d82fb05de0f3c05c807301a936b60ef81089b5715142844da98d421a742b34da78d36135c2834da589d619dc6c6878c9b471c9c0f14da1879a12326cfc1ab02e5367618684a906e516de35085b69b371cd416f4d99869a0dd26c7cd8f05bd365e08581309b2b1ad43cc494192b60ae44a04d9381f212c40694d918fde1dda3cac6b30f2a13aa38cc7190f861fca6c7c7331b1b1fec3fc4c5d98ba117c62d4d8b8fde1c9a6c4c44b0c31361e058876d1b0b1f4c3704cd984a633626c1c1b3053a042c0b741ff82160a740ff4adf853a06cc17e4ab5956a2adc17e4add95ba2b7c17e4d818f6e1c4a6bfc3471afb344409f4d7b9aea1db26bcc6e50fd31e2c3f4472f8ff61cba53fc273029119ee349867a8e731a642ce82df0f821f0c39c4a2d8d2a1a642ad496387ee0f3a4b0c76d12bb1f4c3f247678ff61d9a3d5c7e10f5518b63ce85088c57140c27d800506ed189e17c82ef001605da30fc69d0d36187c313862d0c6229fa312c6a10d3e258c4ae851512c1187e34e869b0c3e28943128a2c8c3f18ac30f8a228e9f1e2c3a74b238d421a741a583450a6e0d642b38b2294e7035c05847178d421a7c53946ab8d561c5a6bbc6ab0e952806350869f0a32146c5004a738a32146c5394d758fa61d7a6b9c5330a1135c61ec8d549adf1aac3824d6d86b20c2a6b5c6a10d3a35326b4c6a30dfa04226b3c1091acb34dc3864d63878a35861858d5f9a0a1da26a7c6a10d3a353a6aec0c3015e018c36f86cb8fc21b2a6adc0c3015d35662bc857513e5352e0e28d4b0789355e3c587709aa7354c2844d558a120f146a9c7a11aa31edc3b74d4f82ce15a26a6c36b0acd352e3b8878b0e4534862848d21038d35261b08d2a9a8f1a8434f850309fe0ccc2984d4589fe13ec003800b081d350e06180629a830fd42e74d3f8f42142269ec1db1a7734c469cc1090e3a34de3f086fc9a6b34c4699cd210a11349e34f869d05ea0bbc2e88d2703f934c60ed81c49a5f1b7c696c7e10d6d34ae29b8d0c9a5333dc3af4d278d3e1a741fc85ce9a4b1424691c1c51a431e8468fc7b70e41347667d813e9a371a7c34e81f10ba13466685834a9a2f14241bf87a31a1e0d2a68ac3491a27341c1834d118e2a343e3c587629a1b0d24685c6a50ebd34261a4830b1a0f1d6c682c7e10e81340e0ae83611a03030c0194cff8fc61d3267cc50919f205025a0c7d30e212cee5678b3b08be2d02352c6a519fb1e7c2844cfb8a1233e63888cf78fa61e7a67ac569160533ce34f869d0d3617e40e485d099e30e940d385190b39) (q (ReplayFast.packedGroup 6 0xc0e0f78ae5160616ec2a485090f361e8435186a70e820c0c5758b1507ee177c57b4a07961a1abe4f0869b13fe278c07f869f14a21a8427d82fb05de16e40fd80d511c6048c4b7853104621a6c17784fb05f6035447180f1140e2114350869b149e0ea40d3811d0e0e1abc544c6c30091281e350869b149e069c34f8a510d22140c17d82f900aa007408e887b0e1210ec35887dd0c11048e34d89ff13c627846d4869d14a61a84527850305f60be4085812313420154436884493ff1a7c34e81d30ba21a7c34d8a510d3a372452949e185de36a417c869b0d42293c34e8a53168a154c4d081730a921a7c52889e1169216f432689ff1695177e390876f0386177c1e149ff8d3a1a6c322824704e614246918b2a93c336a434d86a1149e1a745298b450a921a7c68d8b2b0ba2173c0e983d313c22cfc1fa8b3113df351418549ed8f3614224f0c69d0d3614243d086a70e421dbc0e283c5048e18a43228b4a932f1424694834692b71bac3f786d48f831ac43e048cf85f20bbc088817690db154c0128aa68eb32a541928a968eab182419387dd0f861d52272c69f0d3a17420d1c2f905ea01a60948003025d0066350869f0d3a1a6c34884ff09f628245028a07003227b41d284370a2a139446789ff10da03cc1198069132e068c2a9859f0f7e1abc36b87530126256c19340698d361a84502869f140e00644f6851500d21a7450482f905de2a242de89e10eb227bc2a88b4502ee1a8434f810b0a61256e17f8057081d1d6634d869f140e1a745048a890b7a27844ff886d04661a84502801913da145421b83a500d2140c27d82f905de0ddc0bb82ff01fe042c193895b0eb2069c08e870b8d6a1c2a544c69b0d3e281c4ff886d0466233c3508a05003227b428a8437074a01a434e8a090d22140c27d8b4f0c1215443ee89ef0d621d5419382ff06ed27fe272869b0d42281434f8a07003227b428a843700d21a74504869105f20bbc4ff8a8915a2015c03789e1051a08b430487d702ee1ab407f8da295a3233c5688a8993fe233c27280690d361a7c503869d141213fc27d85bd13c201bc313840e93ff233c272869b0d42281434f8a0700d21a7450484ff09f60bec17a89970aa62d3c2de89e100de103c002809e919f139434d86a1140a1a7c503801913da145421b83a500d21a74504869109fe0bec17a85b90ba227fc4cb81a30aa60a442cf87bd0f7e1ab435787ed0fb2196c304849f093a08cc46789ef10da01d459049ff95121a7c34e86a100321744298806905f20bbc4ff4a898d361a84502869f140e00644f6851500d21a74504850309f62d142a889ef06ee16e427284030d361a84502869f140e00644f6851515761a745048069168a15444f78553132e13fc27d82fb05f20bd4177817701aa233c544886d164318ac04f4a8981fe1a6c3508a050d3e281c00c89ed0a2a10dc348823300b218244f087dd02161ac44ad8709034e0472272c69b0d3e281c34e8a0913fa16ec272800915122b42272c69d0d3628244fe86a1140a00644f680690a0613ec272855106022cca54cc4ff0a060cca544c69f0d3a173a081c50309fe0ce200cc0690d361a7c50386a1140a1a74504850309fe0be417a81030a26145c4ad801915320cec09885530aa2265c4f7810b061a27842eb85bd1535006634d86a1140a1a7c50381030a2e00644ad483780961b0c202c6af0dae0242081c0690d361a84502869d1412140c27d88370aa227bc544840502060dda544c69b0d42281434e8a090aa6265c034869f140e0be41778231045a256c4f089ff821605da202c69b0d3e281c4fe869d141216ec20285cf1535101634d869f140e27f4219869d141216ec34886090fba1ac438486a1140a20dc2a889ef0aa6265c034850309f60be4177840506ee05dc19680ff169204742eb810b12b520de034869b0d3e281c3508a050d3a28243488a99168a0cb420288370f7e1abc3ec8a8913fe27f42dd84330c1127fe34d869f140e01a454c8a89168a0cb43508a05080a20dc3df86af0e0e27fc21d886d0042046c4ad4a89846208cc4ad802110d927fe0348a99168a0cb434d86a1140a101441b87bf0d5e1f6436b8a890d3e281c34e8a090d2213fc27d86090b7216f420789e1012201bc436483780d21a6c3508a050d22140c27d859f074613961bb89ee880b069c0d4895b003e20da081c0690d361a84502869d14120c344f7855115320cb45a240698d361a7c50386a10d3a13fc27d8567020601a42198437087627f44f6886d061a1014203806f0ba101a608186a10d3a159c2a3869b0d3e281c504869109fe13ec2798b2100ae01a42dc85bb0b7a27f44f0840500de01d41b5886d119e03cc24f829309ca1ab437587ed01921964050848d13fe11842318b3489cb1a6c34f8a07046603cc36a808e80d337042a3869b0d3e281c3508a050d3a2824348850305f60be403488cf093e0a4c272865b05ae08c411987ed12b621b435687bd0b3e0e941d489ed106e008402a40699642015c6e085470d361a7c50386911a9e18243eb87df0d5a1acc3f686db00d221b46e3c0f30125370e0d483a90b3d01a634e869b14121a44034806713fa278424c8d69851a196a6a7c233045a21b403389e09643040c34d84fb05f60bbc5908dc31b82151c34d869f140e1a84502869d14121a4427f82fb05ea) (ReplayFast.packedGroup 6 0x1a740e985d08faf1a7434f85d100ee173a098c0190d3a1a6c28184ff05f20bd40988339132a26dc525477d893e25bc377865a8bbf1a8434e85df02051dde01381028e6b127c149865b01921bbe3fa87970ddd1c9e18883768153165c58140a5814623ec46b80a9113d028e051891d014a289237dc0190d3a1a6c48088fb11ae18a42a88b508b7b16f437d825304aa2c7237dcb29049e2cba35ac6b50df516f65628ad304a22b1a196c6a10d3a040c2b7832d0b79028e05380a312711bae34d86eb117d1bce12a813e8dd71a7434d89df13ae36f44df46ad814e2b4a2dec69b05f20bbc5538173005300a4410802b106100a601380291165006617784fb05f61a6c350801911fe035400085bd0d361a8400c88ff05de13ec17d80d50d3e1a7403880730bad16f654d82ef09f60bec34d86a1003223fc06a869d150a1a7c54185bb0b7a1df22efc56f065a2a9a037cac906c22a7200cc69d0d361a845428293093e1a7c541869105ea0bbc00c86ad0fda01bc2ef85470e4e196c4f285b90b76081c03b8a6a8bbf177c375862b15151bae375869b0d420bbc17c806f02ee26a40ae8ad88dd71a6c35082ef05f201bc0bb89a90a06177c17d8aa7004a215431580548bbf01bc350869b05f20bbc0818da902ee26a4196842f80562a9a037c00300dd042e10e85f880df006435686eb0d3a1a6c3508a85093e03c434f8a830a060bec17c805510aa1bcc2dc85bd13ca1cd44b780251352042c2ef869b0d420064356842f00de29aa39ac6a10d3610bc535850305f20bec02a885509fe13ec02b87350eee103a379c6a10d360064356842f14d61fb4375869d150a0a4c24f86910cae196c2a386f300de1cd23bbc30d0206009c54547358d361a8417d82f509fe015c04f889100b2279428182f900aa21542ef8a8b021600944d446f38c3a1a6c350850305f20bec02a88550d3a2a14149849f01e213ec279896f0192009c050810306ee2a3420183f7091e2d0c2308a7c885f1a6c350850305f20bec02a88550fda1ddc375869d150a0a4c24f80f10d3e2a0c34884fb0b7610cc32d8547085e25bc1f4802705fe0ddc081442f8d421a6c27f82fb05ea015c02d809f112101be34d86a10a060be417d805510aa2a641868103004e2a8a00cc69b0d4203c434f8a830daa0064448843b0466024200cc69b0d3e1a84541806f14ee1bcc078842f05a208a400c807b127a130406f442f8d361a8452889e500de29dc035869b0d421a443eb869f150610bc27f82fb05ea0bbc04f8003152e081c2dc860880df1a6c3508a5113ca1f5c39a869d150a0a4c078869f15061a4428182fb05f201f403f893d003208a415982df152a281c04a806f00aa29ac42a8433034a068430489911352144c4b64a958d361a8437980f10d3e2a0c27f82fb05ea027c54a8b2110aa006c568853115762a9406180d896431a8434d81a5002a264254ac6a10d3600740108855034a2642528c6f30daa1a6c35080f10d3e2a0c5288891152a137c2178a7700fa01fc49e80190566037a54ac69b0d421a7c54186d514a22244116869d150a16f43eb869109fe0bec17a8609152a015c54b809e95a3006c00e86c8952b1a6c34f86a1150608b434e8a850b7a1a443eb86090daa294444881d3152a139455e4a97802e00543644a958a261a6c34f86a115060be417a8095152a1b240038130952b140c27f80090675294611680f108760164047486d81e621b2527c69f0d3a3502526c7db0dad291e39b82de945f1b5c3ed86c28efb29ac03a89e48d671acc3be4a078d3a1a6c3508a850d3e2a0c2dd85bd14d601bc4f247298ff61ca24ffc7970db5278e0ce859e93c32bac1928afc936f146454b49a1966e0dfc5a3496f8526032a393c5bd1ad11b26350869b0d92145439346c98d421a6c3648a4692db0be417a8d9692b721ec3c646c58dae1f6c3c846b18d621b12471c7bb10f71fec37846b79b8a1de2351c75b0d461adc019486d8126256c06548458fc61f423d0c2531a411a9e18c8308865b1a8434e869b065a1a9c542479b936e0c22393c51b13211b2628b896c8d5f145454b46a78aaa26aa196c6a10d360cb22efc6a10d3e14c434d8a831322291c28d8a96865b15442ab89a886070be417a812683c316f414681e10c121c9c3f787d68207040c6d486a10d36293c34e8a5305de0be40bb89a10aa62c0a0f1c011002614c2091c6b50d91040e07f869f0d36294434e8a530d42293c28184ff09f60bec17781230a26145428b8a2f12de0c0c422832d01ea177c08589e3051a040c06a88e3067208b4010887b0876016404981e31b161b52081c69f0d362944116869d14a60a343508a4f0a2e25bc28a8a2f00ae078c39386ad0daa040c010887b0876024a081c5130205177e34d869f14a21a8452781230a2a28bc28b896f060621146d4869d14a613ec17d82ef1342154c553802511c6001c06a432d8d361a7c52886a1149e048c28a8a2f0a2e25bc18188451b521a7452984fb05f60bbc2de85bb13c6293408589a110da238c03a80d48607140c17d82f9003e0152091cda90d3e1a6c528869d14a61a8452784fb05f60bbc4ff89e30d5e0c0c08581231342238c2a980d5169e01d42dd8a4c86071abc4f0869b13fe278c6d4869f14a21a7452986a1149e13fc27d8531063e143450385bb149a0c0c207832d1525))) (q (q (ReplayFast.packedGroup 6 0x13ec279849105de0ba413f8139167a2b2430f817384aa33e209ccb1b0a8a05cc67c406f89f613cc24882ef05d209fc0bc806f16522c7c562861f08c604e4592860316461d7c3e9879f164a36d458f41398d421a6c2c983791a162c8a037c17905de0ba413f86a10d3a01bc57885450272159c1ac8d931a16167209cc06f09f613cc24882ef05d209fc2818139163605cc2728603072210ba272c6a10d3a2d34272899b143e154c511442f8d3a1a6c50a8a1b0c4228620b9c255158504e617782f902e5028e2a2899680df05e4350869b0b260de40c784fb09e6124417782e904fe1a7403785670ad20d640a580a3023a1b5c59e411d8a8a35fa051c6a10d3a063c0bc869b0b2601bc2b3835906f204e428487a30f161d8c1a38b3d04aa2b22037c4fb05de0bec06984f309220ba413f86a10d3a140c17c817306ea028c0378135023a10bc31086071452284c2aa8b38885f1a8446a8a1f1422155421746078d3a1b143108a12823b2aac0ad8b5080df140c27d837509e6124434e806f133626744cc86c50c422cf2037c50309f60dd417782fb01a613cc248811d00de1abc12a8b3c823b181c4cf86ad115d028e28184fb06ea0bbc17d80d309e61244174827f0d36047408186fb006a028c03746db8a72347236bc61f1a391b1e551815b16051b1619e806f08c61812357c33d00de09543024609864a0c1a303c9990c5e267a037c06f15991816555836116a1167619e84fb09e612442a28349068e13942ce86038af215dc00c459d8d421bac2b989bb117618bc35644e5959e118c5aa443b86fe0d1a21bc5451a150e4e23185411a19063e28184f30726063a219c2f905ea0bbc1748adc831f1a8434d82f905d2063c2c9409381e2016c1178092882b01cc1518230880b1a640d385190b3d0cee0da8052866f14f42bf83471a1e1ee219ac4cf0d1d0cce26a8426865b086c0e882c101050c3619a84fd066d0c0e1d984a30a0d0b4634c859c846706742cd423181f20352098c1431b3d036e17e81e502dd032e14986588123136c167850d0d1d023e21f84d3075a141a03dc4eb12b6037a02cc0f1051e0094065404b87f20f3a013c4eb0d8a023a009c2ef05ea13ec27f82fb0d361a740098059004e012c207807b14da0354480805d13ce000c103404b8d361a740258893012a009a025c0270096000403dc02700b2004c55e800300f5012e02c80130d3a1a6c17d84ff09f60bbc025402780b2004c34e869b0d3e2a1c17d850309fe13ec17c82ef00aa215c07a8027112608cc21d81310fb61b5c047804b80ae103c06d40278a0613fc02c80910676144c34d869d05f20bec02a885700261a7c54380190d2213ec17a809f00d6279c116806500da240453684330b7e2aa430480270fb2294c3ed83770f7e012a048c69b0d3a0bec02c84ff05ea292c1188893013e001c04842318d3a1a6c34f8a87086e140c17c82fb00aa215c07a8233080a04c634d869d0a060be417d805510ae00641d481a901ea2a2208ec50309f60be4177817306ea0cb202cc0130d3a1a6c17d84ff09f60bd417780050016002406a8207013e24044f3889300b22a3206dca6d00b60354480409189fe140c19986a10d3e04c4181853080f7004c34e869b0d3e2a1c27f84fb05ea0bbc103840f13ce16fc536404b8a8e370a010c7c500371e5c36340138042006c28987d70b721a7434d869f150e0064350869105f613ec17784e501aa24040788013149614c41d28437002a00444498857046606a430487d90fb61b0c3df804b1b8600942a388cf1355004e34e869b05de1f5c27d82fb01aa240407880030036144c2dc869f150e006434882f9002e004c4498857046610ec0d483a90c121f643ed86c30f7e012c6e180250a8e05dc4d540218d3a1a6c34f8a870b720bec17a87d709fe027c44982330036144c348843b0c121f7c3cb86db0d3a1a6c34f8a87112610ec119801f81e6024200dc2ef0fae13ec17d80d50d361a7428184ff0036007c19d87591495007e00d869b0d3a1a7c54380190a0613fc00f85150662292a00fc69d0d361a7c543801f087608cc4188900803f006c28184ff06621a6c34e87ed13ce16e434f8a8700321a4452583a50a2a10dc00f8995034e08c430487d90fba1f6c3e187bf0e12167c08e8547119e26ac0ae8aa4803f1a6c34e80151125006e34d869d120203c43eb85b90d3e2a1c00c869105fe293c00f8a4b074a145421b8abb167e00843aa832705a20b5c114823104661d443ab87531412265444987fb0f2e1f6c00d86f10fbe1b0c42b807f00f6180c0258a79127e030c20a80da8043006434e869b0d3e1abc543401f8d361a74480850309fe0ce434e869b0d3e2a1c00f8231046626540108892803f293c3eb85b90d3a1a6c34f8a8700321a4430288930876215428b8995003e215c0d483a91122181c41b8a53061a29b402d8821157120de0788027106d224600c83a903521a7434d869f150e10ec07887d90fbe1f6c3cb86c30db6012c049802700b6294c1868a6c90ab1a7434d869f150e1814449843b106303c42dc86910c121f7c3cb86db0121181652780f10b721a7434d869f150e0064348801d0042215c4ca81a90752145c59f88210c0a1f642e787db061a1b0c52980270095208634e869b09fe13cc2ec8417084e29e23aac3a50a2a10dc3aa47ed8d3e) (ReplayFast.packedGroup 6 0x189c0bb810d0006351a352c411028e07440e7814b0412074c0888b1516162b6433985e90faa1edc38081088c4b1a8434d818b0b2605241bc838d04e22c6c5618af10a82118c68c45158a82118c1a5413b8c72019635287e4802b01a455980150c4a143c34f869b0a2a038458d813b0bf202141048065016e091c5858ae50a76348209dc0e10a1a143c350869d082217dc09d808302f2019405b80b90286114c2b4861f007a0de457e8b0b15ee2c0c29d8597078e15fc356876a8c3f0bec28182f90ea1019617d84fb05de019228ac6250a1a143c350869f0d3613ec27982ef05d209f4247861f041217e42088b1b15fa2c2c5728af71586118412983c7143e2884512876b0a2a15cc3f1874d06391bee23087588d8f1a8434f8a4114f6146c4c5461f85de0ba413e84f309f6123c58d861f15ca1e8456146258d3e1a6c31286c7084a17e2375c6a10d3e1ee2363c50f0a0613cc2fb86f101c20e443a946258a1a0bbc174827d16362bf45728ac304a6084e34f81a30c0e189431785190a2e283200acab300d213fc27982f505d2087c1098015084e1774348c4ff09e6109c34d84fb091e2c2c58a8b1b014b2bdc5618673082e118453840158a220ba417a821f014a0bec27f82f905ea03840418691002a027c00381268d231a8434f82fb09fe0bd42988017013e00246a340a585d20bd410f82fb09fe13ec0528087079a01b404f8003000a349c20740a589e60bbc174827d0d221a6c17d850309f62c2c58a86c7072200e401b80d316362b945618aa30ce6094c05288d710720d343bb46c785de0ba413e869f0d3a1a6c58d8ae5158619cc12980131456286c1bf8af106ae0f242e78a1d0b762c32348c2e905ea087c1778149027609f2219c0b50085084e1748ab300d20bbc0c5814904fa0ba417a821f02770bec28182f901c2020c3a8803a80d310cc034813b0d8e1a6c34e864504ea2b0c0df821d0a1a181c57e81a301aa143c585853f0bb21a6c34e864308a61914123861d0d221bec15a82130e5a1cfc4028677098e02c43718a930f6e000c3898ad915461b260a9813e8d8f0be4174813b0a1e064434d869d00d21914321850309e60bbc13c848907221abc55941738d4205ca09dc06915661a6c34e86450c86114c09d8b0b0a7e091c3508b150d922bc42418af7082e0f1c3b787b70e2604fc0a585690d8d1b2629f8d1682771a6c34e864308a6191412386a1162a1b24241838d15ee164c20b8179078e1dbc3db8713028204ec29c814b19e91b2634d869d0c8a190c229824715e2151428485450d421a6c3d1879f0f161f4c3b18711069605041bc81790b2501a603484328c5f0354350869f0c06188c3128a270a36282a301c6a10d3e1a743174173930a1c5c51e40d58d3e1a6c00c86c90dd61464524406f8c7225841e3406982e601a406a806f1566087417c82e90322180a3e1c5170a32271a3dfc69d0d36253c4a6862112911ee64ec894b0a362712037c2f905d205cc0c8806900de0bec28184ff09e62acc070803b0f72109c3a880848f7312146d746f1890a0f42301c0e10de200ea2eec0e10115035617782e904f601a42ee86030bee2acc17d84fb05de0352362c34d0acd180e03482ef05d209ec3628ab28bbb05cc58d8b0b05d20be40b9819105de09ec034806f162a19cc5598ae50f7209442ee834d09c9035607080b7010a019603280d480d31efc03482ef05d209fc2dec21d03a101a60b987c305f20ba40c8851305de09fc350869f05ea16f430189bd1376145c03489428c0716f458d85430c0608246908ae48c071efc0b985bd0f862c6c28982ef05d209fc03786a10d3e1a7434d84fb09e617e458586030fae15d45148621143e0d3424783c90c0e0c4c4f08a0a8faf144c34f869b0a0613fc00c8a2b0f72165c28a8b03141e0dac19846038c061a8434d8a170aea286a3e1c7bf0a1a2bf20f1c6a10d3e0bec28182f9007e078c02a47bf85f205cc17786a10d3a2c6c58a8b0b0ce61ee4549862b00062b6a3dcc01900261a8434e85670206154458145dd85d20bd410f869b0bba2c5458586730c06286a2eec6a10d3e1a6c4dc89bf137a26ec4d685dd0ae62d4a0b9c4330a1e01bc559838d06ae114c0b9848516362c5457b85430ebf105c3accd53078d1d4e17d850305f2021401e8751801e015237dc6a10d3e1bec50089e90a2e27aa0b9c38d0d421a6c2c9817916362b0c2a181728e13150c67c46fb8d421a7c4aa89570a2a2542037c06f08651bc617d84ff05ea0734041806b001e027a375c69f0d361b244c946d78ce61602362c0e109f60bbc05b808300ca08c209cc6a10d3e27344e58515138101be03781391566140c279839105d20be40c886af81c2010a356c7e30f6504e609c8af0831f091c2724139831e04e40bc8b1b0a8a33e4123825115ca10be17d84fb05de073c070842e8b3b1e94284413982722bc221bc411082e0f4459a442f816e01c406a41398d421a6c2c983790a16151409c84370b3a068c2178dab0f461e7c3c587d30ec61c441a3813f0c0e2c0c350869f0d3a155c2aa862f9502263c28d8a448c0f140c27f86058662001419c442f885e34722cec6a10d3a159c2b483590296047221bc545086e18bc314801289cb038405f4437886e0d2a217cb4502b62a9209cc6a10d3a342c1a383590ace1812037c06f0866)) (q (ReplayFast.packedGroup 6 0x1c9634a8d90812710d404942338d3208ca065c69501951c8634c89e28e3708f456f40c981e2032233bc6930ced19e634986788cab1a5432a404781ea011a2cfc6990b3d195e34a86568cb71a5432d46538d2a194a32cc6950cb1166e34c859a8e2f1e5c3ab46f98f2e1be2388c7310e491b9e39886e68da31cc436846bf8e621afa346c78b0d191b963c586e48d9f1e2c36746bd8f161af2383c7db0f011bf63ed87788de31f6c39546eb8fde1e12371c7fb0f051b863db87ca8daf1edc37146cd8f6e1b32363c7d30f591ae63e986b88d8b1f8c3d446a58fc21f22350c7e10f4d14263d1850889d71e64275469f8f2613aa34ec79109d51a463c784ea8d1f1e3427544c98f0e1322346c78909910b7e39d82de81bb03bc06e40d981de0362024c0f50091037e07780de880b0e9420243358d360cd2345c69f1b110cee07e833a82630a5c09846898d32370a07cc3b31b39015607e805481a303e4068405381fa014a067c0f9019d033607c80cc81a703e406945b58d4216d22d9c6a10b6516c635085b08b5f1a842d7466f8a8a0d22336c69919e1027e07d809e8cd71a74337461b8d3e186a334c69b0d1d186634f86188c2f1a7c30b40ed81ee03b2317c69b0d1918ae34d868a8c4f1a6c344461f8d3a19b2303c69d0cd5180e34e86688bbf0a8c6c945db82360b7c39b87db0e0d15fe0e382f9027d154e325864689ff0b7c2758d950e7903566228c3f189214243d1879f0f161f4c3b8871109fe03540a044ff95aa2b5c27d820d041613fc0a781590a2f0b7c39985038ff61c6c0bf44ff8a121e7c3e987110f461e2c3b8813f01ab091c1278c0f179a105c06a84e489f714243d1878b0ee21e743f187d11a4213ce1238437882e10ce2f483c70ce2114c324442f8ce2114c22b86490cf2091c3fc813f0ff60564187c73305bd0bee16f873f0e790be66c0872085eb038401e42ef882e11741a582e99af60f1a109c50919ee1ed20f1c53b0dad068e3dd87fb0e3505ce00a8104827310cc1ab410d8c721fa43b1410b890a0d5a081c7b70fa902a63db87e680db01b404240a584e2074203bc155027d01ae29e8d1680d3076459340158a122cb437e401380d21a7c34e869b00261914321824704e609dc2298ab315ca2b0c00a850f0a1a2c2c035848315ee01dc0e281d30ba22c340ee8d31156e001c56c40778d3e1a7439187250f161cc43b887a5078a0f4c2e78b0d1ae60f645818d6b15d501ae57e8b0b048e1a8434e850309e60e44578853d06fe0d2c3ae87610fc61edc3d986e30162035c0218179028615fc2b480a8805314cc69f40158d361a74322827304ee2b0c3218453048e13fc27982f505d2087c58a80150a1600a4241842715ee105c1e3876d0fa6022c3708a7280532c2c17482f5043e140c279839115e214f41bf834b0ec21edc37180b101ae020c30f803c802b1a8434e869b0a0613ec17c82ef0a22062c2c98145071a2a4c001807680272c6c03480151566004c014850d014a01ac57e40d588a60f1a035c27103a217dc286860703460524287869d0a0613cc06a82130c5e188c2b9806b072200e408180be80d725dc28c8a34805300540348ab300d6004c21280288207143430381a301aa040c086862f0ae6042a086c6a10d3a33cc0a18b0d0ad22c0c2cb864d0c05042e30381a301aa1a8434e82130c5e188c2cb8b030ace35ac1a68aeb064a28d2081c50d0c0e068c06a86a10d3a05246798b0d02061bac2b9859702721b1458141038c0e068c06a86a10d3a15d4301864d1606159c1a68042814b2acc03480150026143c585406b89e613ec24780131636143430381a30a1e1a8434e80290bee07440e680a5028615a4035810313420354585837f0ae62cd456484610d8d01ae17d84ff05ea0d5c1aa80390c56020c035809e8207140c279839102062bf43508af715862c0c230859714b5040e350869d16762d3452e8a5b0aa6268a052c69f16162bf405287bf0f861baa052c0d50aea1b1c57b8461158501de0bb800506e6159a014c69b0d3e042a00cc7d30f69004e0098271085d004e27984fb0026123c00c818b00510066009814904e20064348402989fe109c58d8b150d360294585401989e613fc21386a10d36142c2c98607071a068c27984fb091e2c6c0148019162900a60d1869f15fa2bdc561817308c229bc28b898280331a7c21b8417167e2b2c06a84630bb61b1c52185191319004e27d84f300260f341e8801903c601dc13881430052124201bc53b0ce604ea014c6a10d3a15a417d84fb05de034c58d8b0b006e00a43398b14806f140c27d872680531a6c1a980370bbe00a4081407780260f4400c8511079a0f4c350869d0a0613ec17a82ef028e073c0a581d300ee044420a810d040e159c527835906e61bc41a6830e8c4b1d043f086de861f1a6c17c82f505de0ba458d8b1516162a8c5618ab515b22bac33980c30e9223b418a88f883c7004c1e880190a220524138814503c636a408641278ce618e200cc6a10d3613ec279818b0b2605241c682710921004e31285110d421a7458d86a504e22c5458586730a76004c00c830f028615a458181270aa2040a187c6a10d3a0514086856706b2078c1e783d3062227bc57541278d421a7c28184fb05f20bd43158377061e002c093853083c713ec2798491069a078a086c2f905de) (ReplayFast.packedGroup 6 0x1523ecc2011b351f5e1e9873e8f430d743d047d587a61f4e22983ce8fa3056c68e475199fa2d046ba86c70ea11f2e24383d08f93163432447c3853a06ac17e47bf88a619ba2e6c5cd0c8d1ee61ec85c88f6f17f42e247b5884e02123d9c3d917fd1eb61b0835d17551ea60f587548f4f00145bf478b882e0f0a3c0cd8f0cf11de60f881cc8d2f056c0184229843e020a06ac78119fa35d421d822901aa1de2114c78119fa35d4114843a8ce30fd41e7422986c203540028b5681ab1e0406a8cfd1aea05543638b41027a1e2c1ae813f048e18b442285090e9e00642b885470bb20dfc1a58453079e0f443248647082219c426a866909561e342bd85e30bd20b84114866b0b721a5a3d2cb65049e2dca06ac78119fa35d40aa86c7168204f43c5836101aa2eba3d1c52d06151e5e323864505920cd217cc13f05f207123c0c7810f2d1e861a4879f88a60f3c1e9830a8f2f33f45a08d750d8e1d445ce47818c3a05543cb835d19fa14244f68d750d8e14b469b83490abe1574183830b02120414249828d0b821e023cec41107a11e6623684790a0d1e5e67e8b410d8e35d43a88bab19fa1b1c5a08d750ea21e4e0028b588f2300145bc478f8f5627b23c4c3f507991df61bf87848ef30d741b08ba08bcf1af4019445799fa35d421d43a59af60f120d1c3dd0785050622f85e681ab068c06a8c4106ba142467e8d0f1682050206ac1a30ef203540aa8cfd168204fc12385091aae343c1bf841709f61df206ac1550a8e2c2406a8b051932144c1ae878908ae04f41d289ec88af0d7438a870d0a5a343c69b87ab06160c1c22b83468f130d740aa813f023a1c54386852d1a1e34dc3d5830b060e115e1a481050aba0f541eb839b0cda115c396476f860e00c439cc6bf0e950e961568d371a0a1eac0848105060e1574142822b03320e9439c41a38ef2068c625837f0a12343c1a38361173905061a3834906f2114c22f8bcd0282303a0d1c1550bb2105c2848cfd1a1e2d04363876f027e04f415685110f12144c0d147898c5a33fc1ac873d07a60c4c18f878c83471e241a3855d06f60674168817f834605fa3c6c37f06391e2e1a385770ab91e261b08bb48edf05543b742df8df20b7a3c3c3790d5d1df63c2834b1836114c3be478586ba265a3c1c4410c2d1e06336865704021ef23bec4e517b11de628585710a8e03523b7c76f08a60d223bbc15502111dc607380428edf04fc2af82470aa51d8e2fe85c68e7b1cf4284475781c200ea3aac25d039d1d4e1ae845f1a1912ce131826f05f90a9e25982a704611cae123813e8c031a9438e45ff83e61d322f3c34b1af613ea2ccc13f0ab3042428bc2470e5513ae0ce8a4688ab355c38144338d7a1c52217c1d9041909261ed84f2841b34e40e1414f9a260d1a09ac7450d8e157a06ac13501aa105c0a785bf1845056631688450bcd053e0a78d0b0cde114c1a3837919fa2d040a08be0829f0d64316850919fe355c1e183c707a60cfc18e831f064a0c4c64b40d5826a0354124814f0a12355c20b84fb18320f0c2848d5709f633f4363862d108a0f4c0ac8c270bfa0f742f38beb041207bc0e6415983e2175432581171735053e12485091aae105c27d83c3029e309c1ee800717d5053e2848d570492105c27d862d108a0f0c1e3845708aa0f4c5608abf1a7e347c67e86c71682343c3a9834706f6053c21785fb0bfe18042e785d309d6192c0e9855f0386056410682fa885f18742f385e3041a082c217414f8b32053c2ae4249882e33f45a085091a1e18b442282490ea619bc1a3845306f205045eb84331b6e17f410485e682831abc2728179048e0502219cbd717ca0a2e0f8874c8493105c69f8d1f19fa2d042848d0f0ea60d1c1bc8249038e071409f8141041a082c145814f02f21abc5588aad0a2d09262848d0f068e355c1e3845319fa1b1c3168845048e092412584e5078e115422b845306f62ac455686470c9210cc3258671041615642f185990bfe13fa3a9c36106ba002c5d5475182b60d8408b813f0cde192c12384530c8d1d062fe83dd0b8d10de1ae830a822f056c1b0855e81ab14246ab862d108a045c1df80d5086e303c20b84fa886f09d46db8209086d04d608b8c47026a32143a0874d1842105c2df474d84ea073a3a0c1f103de32fc5fc83dd0e7f142420b873d9aae0f0a09ac417026a30842dfcd5309f504d665d85bf1aa6105c1e183c708ae2bec57c861d0c5a33f469f8d21108a2d0468f820d041604fc0e2814f02b204d417d85e3100a19e22dfcd53082e0f1c229824709ca2f7a279cd610785088e1b08346826b074c1e985fb0b7e174c65f4117826a045c643862d0a1221146ab841709f6308c13a8db7041210ca08bc1350c3a055427982090a1233f44f68d5716821b1c69b813d027e28b420b84fb0e7a1cfc59382b10446045a39fcae11b6e2afa08bc28504ae1cbc187811702091cf66428db7184113ce0aa862d0a1233f44228d57168213cc09f473b83a62c9a39bc45f06951cd60e981088e57074c0e744fb88be0f1a09ac72b19fa2d0427d81350e6604f209ac9ed1a6e33f45a08135027e1cce0a98bb2826b070409a81088e63166c396c7c10d3d1cae27d815519fa27b45a08d37027e070408440db853a036a34dc0f10ef9078634a81e08d2f1a5c3aa40918d360242393c0f10e69)))) (q (q (q (ReplayFast.packedGroup 6 0x34dc5a4c71115792d1e25084a906a9277e2a2834a8ea7107c1e6470184e6073a2abc48313b2153e4ef83568a9b14dc3a9440d84e2073a205c40d09ee102a1d2c3a50691152e2ab854b06161d2c3a38d6f0dc21534084454b8a9e152c08487010b91155e69f859d13de1b846b785c90aae04225a2c3d3138d1c06370870096870c9441c4b3f88ba15046aa4b3d84a201de0aa8d6700ed2cee123817902912c961a9835706b2114c6b14b159aaa27bc585c4531615264e3498992900314ec400472d8d321cb2398c0f50e61266e077899a8f0b14dc3c247e98fd2052206ac53701a9045e29b81168d370a4c34d419d833a2c92556c36b1559275e57d89d68e4f1a543934a8b87522c52096c49f151504ae09682f1025526fe0ad89be967309c405f4b378a8a0d1a065c49f019518be161862e966b0a8c51045cb888e172a3e1c3bd0f8529061618a40882b12b420a479d88a61e72599c1670226000c0a28a7303992cc6255861e83ef07dc0894b2f84b22b1a596c21d03992cae2528606965306741684b258aee0b42543c2f105da2a1a317c641099e18ba591c7c50036012232dc49f0cb51cb61d4872d0d112c8628785b4963f27b435285c8963b054c59342138a76084a58dc38d06ad2c560d4859a8e6306a41d487308bd319cc2f44b0d83f605ba585c35906a9262e4c5804695270f4c4ccc1d30ba90ba617483488e0f117468645b78a6a2a4a2d9c5b30a1616da34ec4c71331106e34e870708351fa624183570fd219220d1c41703452c2602e830a960b06ac0bb4b03894e034212dc25b039d2bf60a981048c37129c06945cb847e172c30d4afb836a015257cc3fb07fe0a0a57bc36b06a901de29c807695e3062c0a4454d8a9a1722575c29d03f92b9615281ab02dd2b861aa83ab06ad2b7e32e864695bb181c14d81eb039d2b6e0ad836115192b662c28ad3875e16d2053c0a703892b4613881ee959f0f6c18487471aa22ada566c271028d2b2e29f8508959307c42ea4ac7830e06041404ac58b9e08fc2ea4ac3839e08d40e84abd83b22aee08481c502962ae6123814693bf0eac38d83d113be0f3a55bc3db07892ad629989ec9567054c6a181090d9a1c02558c3530b1e0522556c9bd099a0d52555c65d0c8e1914166858d06692aa61238d4a954f05e40f147e18a661f824abc53b12ad2a961ed8d62954703f407b803c953b19341f181df0b912a6e0ec8a999a72071254bc1d903892a5630585d0952719343c74a8d8cde15146be46e98192037443d86e895170a4c32b4a898392020a543c1c903f92a0e23083c6950303842728a7d816e05d6253823082e305c417681748edf0d7c3b7443b8a7a10ea53dc1a907520b42517ca2f009129de15b80de94e708dc0d6812e94e329c40e882c101da29be2118a6e94e30b1c04080ed14df13441e84a5d82da05ac1404a5b8786294e6af830894a30e341a94a4f8da21d2a525c4cd07292926252861e948f0ec402a4589875e16240a2816102ce16da521c50f0a1a16ba4ddc4af1375290626786410c5528f616682c30291279e16289e6945b0b343f449bb9376187c14d814694570d7c1834a2982ce15b2513c8550cad289613b86469447051c0a282bf035a0a02510c4b10461287e6a18c18943b12b411849a393461d8a50dc6e70ec928661a9856906ce16d250bc3b90b691fa626b87e8942b0c941844a13882e0502508c149052e0512130c16904c2051a507c4a306e528360d982970501281e231863894030f8c18449eb878a27a6368877293cf0af40a449e59abe0f124f1c5690ad60a8425786068b130ebc2c481b10b6927862b68569076a16d24efc43d09a60a0a41bc543106d2766241835493af01544e6c1af0289272e2208618938f10941e649c18292051414b81b502ed26fe29c813c937b0dac1a949bb854a159430f49b9889e090c04f47c3837a01523ccc44f088617e2219c15b0d2e10cc09e471b894612a41e7401380261f0a283c0130f3112ce00984b28607004c181408f8026023a06dc01301b50bf6009871a8507004c283428180260bf2102c28105c20a0a101c20505d6080a4dbc417063916be2da85af036226b60b1814491f70de41a945c591f61712384c2510e1126ae18587cd8a5a1f324d4c5c9078a268e6ab87cc88ab11541e249a184a234924cfc14b028926761ee8d549337131c15d8da493330aec33c4993898e0aec27f411d82b604724c6c277028d262e35886ec93070a2427f496f9a6e041a4b6c45f07892006400891c92c31464082495b8d8e15724abc67300dd252e2428354929314dc4cb494387a60c2249cc1db0ff5247633985e28f1f1e3c2af48fb8d4a27b237bc6b10ded23b60ef810691ab054c6d642138426078a467c53b0a111aa63548306917f150c09e48b381521c4a457c2470c8922461ec873c90af0d7c4cb422d8222073a0f0c22d03c12156100869090733514184483784a23482418c45d078d1d6622e875890431794400c1031a7d1fee69981c28ff309dc0a4464f84e20522119c19d04661eec3e287c71b1a0bec3ca864f0cf11fbe3e0880082e7054c0b9457f84a215fa3f6c3251b751fa62c886688fcf08ec30c42d781ea1a7c34e86b1149a012416b8dc68fcb0a6406947e3894212420f7c1ef039d1f862cb878f0ab91f7e24383ce8fbb010c01e87db835e) (ReplayFast.packedGroup 6 0x18ae2218449079918160dc805489d32f6c1bf8be289c30eb43024467887a12ac14142c7858e021a16dc63d0c550b4e34886eb08cd0b4627482db05a613842b982d10fde19e267ac1af0b2531761da837298a706d40b7407583920f441e78075182b020405d49eb853e08c238cc3f3079d172611a8cf489430f744f58d42865f08d46a38d1314fd067e32e8adf0c8a133c250848c82bf0f744768dad1a86018c2e4819f0522057c38c80ca8263085c0f381cc824b2974098405180a204941978022814f029c1e24189831238d2608cc53182a304c22e8c1098a73174231846118a5396e6528c9106c62eb272cc42307a137966f28cb9183e118c6504de59bca118422e8c1c9bcb379461546258c4a356a72bc4a3092139560f881129ca7109410e808a85470a8c05b47b38f66324c64d83dd17e51ece72987b317ed394e1f183db1969394605b82c703a105960b2814681a30a14068430f877a16d2068c22b061d019e03380d09c9f0994139862a9c9b17542e7844b047e18622a7c54f06a9392e11285da9c930d7c1a443b98772159a723c615089e021c04282c7043d39165708da706ad390e11a823b0ba1115e29e84569c83094c63e4c0787b2301a71fc15d021138de0d58e3689632b8425883769c7b0e345924e3b9492175271cc07114411cb607a872c8e631a6439844338a7210ca4cdc693133515fe2a1857e98730cf461c469b8d2a1a6a379c5430de506761ce819c84671a5411947a18a6e1e8271bc0bf0596064a71ac183050138ce14b82789c6319743214b0b80022fba55dc3d903b62aec3b9c7730e962c2a3c6c417060314f41bf85090e7a1d3c3c68301132d2c7629f8b1c9c5f37846454e2d8ace160c32149e18cba2782715c1671c5319742b44e27864a311a712c7231579050629e81409c470c94710c41714b5387e1e98a5a9c33192c70c4e1d8ee61d2c70dc3d9161538660a5856c9c2f074c5594e158cba15b2709c3db1c1138461c68be89c1f14cc6684e0d882e255a3b8c18b15e20e34508877104f9382e70583c48c17182c2e74d238a6a348a705c3d31333347c05481c5133218da704c9ed0e7a34143534141882e0dfc0a04e07991e14ec6444c558cba159a61dcc5b0a76315261ccc390a8230ea702c16904be051a701c4d50c4d380632e8adf0c8a278417283349bff05140c089e09bfb15042ce4dfb853615a26fcc1d31bc319746f04df787a6350a6fac4531ab537ce1f187629be30b3c33444d78cba375c26b86429bc317542e88b471bc1049e29d8126900b14ec4024dd78cba375c56f4d6187b60d4c1ab835908a635826f7c65d0ba935866b08ab69bdb0d7c5d94deb83b237a655d859c9bcf332c29d8cc4987314f429d8c38951b0d7c0a98a8c9ad7074c6b585d294a7150422e8d7093cb11844f2496d87b2294c4b6447386da11cc1aa4de588be32b26f1cc030a822fd26f0c447080d377e33486429bbb0f6c5854abb9ade1c4455d4ddb84aa00da59ec1db1679346e0e98d1a8ab71eac2ad40d381a601e2402cd3f020617a235ac64b0ba919ee33d80df0d6a20126ecc60b0ba5375e3218dd5858619a2257c4af06ed374e2ea85cf1ba308fc4e549998c9626626e7c5fb0ba11e8e1b1815d0f4537360ef83e3149f0d7c5274dcb87c6350a603c3e3180d3726141850707e60f2a6d7c5371b5d359e29c8d669b8b12241aa4dc383be350a6c3cd8707892c2e1858b0b0789040608085fb0ab6192c2eb4d6782aa359a6e0c26d029136f62a28ba09b6b0de40214daf8a66329a6d5c317060d35a629c8d689b53117c2848d191aae0c6c27d496d87b225b2527ca4f1a85369601986bd0e05368e29b835d0fd9367e0ad8d7c8a370f8c28d47398e7200ca6cec153049e2a6a0ffc15d03fd366e1b1815d0065005600a8dac9b2f06642ed4d9582b634023e8c5390fa1364e1b189ee9b23033414c82a38546051a032c53500ca348a09ccaf103160e3409c4c0987b630225ccc24f0f8f054c54c46dd8dba1fda385c1d9173119b6336811b82361c2c3e34d8f86c618226c5c3d91429362663a815d174d30261ec8c089b0302c46bfc6e50e4535f629c813e8a970f8c0ef854a9af712241ab4d7386b21fb268dc64b1a3535ae2fd85208aa7114c2a985c8969335bc5a44ced8a7205545934cdf8a7205541278d1c986f337c61b824f19d935a600a81d90eed359e127813e98c70c945b74c6198c214cc29d8c6298c3318429a8c649aa714cc5fd49e587b227923d1c50919fa27b429686c71a6e1e8c1834d4f84a614d469a4d4784e6051a6a0c45f13c9293e527830a92b7256c3a2496187c627ba3d1c9610ab915561ac87a28a3f0c9469b8d050d42041430485550a3d34e629a8be89a6710f420345c78f9a171a698c54313d934a621e840e9a4f193429a8b1e9a2f091c68b81089a4b0a7414a8146932703bc4c94d238c9a18da68dc1090abe1b1c37f4d178296051a689c2c50025342e29f859c99ef34fc68c8d5106360f1a679c0b319e533d615e828099e70a640684cf18c7e0a6c3034ba1849e34d23bec5330ef92d5e27684ef081d2d5627c84fd081d2d4e33e8642969f0f345a783d096a314cc2844b4f8942103a5a6c14b169a051a4f2c9e50611146e69b8d050d4a041c184851b0b8d180630085c8969b091c69842ab8556176a5a5c7690ee6)) (q (ReplayFast.packedGroup 6 0x128c1418611089e110430680091c02191474a82790ae216942c3861b02520a0415482c10f021a74430c49b093223da34ec69d07c91e064e7886114ca24b4533897b110626940cc8291098e08bc3c0469d8eea1acc6c687f50ca624d434e8a7884f316d417285af04f13a56251848906e5380632e85691482160c7004e199bde07e432e85690b9e08fc7188adf05860a042d285eb0cd11a1e70a865d0ad20ed42e78def047e13bc70c8e310d0e30242d582809c3313b470a865d0ad20ed423e83728c0318040e245f98eca1aac3ad8d370a7205542cc45cb843a10940e683d1079a17e428685ca8cf709c4327867b028d1f960f481ed0501173624387df0e9a09d42e6407983e6073c73183f9009601e474a84a70fc92e4e0df870b03ba076c5c947e186c21f825c7c6f304aa2e3a4d4c9a91c32115622a8dac9d4b07a410b81cc8cdb0d7c6d589968a331464336462183160514310803e9d4706b416281909d430e9c3484e27918e23bc2f088f290c303bc079886099d703d4078881884c7098c3224c098cfe1a0c30c82f10b69301615b8578825306ec0944b5d833201225adcb5d064a2d6a3c0c6930f0112fe25e84bf12f1090e22782430c31253e2c186689283250415a82b1129d2f0e7138c408b8b076c2e24ba5980a3024675470b974a1c2c5e14a498c7e292271cc2bb0ced16ce14f8e38877b0ef40de85b29d3f1d146ba843a8f9f1b443e74e9d864a280207dc32501f517e60e885f90a1e18ba74dc4770a9d3a665568a23070a26f274bc7790fce344a74ac3c9016601e24d4c3dd03be26a202cc1a100b12a1e54385c89d271f7c1e984870f961d3413a8db703a6018c0608c149d230eb41dd803c8673143419c4e8f870a0d4a733c3f51cce0c4a746c41f013a021a745c09501053a266d884e5053208c20c4c54103113a1e0f98b2c9d0b07cc0e64e8387b2388a740c4cb092126862a189a09cff079400941cb842a079c0e54e7d81ae104404546578cae1adc1f245c9852a172273dc4cd07560a0a73cc36302b6157a73bc2731cdf073c73781d09ceb0f3c1e6846b083a0a0a26cc3ef0ea50da6242836506d20fdc1f58283144213640854a21817e02e414c8a209ce712142a74e7187620a0a72fc1531cbd39be11a8149028e279c0094e6d83921e5a729c36b14a1053e1af814e9a13108c1414605807618140214b69864a2da2583c4531a1110563ef8487131a09dc20a80bc94e309dc578498b960e29c472948e386c216da33dc1cf1586004a197cdb7065e103225dc4bf0975016602c8025131508461128210804f03cc24d805b004d046e2028519023515e626385790cf506760ce82b711c539ae134864905920742734c2b3098a037a21cc2270872007a102c27d040a0afc0a24dc787e20f3a572c56715ca15aa16ec50f0baa173c0fa861885b310fc141402194f6008458b42d785ae0b6416e8a2f945e371a361c6c30d62293434f82d9003d398e1fc83cc8cb70a4c32d4e5d89860e6c3ca468b81e2127c42a80ca8a5f14bc3454cf5837a33d2193c519064d066e0cd8048873f03bc1cf8afa88370f0425b841a95f7131403d47c389fa13dc57d83770f8615a2310c3b715f512ee2f08676892f1a5424b84bb0c42289a275c69909d51ba626086e885b70b0c16d4b1787522c5a6ccc3ab1b31391614a82bf050128962448a248c0b0ec43024dc981ce038401c8149142209f26d3c6ab1a15341e66681db1911238e47180de98c7318c5b94cdd81c2020a631cb8103b62daa5b6cc6316d9301e11d821e8f371e6c08442c7858e03b2377c6ef01912e5e0ef8b96980b301c66d83dd180930266048cdc971f1c5437280ae971b12e41cc833f07012dbe14b8279165f0b940b74b178352012203ac4871b6e01d43a644f5810a022c22484f4962303840424b079ca610942de80b507a12be60a981088547097c1514ac7971e2dbc0ed8b8c955f10f4213418988ba346207bc0f70311119e07b8466954703dc722454f81ee153a197c0f7065d049607b81248b9303dc2e44a5d81ee37222abc0f70aad288e07b8af8941b03dc59749cd81ee2972476c0f7158d1f7607b8a228f6b03dc506401381ee004a283c0f70a0d12ce07b84b2860703dc181408f81ee023a06dc0f701b519be07b8da685fb03dc17e428381ee0a0a140c0f705010e961ec83a48a2b0c941848d0706950ba62a0845d05d1039607287dc8677014c19d89cc8a0303842ee84ff810a13d611c809e85e70dfc28a42e786be19ba111c6e51ab503f629b8222818f34dc47640c5818e031427f40fb87b6296a07bc7b50a021ed407d82f301fa03dc1738aaf16222a8c01d84f5071a0de40bc8b0704262c5c13987e88a0b14f439b44f585e613d407e80f70a0a2a8c01d818b07212b8e097811285ef05543c742f3955e0bdc17382f31cba0642179c0f701fa00ea114c209048e074207dc0fb15c501a60a9806881f7398c07b80fb045210940424229837e0bcc07b82e701f608a2733c311079d39961238d229cc714043dac0f701f6020c2fb80848a03140427a80f70f6939861b0815b0b6d397e2a2813c9cbb163c55147059b5a0f8c38247b581f61ed271ac4f90671344e0f885d28cd7133c1e846038c0619ac23684ab079d272e30c89cb0fdf111c1e646eb8c06292438c861e8c7b19a419a84d507a1) (ReplayFast.packedGroup 6 0x16602c83e8816702cc2ef40478cba159c6f7801d053a173c11f860d05aa037414086810c8a38c413784a3008e271c24640479bde19742e7823f003a159c30682d501ba36fc14e82810d02191413785df1c62128c73d82c11c8a172415485d90a8e16e430e84b509960dc4108847507ce10ac02380f1093612ec271893f150a1a641ce8afa89c71a4c33b88030df21e541ce80df127512ee4fa8a61097619da1f3c42b089e1fac6c6887b0cee037c34a889f127a0f9c4954475853a08fc14082a90b7211d422787eb1b1a21ec33b80df126d11d64ea893514f2301452c411b8352046a108c29d047e0a041548475044a12ec33b88f313a629b4535829304221bc407884ea89771ffc378821088eb27f448b89b1180a27c21b8c371089619dc3fe880304021be42278959121e39a44bb444b931226544bc8991115a10ac34a83e7873a1a2a1b8c9811212251c602897085ab0d9c1b6828308fa19fc71840dd803a058c172865d0b9e18342b38def01ba0dc41b782830cfe191471884810376134471981c90115037632e85cf01ba17ac322423388560ce206ec2d501ba00740d981ab02d619742e7860d0bb2159c6f7829d047e151c2dc861d0bd617bc2f68e31004a0f9c23a80b31cf6028413a837303fa0e5c02b823314ca28fc53c88610862266a119c0ef0e4e22a446e88e7119223bc47a88b911f2089421884c5056615dc11942d581ba19742e7860d0ace151c30e85eb0bda38c401283e708ea02d40598e7b06e624cc4938899126e248449a892d072e1a64261819788621a2a06ec65d0b9e159c20883e70bd637bc00e829d0cba173c11f816b04ea07f402b87df014206cc0d5860d0bb2159c2a385b90c3a38c413c8475090202cc1418e7b06060e5c2f7844b085603740cb80ef09820ce44fa89b5180a28220cbc1971129037606e82d5056a12ec3fe8201089e249418a8928889f126432942d5927e1c9c44f40dd885603bc26082b306720374023887b09361ba416a868e8897112c260844f0566037437a86f90de2200c25d82111301113e463872713f5112e44b872712610ce634a849906710f9e32e85cf079a0f9c2f58e3087d313dc27e83728773191c32284cf091a13dc27c84a30c32159c33e83b3836e16d2012c02507660ee21f3c4a3091a13c41b943398d220804329433181ea10b475042dd89da128c6eb42cd844a0ac410742b9859a004a08dc22502350a4634a84990ca612f41cd885484f319743228e310946134405a848c8377128c2658282804b112c198401d8cba15a42e785231c2a009471884a31bde19742b483b50b9e08fc00e8619050617bc2f684d10115019e24c83e90d6e194a023c8eb1202227445e88cd056a15e200ec65d0b9e112c22784ef1c2a009471884a30c8a00741df85691bde011c0f98ac904ea09a424687e506d606ec0de80230019011e32e80470b9d0166004800b03f9011e30684411c8d009670a865d0ad20ed42e78def004a128c26782830c22183470040259c2a19742b483b5047e2b7c14a82c3050216ac2d280250bd6375a012c4ef1811007632e85690b9e148c00e86470c8a17ac700401d8cba173c2b48523003a104470a83b5004a113c12185eb0bde38c42518046804b0074012805905820af4208808880b337bc0f982950cba173c2b485231c2a08fc14085a500ce01647184067876a09e40048e94804b37bc32e85cf0ad200742088e15076a019c251802503920a4420880868523113c023c08b09a20a0a012ce151bde19742e7856900ce0a54291801d082208fc0fe8025089e002c02385a5051f0a042e482c1011107e61cd868a832f2454489891b025312f41cd86950d15011e25183b506e6122413c40259c2a128c6f782950cba173c2b48523076a0a0c16e848104f1007670a865d0ad20ed42e78def047e019c251801d1cf6141c14184d10a46186459081b1037a01045ee401d9c2a19742b483b50b9e37bc308801d05da0a542da85830c8900766f7865d0b9e15a400e80670cba173c30684410896113c30884291c2a128c2b483b51bde08fc2a385b90c3a38043228cf3004a0a0456c85c91c8a16d41608571008e299453389a5139e28dc44188ef14aa27dc4968293032e127c094404790c21a7402388f711f2237442e88b11172239c46488990522065c094c39b044e264a023c0f100b621d4446888b10fe1a4c3298e5d0fe900960ca81bb036206f40948861008e269c445898710a223dc1178025051e016c43640478d2a194c3f887f30fee1bf435883e5008e217445888a9117203cc148822f05f60ae447c404780b621d4433880f004a0e9c023412994ca33ac53389a512f6273c44188ef0d2a0a4411782b90fb2032a033c23f1c622b7c1618295050216ac2d280598bd618642778dd6803b19742b485cf1bde08fc0fc8129085200747188adf05860a042d585eb0c31007609484e309be10a46f781f900ae385432e8569076a173c11f85470b7218742518283099e1344265801d14ca24b453386530fd6148c6c686190bb238e200ec3b50852128c141847d0996120427384e30b7218742188435003a194c3f886fd07ce0bfc1b9401d847e28fc4d3888b0a5e0ce4033801d11ee016442841299bde07e409480090d0d04a66f781fb03e607e402b8e150cba15a41da85cf047e151c2dc861d1c32))) (q (q (ReplayFast.packedGroup 6 0x280c49d8a850bc23012079c12901e607262bb8020832f28d44fa88490236297a077c01f0cba173c29480ef148a0c5453a40ef8cba173c00f860b0a1614a42b38611011201ec29580270a26151c0778d4d0012019c01e80f30aee2f1a094c843062a2142077c1a701261eec3b380ef01e7275418a89c881df0e742bb8381067a0dca06ec647099e1912049c39d0b3d022628582dc80f70eac73d866f1c61009e32e85cf003e184430585130ace37bc00e829d047e151c2dc861d00f6142c294805905ba024c3228e31008e02cc0dd8397076e022403e82c10502065406e80ef12fe26544b58959115621943498431044e25dc261802681df113c32d88a681bb1fc43f98a4d0f82167c4b4886308722552049c5130a8e187404882b909aa0ccc14187df072e0edc2ef80898112137404987bd0402194c4bb84c5121d024e04984c510521a244ba4093921a1c844814089811222944b2882912ea25c44bb849f08621cb2044c0930112263c4a6819d121d024e48480ef128d0226049844f06721fac218887b120a29dc4a2407b803e19742e785290cba173c00f86110c16159c28582dd00f60d9c141847d06ad01ee32e8def0b9e08fc00f850b0a26159c00e85470b721874033807b072e0edc04482b9012603cc4b9890b12ce25ec4c384c501b903ce07984bd0982241a079c0f3046625dc18a896a81e724244a3897101df06744be409381de03d4411408980f60e5c044801f0a16019c32e8def0b9e08fc30580590a26159c00e85470b72187432280470166250407984bf06e2024c34a81290bc222844a8819712a504a6225898081e725cc4c4896712f6261c4c282d109860376218833880f7007c285806700f619742b3860b05ba0dca049c9950bc2256203dc65d1bde173c11f801f0c16142c02c807a8113007c28580670cba159c30582dd1bde173c11f80591bae13c41b9807b800a00244dc808880cf007c32e856701220f3413c40599cda1e5c15e821e808f0afc009401f8cba159c6f7801d053a173c11f85470b72187402386190486374472684fd09de10a406e82b90422019c02c8d7b0bbe072400f807b025215c46f886690592022203dc2fd147a360a00fc5df00f607e4079801f045e095c04984bd07360ce41378852812723a40498a5e84df03cc25e833911fa126c02d82d684af23d453a809381261b74065422f909a23c45348a6314ae0e9c34a8256803f08bc20287c513fe007a0fcc2c3074e07e442d8885110e220c43e869904af12f434541f9874e03d412b888f111207e44404257874e0694591840480f7177c03d82c310e621e443a887710e203d412b41c9836a014c14082cf008501ee07985df039201ec167821f010d01ee03d8a39107a28c451d89c3123e1a6424f826e80f7126c02d807b1082291451989c512461a54137c2b7073d01ee34c826f106620ec412839d056e20fc07984bd00f509be0d3822f075228ba0e4c81511be236446e88e104ae236a033cdef0cba173c0238dd10486019c0e4808684af0ea40fcc4bd0465019e32e8567003a37bc0f98b351592173c0238dd1079a06fc108823f01ba0ae430c842909de13f427b8e4d04860d6414e814b03a6151c2dc861d0c8e09bc6a68149091205bc6c18c5305ca065401183350ae2019c0948b6103f22db412b80c316b5095e0848da516b507e60fc8859102a237c46c88dd11c2236c45a88d101e608bc34c83a9097a1264156898283f30a1c34a865b04ae07e4405428790f2016c51d42578fe21fcc52687c1151621dc0498a3882530a44094882712d6259c4b48965093e0b52094c129064e0e9c34a865b0d161fcc3e08a8b130a12f44ba4129905a20a4094882e80cf008c143828904ae209c5b4806685132d84144805b05860a3c5b483db0d52304a144cb6716c62da43a4428780460a4414383b90caa113c14488d287730ee447042878fd61fcc39787c1050e2a2c2028814850f0a1c1dccb6916e90a4645288a31026229c45488ab097a0e6c07a833884df2cd41e681bf05720a742a3861d091a02846db87f9059239b417e82810ae20dcc629819505fe008c137806701ea095c45288a3114e22a414888aa84af0c9c39382930cb61fac3f9872f0f82095c545805b10c5095e4af8947055a095a193c97f130e25dc4c7849b05a9019e4098809105620bc02d806684df2d8419380f307720f9c34c81f9102e205440f8819103612f413741f980b6212c423884f107a12f40fc43e7903a016c42643b9845e007c36986d50db21cbc10087c115160a1c19888e9062a23d2198c0cb00b629a2143ca0b138a0a1c46f4327851e0b0a16ac4bd0e610b0e4078807101a202c0948810851f0a3c444888f10be221444088770d2a126406584bd04020cc2147c3a90b361eec3e2872f0e2e0c9c437886910b20a1e156828704ad084606e865d008e37bc2e78dd1047e18642b3801d0422191c1a68059079a0ee42c587971b6d01666f7801d053a19742e7823f00b1084606e865d0b9e37bc11f80470c3213bc161858b0cd103766f7865d0b9e08fc00e8567008e374430c84f709de19147188e4d01ba090c10882e502d6058c0d981b51c66008c1e681f3091a3534006426f873608ca108cdef0cba173c11f801d008e37443228243053a0a3a06ece310cba19146f7801d053a173c11f848904ea) (ReplayFast.packedGroup 6 0x73a193c1091aee1c0c1e98d0f0f7e0f3a18ac0f1093e289a013c3a3004d0c3e5288b1b071a128c357804301d2123a0c3cb47088a0a0a009c181030e004c722814685fb0eac1b942fb87b23882177c00116b10b7612c82d7935a0a0216ace9d0f9a37ca09ac537086e0d7409a42d18c060a843aa42cf84ea1d346e284890b6602f2166c27115e10b0e20b86fa8583122405f42bb87b23822067c0cf094e1c6215cc74b0f410ade1528565160908f6317850f148108de11b823d03990ad62ea856d07a635b2159c5fd10410ac61b08d94855308540e6429195c20d541b68282851f0e2c141428987da10741e542878c96373a13cc2550de622cc31a426f8a721672136c1df1639029e053806284c7340c6978d5a84af0bc41758177048b08140a3423f88d60a0a119c3d300362e92117c5d10baa111c3f3422781e2126c34742118506101c1b7820f8b46159a03ec42b00f9067e0cf801a8403150438340e589e20392023c293008d07ee1ee845483f314e473c41c984ce3942092c2bf024906f62a082ee81e70aec079419b874e066a0d2c4a31b31059612c8164833b0a6c5244197894639ea0cac4a519e104ae7358dde82531104141411b8a8a32b2088c3b706e903ae10180ea80430c9401040f586c610ca079c4c701bd03be21f83bb0505007601e838f003903b61ed873e81d704ac12240cb832200fa048c65f04c502261fe801a80fb124c20d4067837a0c3a02dc38d1af5014e5c9870b172e2e7a023c12d093e1bba013c49d0d32154442a8658803f141c1e8401d870e0a0a00dcdef003a006c0db865d0b9e08fc14e8281004e09b4134801f0221009e32e86450d021a1429185b509fa186200fc29d1619006e6f7801d053a19742e7823f0a8e16e430e8567003e144c3058611011201ec29580270a1614a402c801b0c8e191406e809105720cd4141805305520e5c0e8806706660efc3ef85df01d604a4023805700b5011e24d8047032e01f41f287750ef621ec3e080ef127639a4501407d89be10c44928a45033a2722023c49b01e2011c14980cb044a195c3f584df086221ec4898a77135d019e32e8def0b9e08fc00f860b0a1601642b380890c22006c06e828306ce191c0e88645066a0b9400e829d0572016c0fd83cd01e605ba02dc29d047e0442023c6950526032c3f987f70f820bec0778199034a20d200dc65d1bde173c11f801f0c16142c02c801b008e02440454047803637bc32e85cf047e00742b3829d003e1844305808900f6011c029850b00b238c401f808b09a20b0405a80ec803737bc32e85cf047e007403380570ace2cd414e801f0c22182c044807b008e014c28580590a5214ac01385130a8e16e430e80931c6206ec1cb836703f227341408aeb032a06fc108807d003603d408d87eb0e520724435805b13f10726112820f05620ad44ee40f591d223f447f88df103a23c445d885f0932130c21880f50d862d7208dc3310cb6223a00dc699003603bc07887c50f7a080432d819702360a1c0e4805b093639744494211808203ac10884e9032d084607886950526032c3f587f30fee36343e080ef04220bec1128a0513e626cc2618d590cf108461088a0505762462108c2b105660ad448841f980ae0a741348111822207f2094c11b01961fac3f9887b0f8203bc108409389aa3752033c01f0a1619743058067012602ce71884d51bad024e033865d0b9e37bc11f801d053a159c00f86110c16022403d804700a6142c02c85290a56009c28985470b7218740dd84cb0c8202cc1cb8427077e1f7c09481f9032e046c24d809300fa07241f2877f0ef6048c3e080ef10a62d744ed41c9886a10c443c411b947629a44fd811b109d024e07885b90936089c0d380930f8a1acc1f28431139207244214227927629144ed8a85056e10c43498afa83f3151c24f80cb0fd61fc43f9887b0e521bf43e081f901de08441f284df0862271453b89228423295c4978e6913f107e62a3807d05820a040ca81630b3e38cc0df81f913a20b344fc41f987ca10d42188876825316e4094807d05820a040ca801b11d223f447f88df103a23c442f84c30862126416b401b8b3e1eec3e287bd1b1a006c1008211089e07e40cb4211809220620fcc901119a0ad426185730cf104a62dc80eb81d604a40cb881f11fa072445e41298ca6113c26e88f111ca22dc0ce889681d71fac3f9887b0f8203ac077c1a70b3d03ae47488cb1cd2226a033c65d0b9e37bc11f801d053a159c00f86110c16022403d804700a6142c02c85130a8e16e430e80ef01d60e5c27883671bae190405980670252389c22787f30f82368425981950b3e23fc46585e111e904a632e85670b9e007c308860b011201ec6f7823f003a0a7402380530a1603ac1b384f11bae03bc2a385b90e4e02846d040678cba159c2e7801f0c22182c044807b1bde08fc00e829d00a6142c033804117cd03ce3fc848c81d719742b385cf003e184430580891bde08fc14180eb0a16016404540eb8a1602442688e3080a70edc0da805305060a04075804281df37bc32e85cf047e0074023801f0c16142c02c85290ace1844044807b0a56009c2a3819701e60a0c25a80ee81e7151c32e85670b9e007c308860b011201ec6f7801d0a56009c294823f0a16016402381970a2613c41b38dd700ce19040798a7513b6)) (q (ReplayFast.packedGroup 6 0x2fb2114c55704521c860028b6a8453312c5e18c410b963144627883907a60f341e7841108a62014114803685f3054c17c425f84be08c405c471791da0522383c45d0e0d08061af82008e17052c6bb470786be358a37ec039010908e658885dd0472279c10f46fb83ba357237cc53d0a6e331237ac7ad1bd91bc6231825515b51bbe23182551ab5046e2a1811a8dd30d7c051455999fa16745a08d6f0ab235f21cec1df07390c9e2a283268cff19fc61d46dd8cf6329c29d8cac8db3327c29d8c988dab379c29a8e0e8d332e142f48b7e8d271a4c0ec86988da719cc50346c386be0e4a223c145028e0afc22382048cd71f2c24380b28c4f380c33586268d6f114c01b46b383b210d2354c1d917e91a8660a81d08d3b07341c7820705c609fa34cc1dd18991a4e5f681db17fd1a460b381448cff14f42a08c648a3709c45688b3902ca29f2145c28b0b99146625a8b90862b1eb44a442d18a8a150463e428b8516121c13a82d10c8d0a4e1498314895f151425743cb87ea0f2a215c36b085509e62a1827889c3077c28d41a7834e14621d6c4ed0cfd0d961b283ac887f10fc270468b86d615b2344c3dd1351031607880c480b308d402c468780022e12342c1df07c6018a33dc5410a7a3342162c0a50cf60b14327468188c6376a33fc4a508ce0f3a33cc46f0e3112b624387df00e701cc256420f8cba083a33bc009096d19be37287028cb709dc272465999fa27b45a08d37097d195e1e983dd003633ba039c0731b6112b66d884ad1d11195604c8b108ca70f646bb4095812a2c42254c4a9080d0b9629e82e4896f09d43a680e115020a7c6d944958a8a12d2216c1d9085e070c0a58723028e1b3c37282471a861f546ad43a188a601aa169c52d1aae0c2c18483c3078a12dc24a842d07420b4a317c2770ff238dc4c6462184ee2aac3fc45cd890e17343a68db704ea01d43238235040e198c168450586fe141230dc4f50799184607b8dc10501182e10d82808c07082473e44a183be12822f5c3db07b23032053c1d9014d17861af8aa48bbf091c05f42b79b8a1fe44c682b7144917261c6862114a116e63f285a51c5116d62d483948b670f6c5a487728b63074c6fb459f95620adc2c686448b37120c4b142c7813a0b1a2ccc1db049e34ea2c1c7031c4915fe74c801a8a0f14cc6c9423d847a164a281c5391b2513fe0c5814489bf13fc61444038806006a26ac14f0a0e135460f8c250a1e30a45b284df1836388c1ed800117d5034628180d08a0f30742b983010a0d15ce0a78c1e89ff143c61244bf82a616620a7cc1d029e12fc2a08c2a897f307425f8506829f307427f8c0f09aa141c0a783250ae630642bc8beb03b22f2c0c5814502962e6c1af86a88af300045b2457384e62bc45e5414f984a0c9429e837f029e2e6a291c3f90035135626a8c2089ff30742838c170a8a12fa26acc1d0a1a142c26a8c2509fe141e26f8c1a89ab1354285850d183a148c61c8c0f18523094615837f1bfa084c6b781790a0e306c00483e717d6309c4cf8dac80270b7400981ce8aa31994740452389aa142c60e8c0f184a14f4291800917d639dc6f58c188a532ae40e24523984a0dfc29e8c1b0a0f215c5cd44d589be13521f3c3f5099e19c43c483290a520f9c16c44d5983a142c28684d51836309427fcc290f1a307a26acc1d1836142c26a84be89d716a42b343018a7a0c02274c45d0a82142468c8d5707830c6c418433f864a1fb419f89b686030dfc1808e0907823462273ce9f0c110c9e1af815319f604fc28b8326821b150408689de89c735f44598d2289bf00145b2418986fe0622144c4f709de124414444dd9aa2382a26ac53d0a8a30c219ac45316a504d61ae8537066a0f4c09a8d770c96074c54a44d18a821d62267c3f51cce1e2418984cb1cad131e1bf81bc898b0fd43c4867107963a02260c541082e1d6225fc4b5173512f61af89ee89770d7c30444b586be34343ea89ee895f05541ae84ae8967192c54944af8bf20cc43ea834889470f4c00d449f9aa21e2a083c59d13da20e46b786a107a635ac083449d8fca073a24cc7d70035124e12385bc8027004c0a442dd941a099416e448d83e21de40e7822f057a067431f8667166609fa23ac46d0e31115663a8c23065e332a227c35515c212ba094c4cb02510b6626582d885cb0dfc42b427b85ca0bb413d444b82a615fa163c2c70109111e1768192888b39d423b83ce88730a6c59843af875e26f221bc3f50f12023c189443584a60712215cd4d15ee10ac2b5438586520c4a147c385051d10ce2b5856708570a94595442995a626f42d840e9884603a427a441d888a10fc1e6441b88d6371a150c35306aa0e0c11f41b989fe022a02ac5d30542173a008c1b9076e004402a42a18542187a202c0c3171d08de737823704b209943da87dc87cf12942e743cb9ba6129433840938c8e024c321417182e22c140a443bb8d7a34021dcc4cb09a60d3a1d6c313075a0d4a1d5c5cb17710e8e1fa801a873f0fc423683ce873b0f8c58f439b8506141c72c4397938e10941e98b0707a10ae63b282b887030d8c1c0438f83a20a540e6438192b60c1a11fc477047d0dd61b6836705050dce61b837304aa094461a437399b230b21b8c0c306731ce418343359bb2346c305433385361752198c30b1aee1d140e98b410e56) (ReplayFast.packedGroup 6 0xebc1d9411d86c20472396c5411b511cae0ae8380884f0cac213472787a61bf60a5879a85f3150c17c44e388c6095427146e98e56153a2acc5430ab11b6e0a5824715311b4e2318d5a8d3b1b5c68f869c89db118412984ec85f3094417c457d8ce614ec2be46b79be61f3c6e5469d9aa2180e12984611506180c0e344b186d6371205ec4891b8a12c405e468583ba1d0233fc45f0941196623184048caf038405b463981861a12313c4530a9d18962298688889b14e422645eb8036197406e8a228b6f0dfc07e440187a6006c2f586571815063e229818e87fb006c1fe84010e5211f42db43b38d160ecc6a6458582aa1b6a2c0c6ab1acd156612886c8899b150c32c42e986be0ba2072c4cd01c913b63598d7f1ab5134e20b80fa880b054c202448b82a61bca226c1550ab110de23f8728884f0fec1894369939a15aa180c4ed09ee109c0dc40618ae2018200bc44d002e027a01cc0391441097e2318e491436356a093cd5b1af2049a05fc25f017d078e1b486ae81e7312c030c0f3016639dc5e680b306020cf407980610b963144038814f05e61d84054875d0d5a14f41bf8c4f0da62cec0f1407184e2103407084e5016e01c423789ea86030c04621406f85c601ba180c0f300c2172c18043378a9e11dc2358729086e004a180cc4f00c202cc0798e6f048e153c229803718a103ce625806101661dec180848b082a0cf426a853d06fe2dac5ce800106be2fb421d80c30eba1d6c3b086ad1a5a1b5c680802f029605140a38179048e0cdc2c080ab162e1bdc07944a781860d7c19c448b860201842ab8c4286032f343bd83010a7a0dfc42b8b9c8763118c0354301987e1c9c03083b10602310c3d08d3f1a3e31443498435181d0ec603083b1060a310a1d8c0610ef631841d889c70a1a0f4c28488390a5a0c941858ba306c6317a1d8cc4318a22e746278c490f42364c60783d304a61adc1e743718762275a16fc22905bd0c162a7846b08ee055c39441af84522bdc556836b0e5a11ac39483eb06560c4a052c48502162b841ca84d307a101fe1fa86710f12106c1b28477083e0a0a030cc4b00c23112037c2f1042a1e52030c06f00c21dec0598e770cfe01fc10e80a509aa36a40df858480ff39dc03f8305035e13543988c42835f39dc13880e109ca02dc22984a71ae2122c26681af18ae319c2638c68860b39dc1bc837f18b6316420b889118ae06bc26a8c111506255c3b58247108a1d940e841af814a103417a86af043606bc3f2406f80c201bc059833d037e0c142c28bd0860b39dc5e98e6f058a091c5e484611c1901be03081bf067a079c2868061016639dc18081cb1cee31446278c0f0ce6105c230862500dd01860308bcc860314ec62842a386c60dc2030c0611889025e13082770ff203844768083012e2a02030c0610ef60c046214061987e02cc3bd82a3056e303c5ce8b6b00022fb41ed80c30c4e0f0c55b84110632114c1aa835706b20c143a2874b0d721b4401980610296023437e81448c4f2fb417f87691aae1b2c6a181d30d2637845a88c4885472dac62880010a761e020e5c27101c2193c1518a81039623b2312c2471cdd116e04e842116210b7e4de8aad053f10ac1d7839480ff01fc5e8420b88c2094c706407f8d3a2f3a03cce851cc601fc03c40b38166312a007c00f007502ce0598c3c82af0fb43a940b38ef6055c1bf86e91739024e1e883cf0166024c2558d2882f719cc231862482af310c5e68b6b0ef61e342ab80010f5a055c2e58627189e3144339853f0416091c5ce8c0f17da153c229817a8417073c5ce8c0f17da030c12a829f11ad055e3c680010f5a155c61f8c5102ae09444e3874907a6114c2358477173a303c5f685031aba312434983ed0e51055e6288157189d05ee31c8d791ab5055e128853f0e12233c41b8d0b006e2b5456b8b9d181e2fb40be817b0dca082c355845b018602ac09f80df02ae0b7a3d6c48501c228844a54071839e01c405b47a1890a1e5e03983ce867f105c69f85091aa21d3c19f83c68f1b312c3c68c448c07180c05847958fca07323c6cc3d0e422dac620853f00021e067098bec8ef71c84620477591f60c723b2c2090b3d1d661db819705e91d2621283d08e63284c627469d898e2f4a312c255021918560a58e288bd30dac4ec45b7851e0d5a2cfc4170bd1156e698864d0ab5161628681e687df1a740e8429f853e0332114c36b083616da0f3c1e71885007e1f5801e83cf08a43988c3f188e079c62283ef0e4e31045f68d61071a2f321f7c585187a167c628853507dd167e1398a7f0b3e351a2c2c53907df31241b58a511799079e7398c0f03ce31042ab8c510a6a150c6248c3d1cde153c132825908a611ac23b82d70e72034c5f683ef086f0fb40f486150ba50fbe1238c4d1d3a18945ce41e783ce30f42a78e7708d6314429a8c4906d626f421b858483cf150c2ab8c5081a718ac1f781e701a50b5e07b82d68e730dd4150458586d60d4c2c2842a8e6330fc625853f0a7630f473b8c508e5b10ac1d785ae845308a43968c428e5f06542b6472d988e1c846208bcd1ae62942395c23f07de11122dbc43713790fc61ac85b686d31f6c17a4351890a0f3c1e8843d07e20da41a84729851e0dd41a942298452310a393c00116d50d461478350845330fc1148c450e4231047098b6b0002))))) (q (q (q (ReplayFast.packedGroup 6 0x15e07f80bf0266015c6f481d303b21a4c5f98bfb04162e5202bc133017e075c02b8c930aae327c6f481db1936398c025841108a620140e0803680af04cc6f481d50b3a35bc1d780bf09de155c02b85090a5a1a1c0008b7d16b22e046c7850706c60574731878f08221c94400420b8a0e0d8c0ae83d30d6a1e3a0ebc5091aae1d3c3af878b08a60f4c1ab8de906f2074c0eb81db136e10c4327844f0a121d3c3af845306ae0de44db835506b2105c69f81030fae0c8400085d716fa2d6454785fb02ba1e3c24b85e2835f26f455685e9045206bc14f40bf8266082c00480bf1bd203fc0ec869300fe2fda105c20b017e04cc2ce8d6f089216d4052cbdd014a111c0a58109093307645e24449841604cc2ce8d6f075e1c4405f84990aae112465a449981fe12641828cd50d2610d43d08c26893332e45fb86b3152e307c1238e051501082e05f813301fe16746b783af0472082c1fe855719690ebe0ed8d171a69082e2ce87110d0e00045bc83050f42318c21a8b64817f15fc09980bf04150dc66f58c00841737ac5e240bf8afe04cc05f800516fe15fc09980bf0416001457b845306d60eba105c0051706001457b8453082e0f1c3b58b850d5a082c1b88b64817f1eec05f8deb1802126427a47bb9bd62ff205fcdeb18063004105875f17d6114c23980e1017d1c8e6f58b608aff15fc00487db047115fe0998471047200045c2862d0d5a34fc34e8b6517060dc61b880e106f22a9c021423980022d7a099c239191a3224703853b0a6604cc2ab8c8282672ea407f82b7183204cc247857f0d9b00145b9457f97e20efc6438c7f07b61e2c3b987690da235bc3528d4302be074c717448f80022dca11cc239091e1b542ab8582891f123c2ab823901fe15fc24782b71b222ebc5fb8c1f01861e4407f8bf703b21124101840b0f66230a224c01b0cba37845a38d33080e112402c80868b6b155c5ee448f84721f242da81af091d16d611c857f0eb2199c3e486d90b6a14ec65986a70f421e5a353c1d90d661c8c3678dcb060a33322dac2390afe1f2465c87a10db2199c0ec875901fe1e5c6c880c3060a33541018dcb07c61b344618747168e34a435388c48b0732cc2998cb08aff1f342ab84ef80022de2247ccb30a7632e2238c00116fd08e62da82390f7e16cc3dd8409800a1ed211cc5b5077e13bc55689bd15ee0dac229823908e20d941ca8005075f15fc5b0868917010d961b584fd075e0d9462a8408847313bc57b8453077e26f455685b50cce1f242c180051aae0f1c20882391b920c0424744ef81fe16d41df87dd056e0984295801b0cba37841e98b47080e074c0fe84ef05c6375c3348453155219123eec6d90b66199a2dac5b500021ed22dac0090f9a16d43edc3fd0fb3193c3ebcabb0f9f00045c045b580122f6455d8be50036022428883d3168e2c9403d84d718aa11f42da47cd80022e1429d8b7e8f932f8c3e2c53b17d11efe6a98bfc8f7732642998c968f6b2df42998b7e8f2f30ac29d8c248eb32eec29d8bb48ccf2ff429d8c028c9f00045ba452b81fe1a4c3d984f50b062d2436787731756350c60d44f597fe2aec5f944bf87b238f21c2c7150e0612fa102c36f0709022e1c781d101161774073827e823f027c08f41f78e5211ac148404f8cf2013a0fac4530f2d013e3cb80e108f6055c00ec283009e0072072c0050f2e0384072846f0c360f2420f82830eb23a4418940e9938e10943a480e909ea03843f141b182ce002c0a381451c5637840d881f51c8904be0b38003028e155c739820505da0bac692866703ee1744295812e8b13006c32e84830b120fcc5518e3089bb094c26e462f86a60d54235828e8b1318341f685ce824307d4090811287d3059c00d83e902ce38ac23a8c5d1c29060e13b84e50c5d06060b38147028a155c0c18039030209142c48dfa807300e405241838aae059c1c48739030613dc0858e050c0e16242b44039890a252c01c810a8c270f8c2aac1dd0aa906061ab8167028a051c2238195030228620c1c167028a0914001818305d634945714601800617221c4c4770711155630081c50c961c8c2aa8a288bdf082474645a58c76164a1b4c2810b4a0da228dc2750f522a02165c45f0161079616581f10ef2073c0f285ef1a2610e42e842cb8f7607c43bc81cf04ca09641408e430c2610e468941e583e2073c3bc822f0872187c27b8e9682cb07943da89e282c3059428d8acd0c9e058416582811cfe08546dc47bd83ca0aa2350c50f0a16186212dc2750fbe121c3e58a1d0d41043e0878e54823f2a040708a8880830e1c020410f821e047c12d82808f77058408f8e548f6b06c472247ad8a82118c68a45878b0e16ba158c2b90d7e0ac2020c18519ea0102134c21b04d207422f9c5f31c61137623084dc87d30fa470a46838d060842254c3e316850fa61f484a886e30dc41a941e383c60edc17a437186ce078a021c04306e200ea173c52d1a1e0b9a3cfc4530e910b9e1af879f05cd1e5629585d08f1b15143a847818766285c17686068ef703dc2c940d385d6034a37ac2ff0de90a4e34a82928eb313f43ac43ad89f20eb20afc1df02bd1d962a78e6f08a639923aec33d08a6117c26a82770f921fe21c4c38906ad16862d0842a8ea7077421a47418a16079a03bc1cd03a2074c12380768e63095405843b39a9a) (q (ReplayFast.packedGroup 6 0xbec3cd874b1772054c63d82c51692075a101c7b30a16143c1018bab1882326c5f98c1b192619fc2508c9108a60c1658d8bd88407080c10ccbff17ee2fe47418c008407080c19283090e961d1c3688d510dc20864669878b1969086610c8df3041a2ee210cc69303be303c622896d03cd08366f98dcb1851080e6108caf197e2ec46238cc10346077c4f48dca83af31fc6418bf1191a134c64241af9b16357c0d14187864a0c243a58711038a07745fb8e2318010406528838d1636062c27f86410b2600fc2b183bc81d7015c07940a58a1e2ed2044c35514960d4a02bc07b16e6001403d8c7f00fa320464480570a1a3214273835f175101f603d8b73000a01ec03e8b7300f62ea463f805701fe0294641800117e202241ed8c8b057638740ef8e070da20adc50f40898a1a32146418c7f17e202241ed8e07168502965d48c7f01fe14347398c8518320c945eb8001138e0c145f882031b222d5c5aa81871916077c06188c080fb015c286807b1912321c2998c7f190a165c192872b175101ee03d87a700ae029403e807b194e03ac2868c990aae32cc55d847101123332075c07b094601ec668807d194e02945da847117fa07646f485b319661f2473986a71849029603e807b194e02943d38c9908e22ff42ab85b31965029636a807b0f7611c403dc07d014a040403d850700ae14346488ca3064a2f6c0998bf503b203ac65483e309c21e6c38e8b4c81d7197400d87271bfd01ee02b850d00f6015c05281010a1a098407f83b3155a26f457b8009035e197433081950c76001434983650292051c141839511da052c307820d04121e64075407b80ae0294080855701fe0adc03d8d910112102c34987b3040614ac4618baf183e030c5fb408981fe0adc130865d003637841e98b47080e074c0fe84fd05e2290c4f0856702960d640848d770e062eac60d83bb17e501ee03d87d909dd01ee00d8089168e01ec1a9835708fa0dd203dc07b1c2a31540b18ad28203015c03e8101194a14cc0eb850d19223294651853303ab1e8c5d64101814a040429981d50812325a0eac5570b0616cc105410180ae14340ea8100814b01f405286dd1bd2076409ac13317e9029609a8057014a14ec10c8371800a2e1210cc53b043232e434387dc84331d6429d8e730f2e2fa45c287cd0cce1094182842d0bde2d3a052c0570a1a075409a8057014a37a41b88de903b20e5c0e982191c0a11cc23f872304622f146d8845b086d11fe32784730a1214b43048b4306b20f4c1aa85d308fe1834000872916bd08666f481d91a7e086427786871a7e13742bc40a581fe015c0528de903b61a4c37484f909e213f43948be4814b015c1df8de90b3a074c6b78529060a029209ac6d503aa04d21d7c00903810dc607f8370843313d45f584dd1805075e6f481d900122fd209ac6d503ae040609a8de903b20e5c0ed81d901fe082c080821917010e5e0c18bf88203074c4f687ab0c5a1b142cb83251686147c28e83d302010dc6631821980021a4a105cb7d00022fea0c1c00116f504d66f580978c9e2fca03ec37100fa04d425181831966015c0eb8cbd064a2f8c130820b012e3092105c96d199a006c1e98d4083af143402b409784ee025c10c8716830711c45fe81d9041504d603e83710946331437c805706ba060c6598da3197a36a4612898d029604d468386531999060e662835d0df20e5a03ec05706e201f41bf853d067a03fc1d785091a1e1cdc0c184d480fb075c2ec850d01fe0dfc29e833d0c5a142467f8d0f03061354282834b132e324c5798af5195e0d6c1928b4300fa0c720c1c3a1030516d60ae87e08a53398c1fc85ed0ba50dc6294867b06e232646f5800917f90dc633d83708aff1434661452980ae19ec294859d0e2235bc55e8189180615fc0048c9e8aff0b945dd45298cf614a41d7c009075d14a60eb8c9305ca2eba0ebc3a10e91015e0eb805719023224207844f8d9a31fa207c2e51751075e02b844f0266015c0eb8daf089e329465586dd17ea103c6508b4b0f16068c1e9801b1951103e2278057081e141e0028b76881f113c02b80ff03ae1b7420a8c1d17ea07646d78ca51922024c23682611606141c1018b7717ea324465483e303b22eb4061842d11860824746840e8a0f006c1e983ed0a220e6c2d48c551c520d64385444f80ae075c36e86f90a7a113c5fe81d70a7a11c2227cccf089e128e3d38c98892f006c666444f83b2082c65983db16961e2a105c415184a2ed46e68a4f094633320ebc20b089e075c64e444f999e015c65582e51771082e02b820b00121eec07f844f0ebe114c24b85091a1e131c28284d5000a2d7c32d8b84889f16746b7844f075f0ebc27acdeb17ed0ebe1bf85091a1e03fc1a584530ce21a4c6f4420b80ae082c1d7849709ea37ac5f944f585ca37ac5ca44978b3a35bc227cbf503b204240a584498b3a1c44294444797ea03b4648420b80ae082c1d7cca719320dc65da829f8a1214b4336420b8c9e04cc17282ee826700045bb405780ae1b3402b8c7f04162fc4646813301da320c2ce86bf0da20a7c643854f175212141b1815d1a02306214fcba917ae1e841828c190c72322a105c48f00af04cc02b8de916fe07640008bfc80af04cc0ea805683af37ac0048c0083ab00246f581c1800a2d8202bc13300ae0dc405fc0011705) (ReplayFast.packedGroup 6 0x24417481d719560dac5288be685d32fd41b58a511789075e05882e90432024428582fb06d629445ef81d717c90bee6518ca903af0f740eb42e9843206bc06680b10122100c00d83ff0cba0fec12483d304221a0c06e8e31048e114c23e8bf509aa0f143b68d851ab62eb210cc09104320b5e28782cb800a2e0a10cc091037a02c420b8091019a0cf428782190b7e13542848d57078e114c00480e1000a0c0474442498806006c1ff865d07f6084434184811c6108660588417012203340d7833d0a8a08343ae818b15e20f1c3fc82470eda13546c282cb01ae0014021420d800a2dc20d7c091035e07561b58a51037b00145af41af8162024428780051706060e20b8b7709a22e120bbc4cd18dd05b60018b76819b002c04840b18f220242051c25904ca0b5a048c16d0a1e028c64e8091016232445ec816d0a1e028c64e84170122033458d8453078e1da46a886cb1a7e14e42a1864f192e327c5f9805b003637845d585b1183502c620b85451b5234fc67e8bd9183635445a08b7501c2000c1e38c411756114c2ef86c8814702440b6850b0ae2028c2a180b1082e142407684c10e7e1d3c6ab83d707aa0f1c2298459072e0c943f689b706b20de41cc8b8d069e1d9c5768aef0d1d02c628785430a1633041928dbb06b22f9c5288cab08ba33da051c16d0122028c066850f0a1602c46608bdf082e29441ac8249072d02c6058832502ee105c71083d30036060c183835914a22f846c78b9083071d1c2968d510a120f1c29c845316362f820bbc50f17ce2e0c1c68d6100023002058cbe9170a0e340008d611805028e048816d0a1e142c051811b195a335c19f8cc2814702440b680cd0a1e142c0518cab1946105c0588c4302ee14e465280070802388a0bbc007088d02c61928a5b07a6006c652853903a9028e0b68091019a1514051801b07a63822051c5450a1214b437a8dab014502866118da318410246048816d014202c45ea838d1ac204d65f780fb80022dc2058c16d0a1e142c0808be7082e2f7c5af80fb00022f12050c09118da04045ec409182da03342878091035e028464e8c6d1922105c1628c1b08be13ec3b68d8517b2062c578824704e602c464f80d71b6a06f2050c0cd02da02440d7850b026a02840bb8c73058a30820bbc0a102ee105c1928da30306130463e82c51855060e30e818308a905de287857118f60b1426f40a18a1e142c0bb80a1064a0832050c0a118e609cc2a6819f197508362a68e7718f631d420b81839c3e006a0bbc50f0a16060c192872d19ae105c27d87691a0a28ac0bb413582da033404881af0a1e32ac63782c5183a39dc65680bf194a01bc5ed82dd15e102fe29a82c2812305b4287850b041a086409a816d0a1e083410c80cd0a1615c41748091082e330426f8da3199202fc59f862119ad02fe1ed80bf18010ba663d8c731c4613041e98c7d0036368c63a4091843202441ed83c30ed2341450a82fa8123086428782fb012205dc1748b8504ef00046014177977213045dd40918a1e0c345cd8b95131a09dc3fc81ab0b1a2aac048800702ed0c361af8da309e60f4c00d820a85f7143c2858c21030609dc5788bde8433306c6368c910a1e32745ec818b0ff2327c3c381bc841b143c0b680cd0a16083464e8c6d1922105c22f84fb0eda36145ec8af1048e193c5f98d5b1755083610681359956328c71183db0269083622f820d03060c946d4854119ae105c10c418383063302106c54d041a0c946608cbb082e006c5d883d306be13ca106c54d08be083466484171b5208661e3876b0ed233fc68289b706820c1a106c45f0142006c0cf865d07a6091c6c38d4b01ae074c2e8822f0486020a0d7c50f0a1631fc6428c8d18d6320419284170982323c0d78c190a9a13ec6438769003634144a141af84ee2bc45eb41838982330a0b6c16d030631c40c3cbdd0203062c5788101061d060e0668c9302da142c6578bdd14a20d6430487ed0e9614e42a186d1196232e41fe805b003637845fb8baf0b62307a0b6cc930a1632bc1928ca117ba05b463884ff15e2052c1238b7900022fdc0c18c83058a307c2538bae8307052c6d18cb102ce2a6c622416d8a1632bc65085450fda05ae1af8bae819b05ac27780cc82d70334327850b0f9e05ac741818282d7143c05f40cd8a1e142c0d787b3040603345ff8bf717f230046c5849f0e8d0336285850f035e080c3d980cd197e334c7118cb4819b142c28781af04061ecc0668cb7195e17f41928e9d10721d0c3a386c50dc2147429087630b86152408a81d303ba32c40898c8302da05ac3de860b039903360d782030f66102c287850b019a2ec4660841704920d7c65184bf17bd0336287850b0ae20c946c588390e8e34146a883c50f16033466b8d3113ca18c463d84df030e058464640cd9b161d1c6a8878b17720f1422986e10e961b4419280cd00c608340608db117cd03365dc81d303ba32343d4874d019a30a400180c3061a236a101c00316e906be287850b0f6606bc6208c9b193a2fcc6498c9503af077c4d181a2835f142c28782190a16143c10187b3035e32fc66984d3196906be287850b035e32dc6228caf0bfa077c2e38e9c835f143c28581d7188e06bc62741d78a1e142c2a581d71762330465d841704920d641af86891946114c1aa41d783be143c28583251d3a))) (q (q (ReplayFast.packedGroup 6 0x15c436e80ad0a7600941078cb90ae208ce01286d5004e3a6c009821982e207da107c025170905c610a8e8c815b02b429d8571004a1a1c33340ad804e0b140568571004a083c1ed87730da205c400987590f2e350c0e982a882e315c40b8420f8a7600941b880250a76327a0d7caf706d618920b8c0250da904de0a28a0d028d02b62b880618dba00960308025035e000c3da4025804e0094056835702e2083c0a48591145a16f407540ad82e2009c3208149026e062c056420f82e2009401382730c8203ac2c58356826f00940138171147a051c0a481ab032639dc33e87e9026d05c601381711a8e06bc07541b182ba2e520d7c0250aae02420d1ccc702ba2eda0c1c057189505c6012855700c2009c09b82730c8a0a940b84137804e046e04880ea80c3009c01280611cee046c075848306ae27642c7858b028a1594321411b82362f3404880568237040407540cf8b922d7a030c027004a014e0b3800b0aae000c00381471a8e2dd45bc81b116c2091c5b983db0aaa2e02012c025000600940138b770a6e2df40b3800716c2002c0a38e7716ea0fa41238b730c262e02012c027015a046c0008024805f076c0c140258236001401380cf023639dc017806109aa04dc0d18025190a32045f88bd7064a13fc0a584a71751009673b806109aa143c029801b07a6068c10784ff03162bc413089ad0c22052c12381af1532074c0ec85d117ea2fe45ca8025048609041928023008a1dba107cbdb179a12645e28a4f1721068e63f8c4117e607640c18bd880a739dc287806109aa014c0a584ff17b22f5c3498bdf178a2f9416a8be680a7068c5788247035e014c10c8233041e31fc69e8c9a84672fc469e8bfe8433320469e8ca880a7014c0c18ba8841f37342538325197d06be5e18c4118862e742538bec826f009c017809100c2135432e81a315e218fc09b41a383462f3209bc13716aa0f3a0d1cbd917b62e445e28dcd17c9057e20f8084826f0f3c1e88b5708cd018620a8090805f009c08d800100c239dc09b8c8717f6076401741378a6e32045fa81d903062f6a08dc027023609cc5788b5e82372dac5b9802716be2ddc29b8b7d012213fc0a58af1048e34f45c0801b07f22d8407cc1d90305033e013850b015b03cc73b8056805f060c0174061989214dc621402f97c214dc5ed402780c200bc2a280ad16ee02442a28027019b0014648401f803e0f32013c545004e143c65540278a8a14e408d8ca5019a068c2858ca3064a30741e883cd08f22eb4013815f1952148c1f68a5d019e2fd410780c301f22372013c5450a72329408d850b19460c9406681a3079a0f4c18487470dc21d146c286b90e861b145ed8bad07a211e42298c1d0636009c654852307da29740678bf5041e0e1c06180f911b1009e2a284130832328c1928aed0a8617f42e187630a3a0a34000802717ea340409b8d5a8347108c65280cd183a1094655850b19460c9420f8bad02be32a4291801b0cba11d45fa83c91c5a0a0c0618359076a185419c415f994600045fa86b70217077c0018c42819b12b45ed40ad805e150c03080ad019a057c08541a18aae12c4649415f82be307c2418b1b1795057e2ab805b17b9042e65c8c2b1c22042a066c0b100c102b6030802f0a72150c0568091019a037e1088c96819b03345c28005193d03362f48483060902b60308091005e150c0308557170a02b4528800106b2300c5dd80030a16030c6288cc302a60c9419c40ad8a862fa2017c06116e200bc5ea800518da2c6c1c680cd18e2120c63e853518ea2c6c2428c17174e00045f780c308ee07dc2298a5106b2107c04e808501ae02b436f8d050c12142c63940cd9ac22c2a017c06101222f54637806116e2001463682d10a1631cc1928ba714561d146ba874319fe0d7c2568c1701be2c2c51587451b0a1ae41af84a7018600bc0d080cc81bf0c743ce8344819b030c1a1837b06fa356c0568049055e1bdc06f40b1877e0242030c0b1019a0182053c00518d9018663b8003014e0182066c0b10a7e150c2a2853919a2329c66280cd1966001464c815f176a00040018bfd1896054c3b98d6f11aa04246fc8ccc82bf0f4c1ec8496819b14fc2a28ca70a86155c66840a78a7a14ec29f8c6f18fa155c29f853d18de00045f7853318ea14ec63e8c71014e0014636823309e60f0c3b983590ed21b446b78ba71b8a1a9460b815f1a8637e463c40a78a7e31c429e8c6f17aa00045f7853318ea14ec63e84110632105c63d800518da08cc5678d610ee60c24229838b0da21c443a382911aa2116c04e8c17010e029c10e8c6a81632dc429f8b7e812302440de81a301220334058850f02022c6c2298005170606bc5b841a38122068c10841d780122fea066c091037a0244066850683072bc436d84fe819b024428782cb03ae03340d180b1082e060c2a285370a8231d4665875d15e209cc64383c71696082a0c1c1a30122060c108c00516f9060e05880cd012200145ac818306c21d44686875d16e1075e0668721012106be29c875e8347033404881d7179a394c05880cd0a1e075c627850b035e0244621821917da068c00d83ff0cba0fec12483d304220374607878b048e117c3b68d851ab62e720d1cbcd188e31341ee81a30e7e1da42a286a5187a1a145788273187d0866004809083af0244004850f0432) (ReplayFast.packedGroup 6 0xef601287ec877700944ce439d804a1e3a1ccc02513dd0e5e01287fa872b009469a438b804a35521c4c0251a310e0e012873c86fb0094686437b804a34fa1b2c02519f90d3e012855c868f00941a34349804a0d221a5c02506950d16012855e8687009431b4341804a18d218ec0250c650c6e012857a827f009409f413d804a04f20eac0251a41068e01281a3002a2edc0ea829f1935068e0d1830f84323132152c10104d5068e0d182a5196908ce0ea8c9a834708cc0d18c8a846700943e78deb17fd08660018b80834739dc66a8e73184e08645db81a30f9e08cc5ff42df804a37aa152c1d50f9e326c1df87b304f908665db87cf1ce6153c7378e7717fe309c23b8cd50466052c0a2826b170208645064233854a030c16f8c8b0a9e114c6ad86df1a5a09ac5c08d01005a0d6402282330c5d0b7e187845306aa0d6468086bb1702347c16f430f854a356c6c2871f17020b7e359800318990a9612382531cde322a0eac005170106d620d836b045206d428981d50766181c17682a5085215aa0dac30f01ef0b7c114836b08363a3c556842b050603dc0da430f800a08a42d08b7a82ab36240aa8732802b0c3c2838c9106360054650431b86360c745bb433f8bd619741b784ea861b00945d040cd82da310c00ac015019905de0ed8af88267009449c40cd99022eb4099830d004a0cfc5934015804a172c00a807917ea01bc17f80cd1946272c19283031686396c1e98bad04d6173c00d83cf079a05dc2a840cd804a172c2ce86ab0d7e005403c8bf5175a09ac0bb8c1d019a030c6568d9b0a1609a473b8ca50c7a31bc32e88af0d9105de012859d0da23a4c038817719590cfe012814b02a61124637433b83b6017a00ac133004a32a45fa801519522fd41f1832d061600940a58359073a152c325856d19490cb60128d44865700942ce42bb804a0aea18ec0251c2600045fa410b804a2d0a066c0c304d62ddc18e8ca9019a009428486cf0216372a18ec025000a000c0378c91188613342848c6f0d7a004c6cd8ca48637141c648430f82da310a121c3e304850c363548c80860b00946d44217842e0a02181c0251b750c06012862c85f7009439f426b847209aa034c02500d10ba669b82d5804a27b2168c0250e762cb2163c3db04f90ace6ab852d1c350abe0128508847300940288bdd1c2608e213ec0251629090e0ee8d26848308a4267408d8f061fbc30b405f804a2c9a028c05104862f32028c025052209245f4805103a639cc5e585090b3a1b943888b5f00022f145c886b317ae073c12386271ab501461578be5004a09f41248be9052239cc5e5859d0e2210d45eb8b5f13da34dc084814b0a121b3c03c8bc51722030c266805f17aa023404d8241028a0cb4288805103250abe01282910a121b3c0de8bd91ce62f2c5af80011722372c5e2429197b606f45ec80250a3108e611c8bc4851b009412381cf03a2074c10487b70c460aca13ecb5f0a1a00145ec802517be2d145a14273804a12a2124c24904d706f45ec42498492155c5ed42618ba2074c37e85b88493009414f8b908487000c5af423d804a33ea107c24f1c81050e1e9801b0f6503e61cd841f003d03de19587808133026400640a3883e271c603845080c3050c1a983570ac608f2021c6af148e1d5a013c0a301ed009603080030086009407c80610006010c0138bda81ef051c0a4816901ed04e60a7809081f315045f44061841e009e07c8061004e00945c2853b16fe04045af40f9800603e4048806180c2009c06780030086090c03083890e7239cc09c4243804a090c0218d390486010c5f04243804e01843008be1004a009c03085350c022fa2030c0250daa03e40308027004a059c0038145028e00e415f827d1a4a0a6c0898a290ad20d9c29385ae80c300940138e6f046e018407c86d50d22059c0b2c1131caa0592030c02700c2026c5af4061804e1804030409b8a9e11dc7378237048213f41c182a106060edc1da802304b2262c04d8e4f0ef509062a7833b047e08ce11b841d0c56008a0dac36b07d60c4a0c1cd2503f904e620f82c681f3010c01287c500862f8a056c1bf00f5010e05680250dba009c27f814b0316284457880ad00c2009407c826b0eae03840da82810086026c66e82090002060c09c8541180610bc628413997ea10bc62140f9804e062c5088af100c2009413e80e70086009c5788061004a062c508827d01ce0af47458027046604e405682410a8203e46214241804e0094119813901f23142119c0ad00c200940c1cc8f0a82320209cc0ad004a378a056c061004e009405681390ee102b605680610306009a056c53b00c2009c012805718a1018601380ad00c208cc2e48b7e8467018401381710466009c0308171000200940798667004e0094030824102e2001405686d519661b6400983db0ee61b440e5806f184a370c6664241804e01840b880250eb105c6080818b071a0e2401f89c1002605c439c406180c2083e5bb80250a822e12030c061004a00046f14061804a1b74013820f00c214d42a08af109fe091c138814b183a310c5d68ca501860b7410a809b00de020c65480d71b5a19bc055420f80c215045bb4061804a2e140138025000a018457884ff04e2052c107814f195a2eec64f84a7064a142c661420f804a32b465c8de51776178464f40ad804a)) (q (ReplayFast.packedGroup 6 0x31b40348bf2816b006c1e9841280eb00540168c4106be01d2047c3bd188d01d607983bd0a16311a039c05f0296054c4c68c6c808b0de4018813d008a05e403a402d805a02d40d1840300360fec047826b01c201cc00281b909022aba05ac08f0f2200b41d783dd05f60b2a04fc0910a21019e0048b60805b09ac004800b0a1e03cc2868059005a006c1888e1518aa06dc56c8067007a00fc02b80e3032100b602c800b0a1e023c00280f3005a2de45b98693072a091c5b082d50d4a0eec1ee8552811f12b40de4075807e09aa02cc059013e09d40f7874d03a60cbc03a8c4118da2eac1748af880eb02d404f807504ea17fc0d182cf002a023c3a68db703a60cbc1af8baf01b6192c05d87b881b7191c32280ab0ace0b240db80da81771b841bd40b5813e01d413a81ef0bfe068c19782cf002a1d340e980bb188231b45d58af902a61c0c37f86bd1a1e2d040188b371cbe01141bc8179007e2f62047c09f00ea09d40f785ff0e9a074c19782cf06b200540d180bb188231b45d58af902a602d438184530d7a192473580330182023a05dc32f059e00543a681d304ea02d422986490c8e39ac047864b018202ec6228baf017631c40a985e7070902ee1ec89ab0f7102d61a4875b1a6e02d405d8af9175e0e945d540bb988a0e9462040b598e20e9463640ab8ada15a41da8a0e813f12dc135408f84ea02ec26d80910b7a19a202cc059001217343d4825a80b300243a68db7046a09d404880590cba198c103851b04d5016602c85f50c89020e0908267021d01fe0018b6080230014008807f0f12023c30e8423083e19c438d8197016a124200bc1d90f8d00463c483f5062619c4229800b00fe02ac008808f0012027c077832905b2129433c8ac50b9e17540a780170a5e074c0fe8aeb05c215bc10f808301ae047c00a8c8718d61bc45d4411f886a094c6c040ef87ea19c404f808f0c3a01fc2628789062610fc26583cb01de0bd414840b7878e0dea05ac1e3052102ae0558011001603aa055c00900fe02ac07282908157023c30e807f0a16131404fc3f5138d00460088229013e02ac0f481ed000a0fd41e6800900a2107c08f401180220fd405581ed079a023c30e86eb0b9e17b46e9409f80220fd41e783cd09960014047861d098a133c24882891c69004605583f5079e00240f68175011e187404f841d09ee0f3422085cf0c3e09040e487e50626158429881ad099601fc27e850b0722004401f8050813f14341d780ab03d20fd41e78453001600140478009013e01fc05b81d10106091c05a814f0a1604465bf8b59024e2e0a05bc0ab07ea0f341e78009011e187403f81ed02ea002c5438081016e0f9a055c3f5079e0f342ea85d3039e07341d684410252067411d85f1040a1862047c371000a09242ab83a307ea1f7c00483bf001619c41e684750ae6114c23c8111011e0b64077803f06523a444e38dd30102197c31f8015160a051c0558b6a8223002c2ab83f5062611d41d181110ce2069401f87df079a00f40408453077e15cc0048b6b02d639dc0c5416b802a02ae5b88b5916c22df413180770f490136026800b192501360b58014807739bc5fb803b06b22fdc5bc826b000a324c1b1835f1962005416e835500de114c0d187b303be357201dc25904ca030c5bc826b000a324c21481a300de0a0409b8a0d009a052c01d803301ae1aec36b80aa88771ae41b242cd992600545d782af1a1e0d7c361843b183e09ac1668cb288fb1cd4596447383a6017a238c359073104d60aa82e90212076409a446780122fba22dc2bb034503ee07d8459826a0cac388855718fa2dc43598003187903ee6368c7101f6102c5f7435d86ba1e1418b8302836b17a40da445198ea11445f7828b182e0cac35f800b0aae2e9c61e8d03002911560018b7088a3166c4b1801508a635245d34449855e14b46368e9d0269111e63881a307b20e6206fc29f01bd10de0a981cd03a2074c12381091aca106a187c7f90317062c02b423398fa0e1462841a3861e00b65c0802d199a068c63c8437002a08cc15786bd04d62c6c5288001176e12141ac8bff02a634046134437800a326c14f8bb6805b2e040168233996a08cc000840b17fd08661828014805b2edc5c08437000a326c0d18c79005a08646268153088e322c127842a888f0c9c2ab8014886f086462681a318f200b466a8255086d010e1798d110de500b66138043176e09ac22381790eae01140d18c79043231340a98d0b08561afc123802d0182195a223c1a318f20864626815319aa369c45f4437976e0bb60a9842a858331340d18c7900122edc34987c680872f946138219189a15c40d18c790582326c00286770012322c5db86930f8e091c54082e105da064402142c18432313461380e1034631e45db836516820a7c20d8015048e0b02012c0251bd10e16012838481db0094076429f804a0a7a217c02519ed10b601284dc8857009468e425f804a097a214c02512c10bde01282f6883700943644419804a156a209c025097905660128158881700947094107804a041a204c0251b25101e01288388803009425a4381804a0e020b9c02502e50cc601283308587009416143ff804a17121fcc0251c910f5e0128cf88277009409d43d5804a14521d2c02507490f260128890878f00944cc43c5804a38221e1c0251ae1) (ReplayFast.packedGroup 6 0xd5c1ac8453073217041a18247017d02262ab814500a600ac0d1832b1ade00e40a1850b1b5a0c0435681810b2a064c4a5835508a60524123819100fa022431780d3002506466468037191105262ab802b1cde05240bc81908303155c0c08193869a153a0c0c43306a905161b385a908662b820a1c33d0e8203ca029c1a3004a155c01583010d5a0dec054832b0e22052c0a2814702f2091c15f814306b20d9c1cc842907a60604222850b079a0f3c73984110376114c0ca83430ad216ec2e085950b56064c0e281910026034c0294191991a15f46444181829605920a1c14306a905960a381450a9e050c0ca83670b0e15a20a1c72f028d04be1958d6f00be36b40ed8bf0817f39bc02b407d980200dc5fe4053980220045fe4025834606d401c8c4100a6009463f4053836a068c01c8c411756155c015832b00a62fcc74d854f1cde114c123813b0b96136464e87390ce63262029cd6f0dce36b40a58147048e39cc2a78df5183500e60b3800b000605140a3800700a601f405f812f034606042858039048a0a6c514835916ea04062148b60817f059c0a38145046e059203ec00316f201a603e8e7700560b546828191055e355c6ee837b015204041388247017e01a413e83d307b2068c09484610686192c037826b0026082c0a185d4825315e45f54101817e01a409483bf1cde015c0808bd6832302fc094807d031e05840e58bd8831f002473b802b06561b9c135800516c22d640e58b65058611845c184931ab501f605f807c82c302c460d40bf8322002c094818f02c202fc60d4197800e2d820c8c073025304a4001800b16ea04a40c7c003000e102c5b04129837e01f61df8069054a015a034c3bf0251018e05680f2804b076c012402b86e2327c5dd802b00bb0a7c00a402b80fa2eec1b88c9f00ba1a1c601806903460f8c0ef82af0d9e018c015805e80d32eec1b88c9f00ba0d641a983550d0e300c0348cd701da32e4235826b02ae0a3a05dc20f072901f66288003170901765c2805d0006314202ecb8500fa31f40a9805c80fb0cb41858b850c12330c13582ff0002300c05d83e30346142c03e83371996057402e418b86be14b46878a2b062e0d1a0bac33704d5017617f818b07a6017435d86b90dae1bfc3a2810902ea074c00a8001180602ec0ec8c8f079e073c2298485048e356c615405d83160f4c17f803300ba00040848c030e0602ec680852d185605d41e784850029062e13b830b0e8a1ae46bb81d30a5a03fc68081d91856323c0e782710465017602e827682eb327c1af8b19061628ac21881750e061af4687803300620fe41a3849b074e12e4000822718061b8c1ed8d0108c905d664f835f06160f4c0ba8d2d00021d6c60183f90fa602ea0bac03302122c2413b416b800e0fa2069c4f701a50566016819e826f00b4145407b8d460d22034cb8504d60004601857f064a01a463e807b1d4a0b1409b80131856052c1518cca80f701ec647406982a60b440348c8e8287074c0f981b100bd04fe0aa847281f703ec00a407b8a1e01ea063c0c705a904c64b782d482532f3408080f2824f024407940e384a6038c6ad41218022068a08fc0110121043e2fd815881df10ec01940db852a0cca014cc970052056c5d54029993a19cc64b80db034619340148279015209ac60d8341031e0c7206dc6730ef207c410481cf048e04fc3878713108a02a42f28287068102fe10180b1843202c45d58c7f188202fc63680db193e1184202809681b731fc5d58c99017e31b462080db192e09ac1df80ef034609b404b40ef98820ff46f08bf30286385a05fcbab188202fc620826b1cee004c64f806f08c2068c25082c317e604c464e40bf9756325c0ae8e77193e02fc16a8c9d1a6e11f2071cd8506c9036e2268cdf18fd02ee65c83db193d01d65d8832506120f4c00d81a31402016e1778b9480b3087421b402d80b2068c05d802d0576193c05d805b0a1a01640d182bb005a327420b83bf02860e0a02cc05b00b201d42868d7b0912036a02cc059005a31fc05d845b00360f4c02c80bb00b6143417d8c8c81b7142c26b40bb805a02ec03a85571b8a06841ac839909de050a05dc05900b600b46418c7f0aae142c00a840f1911016e016805900b6155c03a8c7f190a1f7c04ac3d30215016e016805b0406016c04a8075017603060018b7a817737141ac83bc812b0164039c00316e5016e016805900b631fc6428073002a02545d4407380b200b463f8325017612246e282b706b22ea4635815317ae0ce40608db080b701d42448d7b1b8a0db402d807304d60a3c74484210ca901ce01680751b8a0d646bd84890176135c16a82af034634140ed80730c120acc657407380e62eaa02dc07500b609aa05dc05901e62f3461f805b00e902561af83bc80eb00b403a8203005a02ec06d8095002a050c20940db800e01d205dc0bb012a2eba05dc02d175602d615d81a300360f4c1e24075805a01d45d58095175e0aec0d1801b07a60bec0858bb90a1a2ec204ac4ad04d501d600a802d00b201d404a81a3053e076c05a80bb18da29c45ec40bb85d205da05ac05719322c74636409580360f4c0168059016a02ec02b8c6d04d62dd404a8c93090e1f2c2f9866a812b0e0c0348411012a2fca05dc01b07a6197401680bb19260bec1c58335193902ee01684150a46)))) (q (q (q (ReplayFast.packedGroup 6 0xcec1ca8133026205440a6824b1c95029e0df806901e6029c0978b7516fe00446318b1d16b104e64d08106825f004c5b840a784d6004c053800500d203cc5d5800117e607643e38b9904a2306c08dc4ad0055046623b81f6820f0054075c5570055038e02581a2811319e40ab86af0eae0224738400d802602cc0068bcc819f054c09e40b78a16000c00a80c5016e2dea062c00300222dd2044c42308f60f42027c01100f2172c037804f0ef2000c0f8821b039e0224050850b045e3a5c255829b05b60a0c14085a7018a04dc21c89cd06d2395417e8a730b2503163bc848d07a202040208050814329bc211861a809f01bc2e580790022004c1df804f188231b45f980a10056142c2e689cb0ae603142268c96818b006c32e83d30ba2385c5d540a18022004c6368c41099a2eaa027c04f002a004c2008ba6809f01e403785cb077e005402785730142142c4e580cf064e2ec419280e30056118c12a8325172a2a845dc82af085604ec1c9810b0712041c372814d0cea130c1ad83df0232031405740e384d2006c32e83d304c1033e00880130142142c5f68bc3173a1eb425382e70466052c134865d0b721742050c07117da31241588b9c809f0144006c011009e003203ec581057101c619384af1765019e12381d480c70dac21340558c56085420f8086809b1c6423a83f31c7500963158b4e802709ac02a801300ce0134012801500c630fc038807c80c7009400a826b00aa004c026806314e201f6274802a80af325c017c37f0629004e02b80cf00fa02846128025002a00bc02b8013005605ac60d877d1845028603e802f00ae004c0158025002a047c285816b014101f602680250431004e03380130236004c048804d00ce009400a800316ca2dcc5bf869d0ec20bca033c02f004a005403380e300fa000c0f880070e02073c015824716ea2d645b2825f16c1015e026802500ad038e162804d004a005426a8e770e5a00aa033c18f0099015e10c84d4809b004c3c880131926004c5d7802500b900be00981a300ce013462280e3190600bc02b40e38026019c3c88013004a39dc0158067059900be0178bdc809b004c0488025002a019c0098cb3009a115a050c0a11835033e17f806880cf019c0d182bb019e034e0348c40819f0aec034872080cf03fc012801500ce02b618284d480cf019c197830f04d501c6197830e80cf00ac0d1826b004a005422e80ff0786019c0178af109fe052c0fd807104e20ebc63f40718272058416182d680cf03fc012801500c6015c1628161000a0c145b2401384d6004c0348013015a2dd40338013015a2dd400881a316d601c427f814b017d02b603884ff0296004c000800517e6310405f80ad034502fe1748dac815b004c0028c4100022fcc0388af1048e009400a80ad005639dc16f8c7e815b2eac15786e50da6013c60d4013802600040568b7b004a005405bc3bd06be2d62056c50b00e1004e038850b065635bc157852d04d601c427f814b004a005405683251b460ef45158bb3016e2e5402f8dad03b2068c5d4806f002502b6038826b09fe052c0128b7b000602b205bc025002a2e740b386f4815b00545d88bf9188e0d7c19587050d7e068c680804f029d01f60f8840c80e3009400a805500fa02b4038814f076239dc015407180e209aa056c05501d5026e339831a80fb009400a8bb50802128a02ac05500d3000c030c00b16e9015601280150077000c013c29f16b1009601d8027004a0184034805501e6026c739854f1cde114c1238557005600142e5807d015a02dc5dc8c9d1992030c6ad8d2f1b3502de01b82af04462ed2056cc25006e30a204dc06901d601560348061004e01540b8809a80ab02b40138061000a01a401d85570056009405b80550542095c4dd81830d42174205bc1a306f6347c37080b717f6308c3a98c86816f02dc5f58bf11a9e2fb205bc0b704862a7461f40b798361d4c63f40ad9ce6009a034c00300c1015628784f70aae0fb4044850b079a374402a406180c2009c2a7848516c9018601d80270aae00ac0128061034600442a7800d08a601a45b08b5901c62dca034c5571cde09640f240618076009c2ab802b06f6347c0548b610ea6009c2ab802b004a2df43b28b72807700ec00080ce807700940138557000200ac01d854f1cde01e422982470346014e0328b7c807700045b980ad000e03ca013c069175e01a401384ef17ed009e0348027188a00e60018b78804f01a4013818700ad009e03482a519660b1460f80c300d200946588ab51a5a366c3c88c92804b01a40128027183e014c6418baf007231147378247007601a401284ee80a701a40128039188a061c056402780d200941628c83054a01a401c8025015a3112012c061004a009c2a7847700a6015c0ab873880a700940ba8026804b01842ab802b036a014c012854f1ce6114c23b8c1b015a094c39c83ed016d014e2ab81bf055e14b405f814b00a6051c73982450536349415a40bf80c2017c19d81d30346153c23b80890e7202b2044c3ed0ba611041e6406180722f3407984ff071a0184578402780a600e40a1805f03a6009c287850d02ca058c0b480571cde099410b81cc804f014c0d180390286017c0e980890a2202fc1548026817f123c097408980a6155c01581a3004a00e40a1805f06f602a4285808906a6) (ReplayFast.packedGroup 6 0x9e01b802708220f341e980550632101a01bc01f0055009e0098c7700aa00740098805041201440e88247174e00dc22983cf07a20f4c21e839906b20d7c013801480ab00ec0098c6c8077004c1064027877207da00cc0190a9d007602a8027003a01b401d8069855e0054620818b173900ee00a803b00d101b61358025163604640ab801880ab009c0398c3e8083004c6354027803a009c0208c7f06561aac02a801f0056142c644840f002a39cc60c86f302a62ea202ac01d004e01046428c7f06560abc1de86ab0a5a0d645d4801d18fe009c00f802b0976054c00a86f312963062020c01f005600d619589a10d5607642ac805a804f00740098c6b01c631b2011c02504d50076002826b16e6009401a802701fe004400f8013034600740118db109ca038400482a7053209ec510816f0ad900d6008801915ed009e002800b16d5007e01380350e42009c01a801f077e155c0168573002a001400880550345007e2e5806d004e00d41348041003e0bc4009808706de05bc2b54087804e0e7c07c406d804e01b41cf85110b5203e2036c027073e168c07c40418eaa0974331838f053a037432285690bea253a00fc0270022002401a8269040e0a040e781cd003e17dc020401f804e00441e8801f032a0dbc2d685668083009c0048011006a081c0e681cf04d20a041cf808d01f213c41b785ad0ad6159c0d9819505b60f440408041065214c2020c5110082092201ac00b004f00d4001855700da009c00a408580962dca036c203006b01b4620803500da187407981070a160d7c047406d806a01b430e80758802041a036c035005a004c60d8c6d00ea02140d18523003611d40ab850f17e60f4c1cd8ab309e20764036804f18fd02160098c6d02a602fc04b4075806a004c6368153005a306c64c80750346166463f842b00f7145c58e4075806a004c6368153005a306c30e8523003611d432e815717e60f4c1cd8ab3018613c407581d9002a31fc2e5812b0a22114c2d48c5506b201ea01acbab173a18740838035055e14b403a8b590a16000404983a1176901b600d83ed0cba148c24183751c5a024a01ac50d006a006c2c483d3002a2ec4052837f0f3e0f5201ac5cb034600b40098ba917360c345d3401d8346006400a8453002600d425680e108de11ec015806d03b604cc4d0820919ba17745b88443003901b60098c6b06ca0e245a083790d5e05e472f8ba880ab2dcc0098dbd16e100d607f8019006a01540d18015010a02ac036814b0675021607f80550a16135400a864b0026143c0368dbd07fe31ec2fe8c7280db004c6358c7f092a2ea202ac46d002603e41b785a3070e2b942d28566806b03fc26a81a3002600ac0118c6b17520954176402381fe135400980ba80330cf43d085570232107c036808700322944729850b06b2079c00983cd07a600ac1b283991682306c5d5848b18d900660438453023201b420f85570f42025404c841d00aa0f3426c862b011a0f4c079808501ae00ac0d182af0dca00642668731173500661b28019055e1b3c2ab802b01ee004c60b8c6d17de11240638639022a004c5e08bbd0a620e642ca835906a60de401a80231712026c5c540998aae323c0098c6b183232246ed8c8c812b046403684fd0aae172c37480f70a1a068c63f8bf104e63212043c11900da000c04385cb16e5021e229811900da000c04a8b7308a61e84235811900da002c0018007010e107c2ab801315ba0154045821b139a15b42b4834d0f8616ac06540958f42002c00180070a22021e19e8a510a16143c1ac81a3020e0abc1bd81010dca1b8463f8c1b192a32745d58bf3051a356a036c02514a20d640368003000e068c080806880db29441ac850b1ca601b410481bf0aae1e8400982af065614b438881c703860dcc304830b06062b1c1e9831f013a028c073815e80db107c0438e8d013100960258511084a01b401289c707ee0fac0748011034602543a4845300260cac38880a7182e2fac03581dd027103a60028500814f00440d1806b020e00143a98b6080db0254025874908a6271c1e980130222029c074810b18421e8425680150056094403640e9938e0f4c07441118096271c1e98013021631ca053c04b138e0f4c05380e982162ec2053c24f012a012c3a48453138e0f4c009806d002a1024085874908ee114c4e383d3197607dc26c815717f21bec0d1406d86fe2a341ea80c1016500960098c6d004a306c5d58b75000600040798d9d17e500960098c6d084a271c3d080e1095a17745888bab00da00ac0748209004a000c225800c812b10944e380a7184a1e8407084ad00da03a404a80051931029e0098c77049e025464c801100160b041ca80f2812b271c02580951979012e053804b01c7038c00a8013053e2e9a071c01304d61e8422c8c168097004c02580b301c60cf413581070f420944001800716ca2d8428686270221038e009804b0166029c00a80e300060b945ac40e380062dfa025c0a70096038c5da829f0275038e28982af1a1e04ec1bf818b06962a8454f8453027a07640ed80e3172904ee08382511342000421581d902a62e52025c0a716fe144c09d8a8f15222b2c1958d0f0d5604f40ec8b6100962d6422983f90ab2041a09ec32b0e2235bc0848131072e07140a8814d044a0aaa09dca8f152203fc0df81a318c6)) (q (ReplayFast.packedGroup 6 0x33b4079401f806600bc01d81d1048e006400f4049804200342868bb88077008402580490032321c0028024805f01b401d802f01e60084025801318d6322463f801103462ea4136800917e101b601d80210096006402bcc87001a2ea201dc05700a6006401d806d005e03cc2668bb2807700bc01d406d81d60054017805701e6006402980710086325c0368baa80af00bc07980110346002400c801300ad01b62fc85b680af07040aa80be805f002c017816d00a2000c02640518086006402b404d80322d640068b7c805f0084017801300a207c42ab81cf057a0134089808304fe0a6c3ca40538032004c63a8c6d001a2e9a026c1f1039e0af42ab80070032004c14b827f009a121411883d1010202e2028c0030032068c0098e730a9e114c241802b16e2014c12a8b6480930214010402f8042012c00c8c87001600965d4800d18fd008e2868021808e00cc0108019004a008c0248c9718fe0144017810680a300642e580288093002c012c26b004a0064079801302aa008400c804901e6014464b8055817e075a028c04700a20054019804901e6015401580d500da011c079806f0b963302037c5b5075501b664285b51751015647184190b2e2ec2028c0210066011c00c804904d603cc009833d020e0d945a08155017e1bcc028820b0b2e1062028cc9506a23082024c013009202cc0d180210189012601980210032068c0088c970046113463f4047808600440d180430026011c00580b2808f00cc1b28b4105aa34dc0238c89006e2ed2023c1771769010e0108c98808316dc5d3403380aa0086010803300462ea2019c033004201045ac8003007501060098ba6807711340794033804200645d94021801a00740188021080201443d0816c804300340108019190e004c63a801d006203cc1938e73002900860108074806300646114027801a006466580218032004c0068c7504a200640098c75003f10ac01d8b7c801b007c0ad8363001a0074137840906060e7435f86ab07c20f8c32886970066032437686b10061007e00e8013003e114c0108015090a305a010c36306f9007e00f83ce801b003400fc3d3081100361b18303001a192c192801f06c6004c013834502ba31cc009850b08aa02ca006c01f003a004c1578d0f001a30cc1e7801308a612141fc8ce6801b0c9400e8013079e114c1fc80210baa074c0208043090a2e1c19581ff001901062ea81d3002615c4025832b1ade38fc0598ac9008100360098001001a02dc63b4043985e142c61840218026338c2428c2e803f0d8c0ad80ef0a0600741df801f0936056c1b18021008e04b41ef87f30d62010c18383810e8a1ae458b8696808704b43f987c10d621fac371887b06c6056c19083250526010c07a86970d7a34b438a87af0eb60c5c18c8d9f069e03f41568b2908d203642ba84c88087056c018870d0f562c5c1a74031833626fa010c15b06c610ec34b8021069e009e363836480431f4411e86230c5209341b18027060e0c8c1d481a90d2a126c07889bf0092008436086b1159615dc43d869f01b20c64346402783520d8c3a2852d16822b2c4df8d9f055a0ef40bf8a7a803b0074013802b0aae125400a4027803a00ac2ab80130032009c14f8ce4804f00741ae8106803b1b0c0218363003a009c0df861d002600c4157836506560dec18183bd08121af43638d6f02060c8c1e983cd082201b461e815d020a04241a7839d1a0208ac0f0891d034d01b60098454806300c40098c7a80870074009801918e900c6009898b043a1094045401d806200645be801d00770064009815500063122018c255077e00c2013c3bf004e095401d803182b60d8c6cf87150e1a1af429687ab006200cc6808307061607e41a7849b064619341f2877f02462c5a01dc019190e00ec00c816d0086142c65d83bd06b2294411c4043804a08e201dc027003200d4624402785fe010400980fa803f056c1b1839c803b09542154019803e006403c801c803f006400e806d009e009c01d80f3002a004400f8c99064e2ed200fc051003201b400e85cb002200ec0138015003e00ac1df837f00de010c64e406f803a009c036801506fe01442e580190076013c079801f00560efc1938bb9008705ec109857302f2022201dc03b003a01b400c80030ef207c472a81cf0142014415e8013003200740278ea3003e0224302827f0102036c3f183d08077007400c803b0ef208b415e806f139900ee00c801d00da013c2e580270296007c015801300e606ac01d808900a100ee079801509aa00ec32c804317f901ce039816f052e1272039c2e1165d01b603683671d1e0142036c01902ae08fc1e887191a11006600e85cb003100de57c8517083500660368037004e006400e801f00562eac2668003188101b601b801916e9016e17182eb04fe2b0a00cc00b00321e4c00e8027002a01441b28d85003e00ac00484cd17da039437784d4806f00dc19283bd06020d6467f805b080e0f4c1e684110ee9016e01b82d51a0a009c0d180cd1d3a125402d4037806e142c00c8027003e00ac00a849500a200ec5da81f500d500ee5da8bb90d022e6a00cc01900a100de5d88037003a009c0df801f005613340608142806f00545d88495004f0154009801d004e142c639803b0892068c1de804f06b229440284027803a004c01385cb18f5) (ReplayFast.packedGroup 6 0x3614135840b003e00ac41b87090ab208240bc800f0c0604a2007cb5919ba0384007401f804e0084011802f04d6005400b83c507a60aec0d1840b0036082c66f85850252091c24484e4802f00cc0158017048e093c00f8c1a8067094400bc64f17e6005c5d5402f804e31fc0108023002a0b1c01d40278d9a008400a83af03b235a40028b5916fa1f1c57b82510f4a1224015400986d637140048b6f1c29008e00a800d190600345bc8baf000a13bc5fb81d900461f1c5cc802b048e007c60f4021804200345bc8baf053e00146494021867a03fc0108027060a09ac26a8b59000a03845d5840b085e2e542298e8b09ca082403340279752008619e80ff0042009c017802b060a135401680de805f11742ac87151a1e355c1e089de804f054c1b0826f12921afc355804480430a7c2274009801a047c0ac865d067e0eca001c00d0006144c04f4003805e000c017800500120054009802718f6313c5898b0f177232740c58020804f002400a8027060a13540048069004e002400a803318fe0a7c5d4403380621304015403180261d34016813e805f009c004802f1706003400a801316e22dac5b9844d16fa02445bf84c7028200ac01684d4805f009c0308b8301da00c2013c00d00122de40068005175e017464940098012009c0068cb7170600042058c00804f0024013802f006603b401b803b96e600045f84037882e0f240d1850b01e60e0c1e9803516c23a140f98209021e174a01ac3651682004c0008bef17fa2e5403d841a8067105c001803116b22dcc1ed83c90f1610240d1876b16fa1de42858845016a082434c40318006065a017c00d16f200340098003188a320c6388baf0053054c02f8517085500260068013001200140018c4118fe324c6368bab0162306c16784cd005500260138b7500262dcc5b8800b16d600245b08b5902a602fc0d1844d16fa26f41b580631d320c4c14785250cca3532013c00d013d00960098c7f175600dc636402383b20be2010c7150e062bf457c841b019e08ac14282ad1b2d007e01680bc803b31b400f801d17de2e9c1af80210bfe07cc1de802b18e61c1c26083d31bb231ea010c00d088d007e0068cdb19c2003400f809119d1007e00682e5177d00760068c71002a305c22f801900d631da00cc00d01210046128825518310036135801f0032004c011800d18920554008833d004200ac0128c87026e013c00e805503450096010802b00220cf4009801900460034624815518ea0efc2568573003a166409040218022008c00c800d18922ecc0098c750042325c0388c870ab2062c38a4021803200341084011804600640068c491766004c63a801f002a041c58d848508a60074611840503ad0036011801f0032004c00680110346008461e8155004e004c0108ba706c200640118c3d02aa003400881a31a5602fc229896317dd00860068023004a00a4017802b01aa0084627402f973a004473081a28053008c0128b9d02b6003400881a3003e009e00a810707e22942012c00d0022068c00f8025002a041c528864d06b20bda012c0130032055400680110346008c1df833d004a15cc01384e30055009e01180d500421e345dc4025801a0014012811b0022068c59e8e611751009600881a3026e00ac3268b59022e1ec46b786ab006d0036013802500460034620844d00a500360068027004a014c011801f0032004c5d58b9d00e2055400a8b1b14a20e34235835906ee0edc03b833107a60f34040803c804f014c011802717562e7401a80230056041c2ab84ad00fa1352013c0290fa2014a011c0230032002c0178bb3003a325c2568026805f008c0058029005e014a014c053049e094408d8028805f000c215815b16b100a65cd800d1835008e0018022803b00645d98c97003a308a011c00b16ea007c011801514a2006458d846b06ee0edc2428557071a015c00f8013007e016c0c68185050207ac1c7850b039e29cc0928112804700645be801f067a02dc0d18013004631b45d5815b11c61e340154023801a2d62010c50f003f00ec00c8013005200c42288019003e00840018b7c80430084018803b0012006400f8bfb0086068c5808aff008e00bc0e681d303a2091c1c7851301e6081c05f813104420f5c0a8814d02fa176a00fc01f002a011c1bf803b004600bc0e88247023a2ee40148031003e005400580d48063006400f8015007600bc0298031006603ca018c0030061010e0088053003e005401d802f039a07c400880f3003200ce03b8071192d00c600f8015009a0142014c02f0076073401881f101e600a400c812f00ee2df2018c029003200ac0d1804916f900a600280210a1a010c029802b005e00ec0e88247003200c464b80290b0a03ca018c02b003e00541bf802f0076074412380190f0a33243408673006204340fa826a803f006400f8cc50066068c0758049805e00ec0e681d303a2091c69387d500c900ce009801f18ee0064662802f007607340e9804a803f00cc017803b039a074c00c801f05aa34dc024801103e2325c3bb80f2809309ac16a8d37003e00cc2ab802f007607340e9801900260124079806d00120d441f7406d8eee325a024c01f0066155c015803b00420064005850d0051007e0198557005600bc01d81cd03a60744123837b0152007c0248673068219340d1804b83e2))) (q (q (ReplayFast.packedGroup 4 0x240d18003002e004c00f8c75061a321a00fc0ff0012068c0d783ae803b000c011401981fe0cf405640038006005400f801d003200aa00ec02f003e06fc16a832b1a6e1aac00e840b0049007600f8003005e007419586ab002a06240108ae715d22eac01380ce8043000c00a801f0402294c2608b9500422ee200ec015002631b4205801c800700bc00f81bf0026000c01882c70a1e00d45ac805916e100c60098bab00b231b2017c1bf00260cac6b78003165a00140e98b5915f22dc2014c2c718d9009e0a982d5085605cc69b82ad0332034457c401f801a2ebc0068013005231c200cc0ff067a0c1401884d4802f006400780168033113400bc017002a004c00c8c77055e343c0204017801a004c00c8c77002e31b4638854701fe055409a8c6b003e002401582e906f6042408181d3039a08242cf821d18f5007e009854702aa005c63681a3017e119a00bc01f0026005c5d340219d0e068a00fc547002e00341b1801302aa111c1b1805f081212cc1ce4009823e03cc0098009003e0034009800902aa008404f82d10047004c0078c6a8043047c07980130012007c2868003800609aa00fc1bf004e007a004c11f0cba0ecc0048d4d0d1616ac039401f802604d200bc44d001f0084011802f002a009c00b82af1aae0cac38883651682) (ReplayFast.packedGroup 3 0x40148bee800700340018013001d0026006800300260024007c00f18e1002600180130012004400e801b001e305a00dc01300322e9c27684668033000c00740118012000c00b8013003231fc6358c1900221184195836508560f0c1c586e712ba054c1ed80af0d360d0a00cc0090006004c0078c6d182e11841bd83c3085a068a004c003002e004c004800f18e9002600e802b0012004c00c801b016a31b200dc24f072a068c00d865d07a610ac0a581530ada11c45d540198056002400c8c1b15822afc15782d307a60f6400d81a28013006400a8003002603fc00481a3003e306460b832b173635bc0bb401f81fe)) (q (ReplayFast.packedGroup 1 0x1e5b5800b0007034c00180090006001c1e2800307b601fa004c00d0071000e00681268003005c009801918ea000c004802d005613a400a8b71000a) (ReplayFast.packedGroup 0 0x400380050005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27295 : (runProg 6 (evenMask 217) (s27295,get4 s27295 0) p27295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s27295 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3884,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1356,Z5702,Z1356,Z1356⟩,⟨Z2181,(R (R Z7225 u19 19) u83 83),Z2181,Z2181⟩,Z3061⟩,⟨⟨(R u75 Z557 75),Z5032,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1517,Z5869,Z1517,Z1517⟩,⟨Z2337,(R (R Z7580 u19 19) u83 83),Z2337,Z2337⟩,Z3250⟩,⟨⟨Z894,Z5192,Z894,Z894⟩,⟨Z1723,(R (R Z6431 u19 19) u83 83),Z1723,Z1723⟩,(R u112 Z2483 112),Z3493⟩,⟨⟨Z1177,Z5402,Z1177,Z1177⟩,⟨(R Z2001 u7 7),(R (R (R Z6815 u4 4) u19 19) u83 83),(R Z2001 u7 7),(R Z2001 u7 7)⟩,(R Z2813 u51 51),Z3719⟩⟩,⟨⟨⟨Z187,Z4767,Z187,Z187⟩,⟨Z1413,Z5744,Z1413,Z1413⟩,⟨(R u75 Z2225 75),(R (R Z7417 u19 19) u83 83),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3108⟩,⟨⟨Z618,Z5076,Z618,Z618⟩,⟨(R u96 Z1558 96),(R (R (R Z6051 u19 19) u70 70) u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R (R Z7605 u19 19) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1030,Z5271,Z1030,Z1030⟩,⟨(R u35 Z1819 35),Z6472,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R (R Z2652 u50 50) u51 51),Z3559⟩,⟨⟨(R u32 Z1215 32),Z5480,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6949 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2867,Z3771⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4864,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1457 96),Z5779,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R (R Z7491 u19 19) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3147⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R u96 Z1601 96),(R (R Z6299 u19 19) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R (R Z7621 u19 19) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3392⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5328,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1874,Z6640,Z1874,Z1874⟩,(R u49 Z2698 49),Z3632⟩,⟨⟨Z1255,Z5543,Z1255,Z1255⟩,⟨Z2084,(R Z6976 u70 70),Z2084,Z2084⟩,Z2965,Z3829⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z4930,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1501,Z5837,Z1501,Z1501⟩,⟨Z2314,Z7557,Z2314,Z2314⟩,Z3192⟩,⟨⟨(R u75 Z761 75),Z5155,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1643 96),(R (R Z6405 u19 19) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2460 48),Z7660,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3445⟩,⟨⟨Z1122,Z5369,Z1122,Z1122⟩,⟨Z1934,(R (R (R Z6751 u4 4) u19 19) u83 83),Z1934,Z1934⟩,Z2774,Z3666⟩,⟨⟨Z1330,Z5597,Z1330,Z1330⟩,⟨Z2153,(R (R (R Z7102 u7 7) u19 19) u83 83),Z2153,Z2153⟩,Z3018,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4735,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1360,Z5707,Z1360,Z1360⟩,⟨Z2185,Z7235,Z2185,Z2185⟩,Z3078⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5043,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1523 32),Z5934,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,(R (R Z7584 u19 19) u83 83),Z2341,Z2341⟩,Z3258⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5201,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6435 u19 19) u83 83),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3512⟩,⟨⟨Z1189,Z5407,Z1189,Z1189⟩,⟨Z2017,(R Z6825 u4 4),Z2017,Z2017⟩,Z2823,Z3755⟩⟩,⟨⟨⟨Z263,Z4791,Z263,Z263⟩,⟨(R u32 Z1420 32),Z5748,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R (R Z7421 u19 19) u83 83),Z2242,Z2242⟩,Z3115⟩,⟨⟨Z634,Z5082,Z634,Z634⟩,⟨Z1572,(R Z6092 u70 70),Z1572,Z1572⟩,⟨(R u112 Z2385 112),(R (R Z7609 u19 19) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3326⟩,⟨⟨(R Z1037 u83 83),Z5290,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1856,Z6492,Z1856,Z1856⟩,(R u115 Z2662 115),Z3572⟩,⟨⟨(R u32 Z1221 32),Z5505,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R (R (R Z6960 u19 19) u70 70) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2878,Z3794⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z4881,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1471,Z5787,Z1471,Z1471⟩,⟨(R u112 Z2281 112),(R (R Z7496 u19 19) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z694,Z5132,Z694,Z694⟩,⟨(R u96 Z1605 96),Z6320,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2427,(R (R Z7625 u19 19) u83 83),Z2427,Z2427⟩,Z3399⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5335,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6664,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2736,Z3639⟩,⟨⟨Z1281,Z5549,Z1281,Z1281⟩,⟨Z2110,(R Z7068 u7 7),Z2110,Z2110⟩,(R (R Z2971 u50 50) u57 57),Z3842⟩⟩,⟨⟨⟨Z498,Z4969,Z498,Z498⟩,⟨Z1505,Z5848,Z1505,Z1505⟩,⟨Z2320,Z7565,Z2320,Z2320⟩,Z3206⟩,⟨⟨(R u75 Z768 75),Z5168,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1647 96),(R (R Z6411 u19 19) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2469 48),Z7669,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3451⟩,⟨⟨Z1130,Z5378,Z1130,Z1130⟩,⟨Z1955,(R Z6787 u4 4),Z1955,Z1955⟩,(R (R Z2782 u114 114) u117 117),Z3697⟩,⟨⟨Z1337,Z5668,Z1337,Z1337⟩,⟨Z2162,(R (R (R Z7106 u7 7) u19 19) u83 83),Z2162,Z2162⟩,(R (R Z3025 u51 51) u57 57),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z4749,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R (R Z1385 u11 11) u19 19),Z5720,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2189,Z7403,Z2189,Z2189⟩,Z3092⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5053,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1534 32),(R (R (R Z5979 u4 4) u19 19) u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,(R (R Z7589 u19 19) u83 83),Z2345,Z2345⟩,Z3264⟩,⟨⟨(R u66 Z926 66),Z5234,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u66 Z1756 66),(R (R Z6442 u19 19) u83 83),(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R u115 (R (R Z2626 u83 83) u99 99) 115),Z3521⟩,⟨⟨(R Z1196 u83 83),Z5414,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R Z2024 u99 99),(R (R (R (R Z6888 u7 7) u19 19) u70 70) u83 83),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2833,Z3760⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4812,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),Z5761,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z7430,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3125⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5096,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),(R (R (R Z6119 u7 7) u19 19) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z7613 u19 19) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3335⟩,⟨⟨Z1041,Z5296,Z1041,Z1041⟩,⟨(R Z1865 u99 99),Z6548,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R Z2680 u114 114),Z3613⟩,⟨⟨(R u96 Z1236 96),Z5525,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R (R (R Z6965 u19 19) u70 70) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2888,Z3817⟩⟩,⟨⟨⟨Z398,Z4892,Z398,Z398⟩,⟨Z1484,Z5815,Z1484,Z1484⟩,⟨Z2292,(R (R Z7500 u19 19) u83 83),Z2292,Z2292⟩,Z3176⟩,⟨⟨Z720,Z5138,Z720,Z720⟩,⟨(R u32 Z1628 32),Z6340,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z7629 u19 19) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3420⟩,⟨⟨Z1100,Z5353,Z1100,Z1100⟩,⟨(R (R Z1919 u69 69) u97 97),Z6688,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2748,Z3652⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5568,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7093 u7 7),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R Z2994 u114 114) u121 121),Z3852⟩⟩,⟨⟨⟨(R u66 Z502 66),Z5013,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1509,Z5856,Z1509,Z1509⟩,⟨Z2329,(R (R Z7571 u19 19) u83 83),Z2329,Z2329⟩,Z3211⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5174,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R (R Z6420 u19 19) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2474 112),Z3460⟩,⟨⟨(R Z1144 u70 70),Z5390,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1967,(R (R (R Z6806 u4 4) u19 19) u83 83),Z1967,Z1967⟩,Z2787,Z3704⟩,⟨⟨Z1342,Z5680,Z1342,Z1342⟩,⟨Z2167,(R (R Z7216 u19 19) u83 83),Z2167,Z2167⟩,Z3035,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u66 Z183 66),Z4761,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u75 Z1396 75),Z5730,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u35 Z2206 35),(R (R Z7412 u19 19) u83 83),(R u35 Z2206 35),(R u35 Z2206 35)⟩,Z3103⟩,⟨⟨(R u75 Z595 75),Z5067,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1548 96),(R Z6012 u4 4),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z7593 u19 19) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1004,Z5254,Z1004,Z1004⟩,⟨(R u35 (R u3 Z1774 3) 35),(R (R Z6447 u19 19) u83 83),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,Z2647,Z3531⟩,⟨⟨(R u32 Z1206 32),Z5455,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R Z6914 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2853,Z3764⟩⟩,⟨⟨⟨Z346,Z4858,Z346,Z346⟩,⟨(R u96 Z1445 96),Z5770,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z7467,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5109,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z6208,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R Z7617 u19 19) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3375⟩,⟨⟨Z1057,Z5306,Z1057,Z1057⟩,⟨(R Z1869 u99 99),Z6612,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u49 Z2688 49),Z3617⟩,⟨⟨(R u96 Z1244 96),Z5534,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R (R (R Z6969 u19 19) u70 70) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2946,Z3824⟩⟩,⟨⟨⟨Z471,Z4911,Z471,Z471⟩,⟨Z1497,Z5826,Z1497,Z1497⟩,⟨Z2307,Z7544,Z2307,Z2307⟩,Z3182⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z5149,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u32 Z1638 32),(R (R Z6352 u19 19) u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z7633,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨Z1104,Z5361,Z1104,Z1104⟩,⟨Z1924,(R (R (R (R Z6718 u4 4) u19 19) u70 70) u83 83),Z1924,Z1924⟩,(R Z2755 u50 50),Z3660⟩,⟨⟨Z1315,Z5581,Z1315,Z1315⟩,⟨Z2144,(R (R (R Z7097 u7 7) u19 19) u83 83),Z2144,Z2144⟩,Z2999,Z3860⟩⟩,⟨⟨⟨(R Z508 u73 73),Z5019,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1513,Z5862,Z1513,Z1513⟩,⟨Z2333,(R (R Z7575 u19 19) u83 83),Z2333,Z2333⟩,Z3235⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5182,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R (R Z6425 u19 19) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2478 112),Z3465⟩,⟨⟨Z1148,Z5396,Z1148,Z1148⟩,⟨Z1977,(R (R (R Z6811 u4 4) u19 19) u83 83),Z1977,Z1977⟩,Z2807,Z3710⟩,⟨⟨Z1352,Z5689,Z1352,Z1352⟩,⟨Z2172,(R (R Z7221 u19 19) u83 83),Z2172,Z2172⟩,(R Z3048 u121 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3885,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1357,Z5703,Z1357,Z1357⟩,⟨Z2182,(R (R Z7226 u19 19) u83 83),Z2182,Z2182⟩,Z3073⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5036,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1518,Z5870,Z1518,Z1518⟩,⟨Z2338,(R (R Z7581 u19 19) u83 83),Z2338,Z2338⟩,Z3251⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5194,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6432 u19 19) u83 83),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2484 112),Z3495⟩,⟨⟨Z1178,Z5403,Z1178,Z1178⟩,⟨Z2006,(R (R (R Z6816 u4 4) u19 19) u83 83),Z2006,Z2006⟩,(R u115 Z2818 115),Z3733⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4768,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1414 32),Z5745,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2228 75),(R (R Z7418 u19 19) u83 83),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3109⟩,⟨⟨Z621,Z5078,Z621,Z621⟩,⟨(R u96 Z1559 96),(R (R (R Z6052 u19 19) u70 70) u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),(R (R Z7606 u19 19) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3318⟩,⟨⟨Z1031,Z5273,Z1031,Z1031⟩,⟨(R u35 Z1820 35),Z6476,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u115 Z2659 115),Z3560⟩,⟨⟨(R u32 Z1216 32),Z5483,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R Z6953 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2869,Z3773⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4866,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5780,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R (R Z7493 u19 19) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z676,Z5120,Z676,Z676⟩,⟨(R u96 Z1602 96),(R (R Z6300 u19 19) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R (R Z7622 u19 19) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3394⟩,⟨⟨Z1070,Z5329,Z1070,Z1070⟩,⟨Z1885,Z6644,Z1885,Z1885⟩,(R u49 Z2699 49),Z3633⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5544,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6989 u70 70),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z2967 u50 50) u57 57),Z3830⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4948,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1502,Z5839,Z1502,Z1502⟩,⟨Z2315,Z7560,Z2315,Z2315⟩,Z3193⟩,⟨⟨Z764,Z5164,Z764,Z764⟩,⟨(R u96 Z1644 96),(R (R Z6406 u19 19) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z7661,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩,⟨⟨Z1125,Z5370,Z1125,Z1125⟩,⟨Z1943,(R Z6779 u4 4),Z1943,Z1943⟩,Z2776,Z3668⟩,⟨⟨Z1333,Z5624,Z1333,Z1333⟩,⟨Z2156,(R (R (R Z7103 u7 7) u19 19) u83 83),Z2156,Z2156⟩,(R (R Z3020 u51 51) u57 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4741,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1364,Z5713,Z1364,Z1364⟩,⟨Z2186,Z7249,Z2186,Z2186⟩,Z3080⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5045,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1530 32),(R (R Z5956 u4 4) u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,(R (R Z7585 u19 19) u83 83),Z2342,Z2342⟩,Z3260⟩,⟨⟨Z920,Z5202,Z920,Z920⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6436 u19 19) u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u115 (R u113 Z2602 113) 115),Z3515⟩,⟨⟨Z1190,Z5408,Z1190,Z1190⟩,⟨Z2018,(R Z6827 u4 4),Z2018,Z2018⟩,(R u115 Z2830 115),Z3756⟩⟩,⟨⟨⟨Z267,Z4792,Z267,Z267⟩,⟨(R u32 Z1424 32),Z5751,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R (R Z7422 u19 19) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3119⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5086,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6100 u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),(R (R Z7610 u19 19) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3328⟩,⟨⟨(R Z1038 u83 83),Z5291,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1858,Z6512,Z1858,Z1858⟩,(R u115 Z2663 115),Z3575⟩,⟨⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z6961 u19 19) u70 70) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2879,Z3810⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4883,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1477,Z5788,Z1477,Z1477⟩,⟨(R u112 Z2285 112),(R (R Z7497 u19 19) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3158⟩,⟨⟨Z697,Z5134,Z697,Z697⟩,⟨(R u96 Z1606 96),Z6324,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R (R Z7626 u19 19) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3412⟩,⟨⟨Z1095,Z5336,Z1095,Z1095⟩,⟨(R (R Z1897 u5 5) u33 33),Z6672,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2742,Z3641⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5562,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7069 u7 7) u19 19) u83 83),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z2988,Z3847⟩⟩,⟨⟨⟨(R u66 Z499 66),Z4998,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1506,Z5849,Z1506,Z1506⟩,⟨Z2326,(R (R Z7567 u19 19) u83 83),Z2326,Z2326⟩,Z3207⟩,⟨⟨Z770,Z5170,Z770,Z770⟩,⟨(R u96 Z1648 96),(R (R Z6412 u19 19) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z7670,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3452⟩,⟨⟨Z1134,Z5380,Z1134,Z1134⟩,⟨Z1956,(R (R (R Z6793 u4 4) u19 19) u83 83),Z1956,Z1956⟩,(R (R Z2783 u114 114) u117 117),Z3699⟩,⟨⟨Z1338,Z5669,Z1338,Z1338⟩,⟨Z2164,(R (R Z7189 u19 19) u83 83),Z2164,Z2164⟩,(R u115 Z3030 115),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),Z4752,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R (R Z1386 u11 11) u19 19),Z5723,(R (R Z1386 u11 11) u19 19),(R (R Z1386 u11 11) u19 19)⟩,⟨(R u35 Z2197 35),Z7404,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z3093⟩,⟨⟨(R Z591 u4 4),Z5056,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1535 32),(R (R (R Z5980 u4 4) u19 19) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R (R Z7590 u19 19) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5248,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6443 u19 19) u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2628,Z3522⟩,⟨⟨(R Z1199 u83 83),Z5416,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z2025 u99 99),(R Z6903 u70 70),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R Z2837 u117 117),Z3761⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4816,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z5764,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z7431,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3126 u57 57)⟩,⟨⟨Z654,Z5101,Z654,Z654⟩,⟨(R u32 Z1578 32),(R (R (R Z6120 u7 7) u19 19) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R (R Z7614 u19 19) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3337⟩,⟨⟨Z1042,Z5299,Z1042,Z1042⟩,⟨(R Z1866 u99 99),Z6552,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u49 Z2682 49),Z3614⟩,⟨⟨(R u96 Z1238 96),Z5528,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6966 u19 19) u70 70) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2890,Z3820⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4899,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1485,Z5816,Z1485,Z1485⟩,⟨Z2295,Z7539,Z2295,Z2295⟩,Z3179⟩,⟨⟨(R Z721 u70 70),Z5141,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1630 32),Z6348,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),(R (R Z7630 u19 19) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3432⟩,⟨⟨Z1101,Z5356,Z1101,Z1101⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6696,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2749,Z3654⟩,⟨⟨Z1307,Z5571,Z1307,Z1307⟩,⟨Z2136,(R Z7094 u7 7),Z2136,Z2136⟩,(R (R Z2996 u114 114) u121 121),Z3854⟩⟩,⟨⟨⟨(R u66 Z503 66),Z5014,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1510,Z5857,Z1510,Z1510⟩,⟨Z2330,(R (R Z7572 u19 19) u83 83),Z2330,Z2330⟩,Z3222⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5177,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R (R Z6421 u19 19) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2475 112),Z3462⟩,⟨⟨(R Z1145 u70 70),Z5391,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1972 u70 70),(R (R (R Z6807 u4 4) u19 19) u83 83),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2795,Z3706⟩,⟨⟨Z1343,Z5683,Z1343,Z1343⟩,⟨Z2168,(R (R Z7217 u19 19) u83 83),Z2168,Z2168⟩,(R u115 Z3042 115),Z3877⟩⟩⟩,⟨⟨⟨⟨Z184,Z4762,Z184,Z184⟩,⟨(R u75 Z1398 75),Z5731,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R Z2212 u11 11),(R (R Z7413 u19 19) u83 83),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3104⟩,⟨⟨(R u75 Z599 75),Z5069,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1549 96),(R Z6020 u4 4),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z7594 u19 19) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5256,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R u35 (R u3 Z1783 3) 35),(R (R Z6448 u19 19) u83 83),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,Z2648,Z3536⟩,⟨⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R (R (R Z6933 u19 19) u70 70) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2864,Z3765⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4860,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),Z5772,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z7485,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3134⟩,⟨⟨(R Z668 u69 69),Z5111,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1582 32),Z6212,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z7618 u19 19) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3376⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5308,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1870,Z6616,Z1870,Z1870⟩,(R u49 Z2692 49),Z3618⟩,⟨⟨(R u96 Z1245 96),Z5538,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R (R (R Z6970 u19 19) u70 70) u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2958,Z3826⟩⟩,⟨⟨⟨Z472,Z4914,Z472,Z472⟩,⟨Z1498,Z5828,Z1498,Z1498⟩,⟨Z2311,Z7545,Z2311,Z2311⟩,Z3184⟩,⟨⟨(R Z747 u11 11),Z5150,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1639 32),Z6392,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),Z7645,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z1105,Z5362,Z1105,Z1105⟩,⟨Z1925,(R (R Z6721 u4 4) u70 70),Z1925,Z1925⟩,(R Z2756 u50 50),Z3661⟩,⟨⟨Z1316,Z5582,Z1316,Z1316⟩,⟨Z2145,(R (R (R Z7099 u7 7) u19 19) u83 83),Z2145,Z2145⟩,Z3005,Z3861⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5028,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1514,Z5863,Z1514,Z1514⟩,⟨Z2334,(R (R Z7576 u19 19) u83 83),Z2334,Z2334⟩,Z3236⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5186,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R (R Z6427 u19 19) u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2479 112),Z3467⟩,⟨⟨Z1152,Z5397,Z1152,Z1152⟩,⟨(R u35 Z1978 35),(R (R (R Z6812 u4 4) u19 19) u83 83),(R u35 Z1978 35),(R u35 Z1978 35)⟩,(R Z2808 u51 51),Z3712⟩,⟨⟨Z1353,Z5691,Z1353,Z1353⟩,⟨Z2176,(R (R Z7222 u19 19) u83 83),Z2176,Z2176⟩,Z3052,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3886,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1358,Z5704,Z1358,Z1358⟩,⟨Z2183,Z7228,Z2183,Z2183⟩,Z3074⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5038,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5871,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,(R (R Z7582 u19 19) u83 83),Z2339,Z2339⟩,Z3252⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5198,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6433 u19 19) u83 83),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u112 Z2485 112),Z3496⟩,⟨⟨Z1184,Z5404,Z1184,Z1184⟩,⟨Z2007,(R (R (R Z6817 u4 4) u19 19) u83 83),Z2007,Z2007⟩,(R u115 Z2819 115),Z3735⟩⟩,⟨⟨⟨Z261,Z4774,Z261,Z261⟩,⟨(R u32 Z1418 32),Z5746,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2231 75),(R (R Z7419 u19 19) u83 83),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3113⟩,⟨⟨Z622,Z5080,Z622,Z622⟩,⟨(R u96 Z1560 96),(R Z6080 u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),(R (R Z7607 u19 19) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3322⟩,⟨⟨Z1034,Z5275,Z1034,Z1034⟩,⟨(R u35 Z1821 35),Z6480,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u115 Z2660 115),Z3561⟩,⟨⟨(R u32 Z1218 32),Z5488,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z6956 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2870,Z3774⟩⟩,⟨⟨⟨Z353,Z4875,Z353,Z353⟩,⟨Z1463,Z5784,Z1463,Z1463⟩,⟨(R u112 Z2279 112),(R (R Z7494 u19 19) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z677,Z5121,Z677,Z677⟩,⟨(R u96 Z1603 96),Z6304,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R (R Z7623 u19 19) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3395⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5330,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6656,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u49 Z2700 49),Z3635⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5547,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7040 u7 7) u19 19) u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z2968 u50 50) u57 57),Z3831⟩⟩,⟨⟨⟨(R u66 Z496 66),Z4950,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1503,Z5841,Z1503,Z1503⟩,⟨Z2318,Z7563,Z2318,Z2318⟩,Z3201⟩,⟨⟨Z765,Z5165,Z765,Z765⟩,⟨(R u96 Z1645 96),(R (R Z6408 u19 19) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),Z7662,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3447⟩,⟨⟨Z1126,Z5374,Z1126,Z1126⟩,⟨Z1951,(R (R (R Z6780 u4 4) u19 19) u83 83),Z1951,Z1951⟩,Z2780,Z3670⟩,⟨⟨Z1335,Z5649,Z1335,Z1335⟩,⟨Z2159,(R (R (R Z7104 u7 7) u19 19) u83 83),Z2159,Z2159⟩,(R (R Z3021 u51 51) u57 57),Z3869⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z4743,(R (R u66 Z87 66) u70 70),(R (R u66 Z87 66) u70 70)⟩,⟨Z1373,Z5714,Z1373,Z1373⟩,⟨Z2187,Z7269,Z2187,Z2187⟩,Z3081⟩,⟨⟨Z565,Z5046,Z565,Z565⟩,⟨(R u32 Z1532 32),(R Z5964 u4 4),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2343,(R (R Z7586 u19 19) u83 83),Z2343,Z2343⟩,Z3261⟩,⟨⟨(R u66 Z921 66),Z5204,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1749,(R (R Z6440 u19 19) u83 83),Z1749,Z1749⟩,(R u115 (R u113 Z2603 113) 115),Z3517⟩,⟨⟨Z1194,Z5409,Z1194,Z1194⟩,⟨Z2019,(R Z6833 u4 4),Z2019,Z2019⟩,(R u115 Z2831 115),Z3758⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4793,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5752,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z7424,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3120⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5087,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),(R (R (R Z6117 u7 7) u19 19) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R (R Z7611 u19 19) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3331⟩,⟨⟨(R Z1039 u83 83),Z5292,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1860,Z6524,Z1860,Z1860⟩,(R u115 Z2664 115),Z3579⟩,⟨⟨(R u96 Z1232 96),Z5521,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6963 u19 19) u70 70) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2882,Z3813⟩⟩,⟨⟨⟨Z385,Z4885,Z385,Z385⟩,⟨Z1481,Z5801,Z1481,Z1481⟩,⟨(R u112 Z2286 112),(R (R Z7498 u19 19) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3163⟩,⟨⟨(R Z718 u70 70),Z5136,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1607 96),Z6332,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z7627 u19 19) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3417⟩,⟨⟨Z1096,Z5338,Z1096,Z1096⟩,⟨Z1899,Z6676,Z1899,Z1899⟩,Z2743,Z3644⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5563,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7082 u7 7) u19 19) u83 83),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z2991,Z3848⟩⟩,⟨⟨⟨(R u66 Z500 66),Z5001,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1507,Z5852,Z1507,Z1507⟩,⟨Z2327,(R (R Z7568 u19 19) u83 83),Z2327,Z2327⟩,Z3208⟩,⟨⟨Z774,Z5171,Z774,Z774⟩,⟨(R u96 Z1649 96),(R (R Z6417 u19 19) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),Z7696,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3455⟩,⟨⟨Z1139,Z5381,Z1139,Z1139⟩,⟨Z1958,(R Z6796 u4 4),Z1958,Z1958⟩,(R (R Z2785 u114 114) u117 117),Z3701⟩,⟨⟨Z1340,Z5671,Z1340,Z1340⟩,⟨Z2165,(R (R Z7202 u19 19) u83 83),Z2165,Z2165⟩,(R u115 Z3033 115),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),Z4758,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u75 Z1389 75),Z5727,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2201,Z7410,Z2201,Z2201⟩,Z3094⟩,⟨⟨(R u75 Z593 75),Z5061,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1546 96),(R Z5992 u4 4),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z7591 u19 19) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z989,Z5250,Z989,Z989⟩,⟨(R u35 Z1770 35),(R (R Z6444 u19 19) u83 83),(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2645,Z3524⟩,⟨⟨Z1201,Z5417,Z1201,Z1201⟩,⟨(R Z2028 u99 99),(R (R (R Z6904 u19 19) u70 70) u83 83),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z2840,Z3762⟩⟩,⟨⟨⟨Z335,Z4822,Z335,Z335⟩,⟨(R u96 Z1440 96),Z5766,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z7434,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3127 u57 57)⟩,⟨⟨Z660,Z5105,Z660,Z660⟩,⟨(R u32 Z1579 32),(R (R Z6182 u19 19) u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,(R (R Z7615 u19 19) u83 83),Z2401,Z2401⟩,Z3339⟩,⟨⟨Z1044,Z5301,Z1044,Z1044⟩,⟨(R Z1867 u99 99),Z6604,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u49 Z2686 49),Z3615⟩,⟨⟨(R u96 Z1241 96),Z5530,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6967 u19 19) u70 70) u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2891,Z3821⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4900,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1486,Z5817,Z1486,Z1486⟩,⟨Z2300,Z7542,Z2300,Z2300⟩,Z3180⟩,⟨⟨(R Z723 u70 70),Z5143,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u32 Z1635 32),(R (R Z6349 u19 19) u83 83),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2433 112),(R (R Z7631 u19 19) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3433⟩,⟨⟨Z1102,Z5359,Z1102,Z1102⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6700,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2750,Z3656⟩,⟨⟨Z1309,Z5575,Z1309,Z1309⟩,⟨Z2138,(R (R (R Z7095 u7 7) u19 19) u83 83),Z2138,Z2138⟩,(R (R Z2997 u114 114) u121 121),Z3855⟩⟩,⟨⟨⟨Z504,Z5015,Z504,Z504⟩,⟨Z1511,Z5858,Z1511,Z1511⟩,⟨Z2331,(R (R Z7573 u19 19) u83 83),Z2331,Z2331⟩,Z3224⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5179,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),(R (R Z6423 u19 19) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2476 112),Z3463⟩,⟨⟨(R Z1146 u70 70),Z5393,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1974 u70 70),(R (R (R Z6808 u4 4) u19 19) u83 83),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2796,Z3707⟩,⟨⟨Z1348,Z5685,Z1348,Z1348⟩,⟨Z2170,(R (R Z7219 u19 19) u83 83),Z2170,Z2170⟩,(R u115 Z3043 115),Z3878⟩⟩⟩,⟨⟨⟨⟨Z185,Z4764,Z185,Z185⟩,⟨(R u75 Z1402 75),Z5737,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2218,(R (R Z7415 u19 19) u83 83),Z2218,Z2218⟩,Z3105⟩,⟨⟨(R u75 Z600 75),Z5071,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1556 96),(R Z6044 u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z7595 u19 19) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z1015 u4 4),Z5267,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z6452,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,(R (R Z2649 u50 50) u51 51),Z3553⟩,⟨⟨(R u32 Z1210 32),Z5462,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R (R (R Z6946 u19 19) u70 70) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2865,Z3767⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4861,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5775,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R (R Z7489 u19 19) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3135⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5113,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z6224,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R (R Z7619 u19 19) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3378⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5309,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1871,Z6628,Z1871,Z1871⟩,(R u49 Z2693 49),Z3619⟩,⟨⟨(R u96 Z1247 96),Z5539,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R Z6972 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2959,Z3827⟩⟩,⟨⟨⟨Z478,Z4915,Z478,Z478⟩,⟨Z1499,Z5830,Z1499,Z1499⟩,⟨Z2312,Z7551,Z2312,Z2312⟩,Z3189⟩,⟨⟨(R Z748 u7 7),Z5151,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1640 32),(R (R Z6402 u19 19) u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),Z7649,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩,⟨⟨Z1114,Z5363,Z1114,Z1114⟩,⟨Z1930,(R (R Z6725 u4 4) u70 70),Z1930,Z1930⟩,(R Z2757 u50 50),Z3663⟩,⟨⟨Z1317,Z5583,Z1317,Z1317⟩,⟨Z2146,(R (R (R Z7100 u7 7) u19 19) u83 83),Z2146,Z2146⟩,Z3006,Z3862⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5029,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1515,Z5865,Z1515,Z1515⟩,⟨Z2335,(R (R Z7577 u19 19) u83 83),Z2335,Z2335⟩,Z3248⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5188,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z6428 u19 19) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2481 112),Z3488⟩,⟨⟨Z1163,Z5399,Z1163,Z1163⟩,⟨(R u35 Z1988 35),(R (R (R Z6813 u4 4) u19 19) u83 83),(R u35 Z1988 35),(R u35 Z1988 35)⟩,(R Z2809 u51 51),Z3713⟩,⟨⟨Z1354,Z5692,Z1354,Z1354⟩,⟨Z2178,(R (R Z7223 u19 19) u83 83),Z2178,Z2178⟩,Z3054,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4733,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1359,Z5706,Z1359,Z1359⟩,⟨Z2184,Z7231,Z2184,Z2184⟩,Z3075⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5040,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5872,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,(R (R Z7583 u19 19) u83 83),Z2340,Z2340⟩,Z3253⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5200,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6434 u19 19) u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2487 112),Z3510⟩,⟨⟨Z1188,Z5406,Z1188,Z1188⟩,⟨Z2013,(R Z6821 u4 4),Z2013,Z2013⟩,(R u115 Z2820 115),Z3750⟩⟩,⟨⟨⟨Z262,Z4789,Z262,Z262⟩,⟨(R u32 Z1419 32),Z5747,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u99 99),(R (R Z7420 u19 19) u83 83),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3114⟩,⟨⟨Z628,Z5081,Z628,Z628⟩,⟨(R u96 Z1561 96),(R Z6084 u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),(R (R Z7608 u19 19) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3324⟩,⟨⟨(R Z1036 u83 83),Z5286,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1844 u4 4),Z6484,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u115 Z2661 115),Z3564⟩,⟨⟨(R u32 Z1219 32),Z5497,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R (R (R Z6959 u19 19) u70 70) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2876,Z3793⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4876,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R (R Z7495 u19 19) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z678,Z5131,Z678,Z678⟩,⟨(R u96 Z1604 96),Z6308,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R (R Z7624 u19 19) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3397⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5333,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6660,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2734,Z3637⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5548,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7049 u7 7),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z2970 u50 50) u57 57),Z3832⟩⟩,⟨⟨⟨Z497,Z4960,Z497,Z497⟩,⟨Z1504,Z5842,Z1504,Z1504⟩,⟨Z2319,Z7564,Z2319,Z2319⟩,Z3202⟩,⟨⟨(R u75 Z767 75),Z5166,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1646 96),(R (R Z6409 u19 19) u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),Z7664,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3449⟩,⟨⟨Z1128,Z5376,Z1128,Z1128⟩,⟨Z1953,(R Z6783 u4 4),Z1953,Z1953⟩,(R (R Z2781 u114 114) u117 117),Z3680⟩,⟨⟨Z1336,Z5652,Z1336,Z1336⟩,⟨Z2161,(R (R (R Z7105 u7 7) u19 19) u83 83),Z2161,Z2161⟩,(R (R Z3023 u51 51) u57 57),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z4745,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R (R Z1381 u11 11) u19 19),Z5716,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨Z2188,(R (R Z7398 u19 19) u83 83),Z2188,Z2188⟩,Z3088⟩,⟨⟨(R Z588 u11 11),Z5052,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1533 32),(R (R (R Z5977 u4 4) u19 19) u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2344,(R (R Z7587 u19 19) u83 83),Z2344,Z2344⟩,Z3262⟩,⟨⟨(R u66 Z923 66),Z5206,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u66 Z1751 66),(R (R Z6441 u19 19) u83 83),(R u66 Z1751 66),(R u66 Z1751 66)⟩,(R u115 (R u113 Z2612 113) 115),Z3519⟩,⟨⟨(R Z1195 u83 83),Z5413,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2023,(R Z6871 u4 4),Z2023,Z2023⟩,(R u115 Z2832 115),Z3759⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4797,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z5760,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z7428,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3121⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5093,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),(R (R (R Z6118 u7 7) u19 19) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R (R Z7612 u19 19) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3333⟩,⟨⟨(R Z1040 u83 83),Z5294,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1863,Z6532,Z1863,Z1863⟩,Z2671,Z3589⟩,⟨⟨(R u96 Z1235 96),Z5522,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z6964 u19 19) u70 70) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2887,Z3816⟩⟩,⟨⟨⟨Z386,Z4887,Z386,Z386⟩,⟨Z1483,Z5813,Z1483,Z1483⟩,⟨(R u112 Z2287 112),(R (R Z7499 u19 19) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3168⟩,⟨⟨(R Z719 u70 70),Z5137,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1608 96),Z6336,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R Z7628 u19 19) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3418⟩,⟨⟨Z1099,Z5339,Z1099,Z1099⟩,⟨(R (R Z1918 u97 97) u117 117),Z6680,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2744,Z3649⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5566,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7087 u7 7),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R (R Z2993 u114 114) u121 121),Z3849⟩⟩,⟨⟨⟨Z501,Z5002,Z501,Z501⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,⟨Z2328,(R (R Z7570 u19 19) u83 83),Z2328,Z2328⟩,Z3210⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5172,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),(R (R Z6419 u19 19) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z7745,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3456⟩,⟨⟨(R Z1142 u70 70),Z5389,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1962,(R Z6800 u4 4),Z1962,Z1962⟩,(R Z2786 u114 114),Z3703⟩,⟨⟨Z1341,Z5679,Z1341,Z1341⟩,⟨Z2166,(R (R Z7215 u19 19) u83 83),Z2166,Z2166⟩,(R u115 Z3034 115),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),Z4760,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1390,Z5728,Z1390,Z1390⟩,⟨(R u35 Z2203 35),(R (R Z7411 u19 19) u83 83),(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3101⟩,⟨⟨(R u75 Z594 75),Z5066,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1547 96),(R Z6008 u4 4),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R (R Z7592 u19 19) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1002,Z5251,Z1002,Z1002⟩,⟨(R u35 (R u3 Z1772 3) 35),(R (R Z6446 u19 19) u83 83),(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,Z2646,Z3525⟩,⟨⟨(R u32 Z1203 32),Z5453,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,(R Z6906 u70 70),Z2030,Z2030⟩,Z2841,Z3763⟩⟩,⟨⟨⟨Z336,Z4848,Z336,Z336⟩,⟨(R u96 Z1444 96),Z5768,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z7452,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5108,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),(R (R Z6184 u19 19) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R (R Z7616 u19 19) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3372⟩,⟨⟨Z1051,Z5302,Z1051,Z1051⟩,⟨(R Z1868 u99 99),Z6608,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u49 Z2687 49),Z3616⟩,⟨⟨(R u96 Z1242 96),Z5531,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z6968 u19 19) u70 70) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2892,Z3823⟩⟩,⟨⟨⟨Z459,Z4903,Z459,Z459⟩,⟨Z1489,Z5819,Z1489,Z1489⟩,⟨Z2306,Z7543,Z2306,Z2306⟩,Z3181⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨(R u32 Z1636 32),(R (R Z6351 u19 19) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),(R (R Z7632 u19 19) u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨Z1103,Z5360,Z1103,Z1103⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6717 u4 4) u70 70),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2754,Z3658⟩,⟨⟨Z1312,Z5580,Z1312,Z1312⟩,⟨Z2141,(R (R (R Z7096 u7 7) u19 19) u83 83),Z2141,Z2141⟩,(R Z2998 u114 114),Z3859⟩⟩,⟨⟨⟨(R u66 Z505 66),Z5017,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1512,Z5859,Z1512,Z1512⟩,⟨Z2332,(R (R Z7574 u19 19) u83 83),Z2332,Z2332⟩,Z3234⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5181,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R (R Z6424 u19 19) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2477 112),Z3464⟩,⟨⟨(R Z1147 u70 70),Z5395,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1976 u70 70),(R (R (R Z6810 u4 4) u19 19) u83 83),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2797,Z3708⟩,⟨⟨Z1351,Z5687,Z1351,Z1351⟩,⟨Z2171,(R (R Z7220 u19 19) u83 83),Z2171,Z2171⟩,(R u115 Z3045 115),Z3879⟩⟩⟩,⟨⟨⟨⟨Z186,Z4766,Z186,Z186⟩,⟨(R Z1408 u83 83),Z5743,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u75 Z2219 75),(R (R Z7416 u19 19) u83 83),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3107⟩,⟨⟨Z617,Z5072,Z617,Z617⟩,⟨(R u96 Z1557 96),(R (R (R Z6049 u19 19) u70 70) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R (R Z7596 u19 19) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1028,Z5270,Z1028,Z1028⟩,⟨Z1818,Z6464,Z1818,Z1818⟩,(R (R Z2651 u50 50) u51 51),Z3557⟩,⟨⟨(R u32 Z1212 32),Z5476,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6948 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2866,Z3769⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4862,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5777,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R (R Z7490 u19 19) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3141⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5114,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),(R (R Z6297 u19 19) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R (R Z7620 u19 19) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3380⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5312,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1873,Z6632,Z1873,Z1873⟩,(R u49 Z2694 49),Z3620⟩,⟨⟨Z1254,Z5541,Z1254,Z1254⟩,⟨Z2083,(R Z6975 u70 70),Z2083,Z2083⟩,Z2962,Z3828⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z4917,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1500,Z5833,Z1500,Z1500⟩,⟨Z2313,Z7552,Z2313,Z2313⟩,Z3191⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5153,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u32 Z1642 32),(R (R Z6404 u19 19) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z7651,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3441⟩,⟨⟨Z1119,Z5366,Z1119,Z1119⟩,⟨Z1931,(R (R (R (R Z6735 u4 4) u7 7) u19 19) u83 83),Z1931,Z1931⟩,(R Z2759 u50 50),Z3665⟩,⟨⟨Z1327,Z5586,Z1327,Z1327⟩,⟨Z2151,(R (R (R Z7101 u7 7) u19 19) u83 83),Z2151,Z2151⟩,Z3009,Z3863⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5030,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1516,Z5868,Z1516,Z1516⟩,⟨Z2336,(R (R Z7578 u19 19) u83 83),Z2336,Z2336⟩,Z3249⟩,⟨⟨Z883,Z5189,Z883,Z883⟩,⟨Z1712,(R (R Z6429 u19 19) u83 83),Z1712,Z1712⟩,(R u112 Z2482 112),Z3491⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5401,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨(R u35 Z1989 35),(R (R (R Z6814 u4 4) u19 19) u83 83),(R u35 Z1989 35),(R u35 Z1989 35)⟩,(R Z2810 u51 51),Z3715⟩,⟨⟨Z1355,Z5701,Z1355,Z1355⟩,⟨Z2179,(R (R Z7224 u19 19) u83 83),Z2179,Z2179⟩,Z3060,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27295 ok27295)
