import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s43074 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 1144052309766652090) (lf 8560181039900245147660) (lf 1204357)) (node (lf 29140078370853) (lf 8043681215233716191248) (lf 891820483057057842) (lf 29140078370853)) (node (lf 46734412161093) (lf 9371756731943835041836) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 1107974028952256532) (lf 14832853197) (lf 14832853197))) (node (node (lf 774704907479523460) (lf 3440913) (lf 1125977980356427790) (lf 774704907479523460)) (node (lf 15704998062) (lf 6346391615862070296604) (lf 15704998062) (lf 15704998062)) (node (lf 120410416455883) (lf 9298239976024551850036) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676933) (lf 882796797234806822) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525703317) (lf 3506497) (lf 7231871356900223533078) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 8855419025868775440412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125297806) (lf 9372062995410194464846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 1107996569813041226) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87421711769747) (lf 3449251) (lf 7305658340891777351716) (lf 87421711769747)) (node (lf 4094124077) (lf 9371900839435329765406) (lf 4094124077) (lf 4094124077)) (node (lf 16577716439) (lf 1157516373094875148) (lf 16577716439) (lf 16577716439)) (node (lf 974899) (lf 891787497708077064) (lf 974899) (lf 974899)))) (node (node (node (lf 581641) (lf 139104127525053) (lf 7231799294908138962958) (lf 581641)) (node (lf 1026919682631049348) (lf 7379400274593406222360) (lf 1062960569982206002) (lf 1026919682631049348)) (node (lf 1026937276964839556) (lf 7379508373079091216430) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376054815) (lf 1062938032812687382) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198713999) (lf 3293467) (lf 9076536755975767752724) (lf 113811198713999)) (node (lf 15906218125) (lf 6715371533333206204444) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114897932) (lf 9371900852629469298742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 1157560355305472038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 30238650343447) (lf 3244363) (lf 1125982378402398230) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 7600833264370896437278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948559) (lf 141296371245064) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574799) (lf 1157562559026380908) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 33537051025421) (lf 3441023) (lf 9076680879959936892964) (lf 33537051025421)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1157562552583929868) (lf 8120901705) (lf 8120901705)) (node (lf 140204444672231) (lf 9076707886164538376200) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 84122371432581) (lf 115457138711701987074490430) (lf 7305658328797149446158) (lf 84122371432581)) (node (lf 57727112241189) (lf 6641602569237720039448) (lf 137447141703730) (lf 57727112241189)) (node (lf 57729259986953) (lf 9371873826633658515502) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 882790198017556506) (lf 778321) (lf 778321))) (node (node (lf 82209907356971112272592904) (lf 3260709) (lf 9224254823753788719124) (lf 82209907356971112272592904)) (node (lf 131404458746023) (lf 7379508363183486566428) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 8043744288718243676218) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 135250735710258) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 819742003801809042) (lf 3391835) (lf 9224281846451064619030) (lf 819742003801809042)) (node (lf 8120639543) (lf 8043591150937750011934) (lf 8120639543) (lf 8120639543)) (node (lf 14631485586) (lf 725162012505718792) (lf 14631485586) (lf 14631485586)) (node (lf 140203773485231) (lf 6124958618387998687240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 34636696870935) (lf 7379409277394614468624) (lf 891803990382493734) (lf 34636696870935)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195851) (lf 1157536164438687758) (lf 67626341195851) (lf 67626341195851)) (node (lf 66528440393817) (lf 7305577262904345001996) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 9076680867865308987406) (lf 42333143965709)) (node (lf 97318121808009) (lf 7600878297068635340824) (lf 1107994367904088134) (lf 97318121808009)) (node (lf 128107132035269) (lf 7600977391653600460852) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810641) (lf 90170758414372) (lf 1810641) (lf 1810641))) (node (node (lf 1220629) (lf 3195187) (lf 6125012669280108625942) (lf 1220629)) (node (lf 16174686383) (lf 7600896313666168111132) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 9372026963314640552008) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056427) (lf 1157536168196784198) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 3342701) (lf 9076545766473557393434) (lf 84122774184073)) (node (lf 9150418326558640242840) (lf 8855274911780210950174) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1761367) (lf 141296371925000) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991999184976) (lf 8559964864919107715080) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 122606218043535) (lf 7600842263873569800208) (lf 891803993469665318) (lf 122606218043535)) (node (lf 1564857) (lf 9298275998224501112872) (lf 1564857) (lf 1564857)) (node (lf 14698504347) (lf 693635715132768276) (lf 14698504347) (lf 14698504347)) (node (lf 69827377979483) (lf 7305658327697637818380) (lf 69827377979483) (lf 69827377979483))))) (node (node (node (node (lf 11074084997) (lf 68727732084797) (lf 9076707888363561631756) (lf 11074084997)) (node (lf 160532187676709) (lf 8855364976076177129488) (lf 1071964470836232242) (lf 160532187676709)) (node (lf 178126521466949) (lf 8855274919476792344620) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353237) (lf 738678859641421846) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828892453707908) (lf 3178773) (lf 7305586274501646270484) (lf 918828892453707908)) (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593524939) (lf 8043618185729653817398) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040927463) (lf 909818394999078950) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3195205) (lf 8707610882799672016918) (lf 99516339626117)) (node (lf 103366442524820) (lf 9372026939125384740892) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436465229) (lf 9372062998708729348180) (lf 5436465229) (lf 5436465229)) (node (lf 132507057627309) (lf 1071984265468428392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120407060603027) (lf 3187075) (lf 9076545771971115532324) (lf 120407060603027)) (node (lf 8389107765) (lf 9150566932148176764958) (lf 8389107765) (lf 8389107765)) (node (lf 16577650839) (lf 882782501436162060) (lf 16577650839) (lf 16577650839)) (node (lf 8389566549) (lf 1071931485487251464) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 319511) (lf 9445872513899808129212) (lf 9076473702282449567758) (lf 319511)) (node (lf 1324087980348211239) (lf 6641539518842936737816) (lf 1126010965704917042) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 7896026214343152943150) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070935) (lf 88520753315862) (lf 14967070935) (lf 14967070935))) (node (node (lf 113261375783055) (lf 3473693) (lf 747678909788897300) (lf 113261375783055)) (node (lf 61026049777679) (lf 8855193845887406506012) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849541) (lf 9298140897932261146678) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621357445551554600) (lf 108862456250418) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 3691241495) (lf 3391821) (lf 9076680872263355498518) (lf 3691241495)) (node (lf 135802102669463) (lf 6862972508620426952734) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432081) (lf 141302814277665) (lf 14027432081) (lf 14027432081)) (node (lf 1648386740367253582) (lf 1126030759531855982) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 85837127537679366701088780) (lf 6198790635077291409424) (lf 8560199067492894195748) (lf 85837127537679366701088780)) (node (lf 4228341791) (lf 8855247895680004816936) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 1157507577135939598) (lf 14564384969) (lf 14564384969)) (node (lf 136905775308983) (lf 9076870015751124008968) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 110512261111941) (lf 9445881521099197104318) (lf 9076545759876487626766) (lf 110512261111941)) (node (lf 89462576903014139050622984) (lf 7600842268271616311320) (lf 9076689904751377694788) (lf 89462576903014139050622984)) (node (lf 99135164195684672269221896) (lf 9372026949020989390894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1056861) (lf 1044923634571608090) (lf 1056861) (lf 1056861))) (node (node (lf 79724190736521) (lf 3211559) (lf 9076689878363098628116) (lf 79724190736521)) (node (lf 3288719401) (lf 8855247889082935050268) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898083468) (lf 9371927876426256826426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 891820489163980868) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 963870386419851410) (lf 3375457) (lf 1062931983217033238) (lf 963870386419851410)) (node (lf 8120639529) (lf 6863008537417445982238) (lf 8120639529) (lf 8120639529)) (node (lf 51132995510293) (lf 747686057956655112) (lf 51132995510293) (lf 51132995510293)) (node (lf 131407143362735) (lf 639585921662042120) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 52231030431771) (lf 6715371526736136437776) (lf 1071947978161668134) (lf 52231030431771)) (node (lf 17114325151) (lf 9371864816135868874792) (lf 17114325151) (lf 17114325151)) (node (lf 12765570287955624935450) (lf 1157554856136638478) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 113643749955258445950943288) (lf 6051207673089068548108) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1207006484530069517) (lf 3416479) (lf 8707773007988211138574) (lf 1207006484530069517)) (node (lf 8560118009301034123428) (lf 7822320290746845429784) (lf 1062960570519355466) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 9298077846437966217268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105561) (lf 1044925284308811812) (lf 2105561) (lf 2105561))) (node (node (lf 46732801187861) (lf 3391797) (lf 693636813771980822) (lf 46732801187861)) (node (lf 11879653521) (lf 8855274910680699322396) (lf 11879653521) (lf 11879653521)) (node (lf 122609439695047) (lf 9298086866831360507980) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 1157555959406379078) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7969714099905612644488) (lf 3375473) (lf 84670180376602) (lf 7969714099905612644488)) (node (lf 67624193450011) (lf 7600959365160463040542) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426780905495) (lf 1157562552315494408) (lf 65426780905495) (lf 65426780905495)) (node (lf 111225898279994892218925104) (lf 9224047651573859532808) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8191210140627843104910) (lf 7527082309176361648144) (lf 9224281855247157641254) (lf 8191210140627843104910)) (node (lf 1548473) (lf 7600842279266732589100) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 1157516373631746068) (lf 1810525) (lf 1810525)) (node (lf 69827243499579) (lf 9076545758776975998988) (lf 69827243499579) (lf 69827243499579))))) (node (node (node (node (lf 13221601413) (lf 68727329366077) (lf 666610813532012558) (lf 13221601413)) (node (lf 99517145063557) (lf 9150548910053085855760) (lf 909835981346619442) (lf 99517145063557)) (node (lf 125908377215173) (lf 9150485875051465343020) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353181) (lf 88520752775190) (lf 16980353181) (lf 16980353181))) (node (node (lf 3154255887) (lf 3375385) (lf 693635709831168020) (lf 3154255887)) (node (lf 11879686309) (lf 7822131141761518780444) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1062940782329954342) (lf 16577847527) (lf 16577847527))) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 882787994900512790) (lf 6641530511650192507012)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 9372062999808240975958) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 1157560359734657128) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 837756402579759250) (lf 3416479) (lf 909817289648783396) (lf 837756402579759250)) (node (lf 12685107381) (lf 9372080983420424912926) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 1157552656979132428) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 7453367386077380771848) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1122313) (lf 69827243728991) (lf 693632415725469710) (lf 1122313)) (node (lf 127005875364007) (lf 7600770210677578252312) (lf 1108013059601662002) (lf 127005875364007)) (node (lf 1035945575865450695) (lf 8855337970971087274030) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967038159) (lf 1125988427595989014) (lf 14967038159) (lf 14967038159))) (node (node (lf 9346855575561) (lf 3408159) (lf 909808493555761172) (lf 9346855575561)) (node (lf 16040468655) (lf 8043555121041219354652) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 9372062982216054931510) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608430249) (lf 127554154201138) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615582834835) (lf 3359055) (lf 891795197376643094) (lf 100615582834835)) (node (lf 855785096552431766) (lf 8855220868584682405918) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698602709) (lf 137449759055994) (lf 14698602709) (lf 14698602709)) (node (lf 140203907735787) (lf 137449758998644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86322065875085) (lf 6641530507245635469328) (lf 1044925281288912932) (lf 86322065875085)) (node (lf 4228243487) (lf 8855256902879259574312) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 747686058359308302) (lf 16711885013) (lf 16711885013)) (node (lf 135805189939383) (lf 7305550241306580729868) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 110512261243017) (lf 1056893) (lf 909805195020877838) (lf 110512261243017)) (node (lf 101716168335525) (lf 7600869289869380583448) (lf 9224480030123436720196) (lf 101716168335525)) (node (lf 119310502125765) (lf 7600878312461798129716) (lf 119310502125765) (lf 119310502125765)) (node (lf 663585) (lf 88521021751322) (lf 663585) (lf 663585))) (node (node (lf 7674638256168252850312) (lf 3506473) (lf 9076843000750429503508) (lf 7674638256168252850312)) (node (lf 3288702993) (lf 7379517370382741323804) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330891) (lf 9371864833728054919240) (lf 61029271330891) (lf 61029271330891)) (node (lf 16040960235) (lf 1157554859760517188) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301641) (lf 3490145) (lf 9076870023447705403414) (lf 31337759301641)) (node (lf 12416639129) (lf 9150404802561591132190) (lf 12416639129) (lf 12416639129)) (node (lf 12544308438262711230484) (lf 891801246032773128) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8855513644349823500462) (lf 666607514997129224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86440483642843358226989070) (lf 6862963493724590800912) (lf 7453367402570055188518) (lf 86440483642843358226989070)) (node (lf 1056831) (lf 9371873823335123632168) (lf 1056831) (lf 1056831)) (node (lf 16846135515) (lf 141296774578190) (lf 16846135515) (lf 16846135515)) (node (lf 136905775456473) (lf 8707538819708075819020) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 112709673787525) (lf 3547567) (lf 9224281842053018107918) (lf 112709673787525)) (node (lf 8560118009301034107016) (lf 9371846792941266337816) (lf 9076870068527682142312) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 9298086853637220974644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9445732885817342951584) (lf 90170758955044) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 86321931657363) (lf 3359035) (lf 738672805616582678) (lf 86321931657363)) (node (lf 1378133375436881971) (lf 8043681221830785957916) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405532717199) (lf 9372062994310682837068) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639371844329504812) (lf 1157560357452955718) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1269787) (lf 3482023) (lf 9076680874462378754074) (lf 1269787)) (node (lf 11585104750433446281242) (lf 8043699237328807100446) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 103367511432038939215052822) (lf 666609719321985036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445818464107210014896) (lf 9076536749378697986056) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 270365) (lf 8855256889685120040976) (lf 1062940779310055462) (lf 270365)) (node (lf 1515697) (lf 7527082324569524437036) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 891801246838079508) (lf 6241869853) (lf 6241869853)) (node (lf 139105067032763) (lf 1044912086343630860) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 7231862348606289805445) (lf 114852675792886373586534460) (lf 5682272792713718054926) (lf 7231862348606289805445)) (node (lf 810742502202318980) (lf 5829873772398985314328) (lf 108859436351538) (lf 810742502202318980)) (node (lf 1026937276964864197) (lf 8855419034664868462636) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604059) (lf 1157533965952270358) (lf 8523604059) (lf 8523604059))) (node (node (lf 3154370575) (lf 3490073) (lf 6125057704176870785044) (lf 3154370575)) (node (lf 11611185293) (lf 9150296715071022415900) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 9371864823832450269238) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 91270270582822) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957683957892) (lf 3490121) (lf 1062931982679687190) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 8043537107742221467678) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436416017) (lf 9298276037806919712880) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368015970476) (lf 129753177555052) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 3539325) (lf 90167738515492) (lf 1286173)) (node (lf 12685058221) (lf 8855220874082240544808) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 141296640360460) (lf 5973401625) (lf 5973401625)) (node (lf 69827109511223) (lf 891787500795248648) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 22541666230281) (lf 115457138711704186634747998) (lf 738668411999256590) (lf 22541666230281)) (node (lf 126456052383911) (lf 6715371531134182948888) (lf 130849669234738) (lf 126456052383911)) (node (lf 126458200178887) (lf 7896134300734210031662) (lf 126458200178887) (lf 126458200178887)) (node (lf 14966972575) (lf 747686059164614682) (lf 14966972575) (lf 14966972575))) (node (node (lf 26939175837705) (lf 3522847) (lf 1107966880112853012) (lf 26939175837705)) (node (lf 12819226767) (lf 7379481341585722294300) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 8043699252721969889338) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 130852689133618) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782161559) (lf 3359063) (lf 8707773012386257649686) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7527082316872943042590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14631485652) (lf 1157503178686709768) (lf 14631485652) (lf 14631485652)) (node (lf 140203907735759) (lf 6124949611188743929864) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8117414157133615939724) (lf 6198817656675055681552) (lf 1107975676206415908) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 8043618178033072422952) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 1157532865903755278) (lf 16711884953) (lf 16711884953)) (node (lf 1117028512710705334) (lf 5682263784414951669772) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 900812294652502148) (lf 2105597) (lf 1125977980355887118) (lf 900812294652502148)) (node (lf 128104984289447) (lf 8855247886883911794712) (lf 1044943972986585158) (lf 128104984289447)) (node (lf 114912455614601) (lf 9371765743541136310324) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827025) (lf 1125988427864424474) (lf 1827025) (lf 1827025))) (node (node (lf 1220755) (lf 3506477) (lf 9224443974938138624020) (lf 1220755)) (node (lf 7583703057) (lf 8855256896282189807644) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 9371900862525073948744) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 1107993271278157892) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054144109948558278664) (lf 3309929) (lf 9224480004834669281302) (lf 84628054144109948558278664)) (node (lf 16711622837) (lf 7600896314765679738910) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 1157554855733985288) (lf 14832804037) (lf 14832804037)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572614550765582) (lf 8855211853688846254096) (lf 9076680881059448520742) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 9150566937645734903848) (lf 1056825) (lf 1056825)) (node (lf 16846151899) (lf 1157562552718147598) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302006923448) (lf 738667308058443788) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 95118293049477) (lf 3293453) (lf 9076861011850404134926) (lf 95118293049477)) (node (lf 12483674284) (lf 9372026936926361485336) (lf 1126029657402933356) (lf 12483674284)) (node (lf 1486237360290627659) (lf 9371900851529957670964) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15705358564) (lf 1125990077601628196) (lf 15705358564) (lf 15705358564))) (node (node (lf 117108525670547) (lf 3375425) (lf 738672810045767702) (lf 117108525670547)) (node (lf 64324987412501) (lf 8043708243428550230044) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491791) (lf 9371909873022863589454) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057873069) (lf 1157554860163170378) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50031738740763) (lf 3252619) (lf 1107970178648277018) (lf 50031738740763)) (node (lf 16845856923) (lf 8855364983772758523934) (lf 16845856923) (lf 16845856923)) (node (lf 135804250415303) (lf 725164211797442572) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 8707610875103090622472) (lf 974965) (lf 974965))) (node (node (lf 1319069) (lf 8043618164838932889616) (lf 9076870032243798425638) (lf 1319069)) (node (lf 2105521) (lf 8043591158634331406380) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 1157554856539291668) (lf 8389369933) (lf 8389369933)) (node (lf 1144052860663447738) (lf 1107962482066341900) (lf 1144052860663447738) (lf 1144052860663447738)))))) (node (node (node (node (node (lf 1196164) (lf 2072701) (lf 8707754992490189996044) (lf 1196164)) (node (lf 1315079681447624741) (lf 9150485859658302554128) (lf 909834881834975282) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 9371765739143089799212) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 1157560354097512468) (lf 16980353243) (lf 16980353243))) (node (node (lf 918820095555379332) (lf 3457297) (lf 9224480000436622770190) (lf 918820095555379332)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 9372026952319524274228) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676901) (lf 1157532867514368038) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 3522881) (lf 7305658333195195957270) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 9150566931048665137180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125265038) (lf 9372081009808703979598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 1157560357721391178) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102815008792731) (lf 3473785) (lf 7453232293481722200100) (lf 102815008792731)) (node (lf 4094124061) (lf 8043744273325080887326) (lf 4094124061) (lf 4094124061)) (node (lf 14967038103) (lf 88520081686540) (lf 14967038103) (lf 14967038103)) (node (lf 1007667) (lf 909801896485994504) (lf 1007667) (lf 1007667)))) (node (node (node (lf 188431) (lf 1153060609606910172) (lf 7305586271203111387150) (lf 188431)) (node (lf 1368103) (lf 7895909108658213191704) (lf 1071967769371164722) (lf 1368103)) (node (lf 1630279) (lf 7600869301964008489006) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 1157554856673509398) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198828687) (lf 3375389) (lf 747678905359712276) (lf 113811198828687)) (node (lf 130303739076749) (lf 6862945485923151052828) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 8855401025763917086774) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1125991177113255974) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47830836387863) (lf 3260747) (lf 7305793441184017317910) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 8043555122140730982430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448465) (lf 88519813898248) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574767) (lf 130852689182830) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51129237069837) (lf 3473791) (lf 891802893958037540) (lf 51129237069837)) (node (lf 16980091037) (lf 7527082322370501181480) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 725160913396727822) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672215) (lf 9076842994153359736840) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 92918464454789) (lf 140204578889967) (lf 7453232281387094294542) (lf 92918464454789)) (node (lf 57727112241161) (lf 7379472332187444281368) (lf 1126035154961088562) (lf 57727112241161)) (node (lf 57729796874309) (lf 9150548926545760272430) (lf 57729796874309) (lf 57729796874309)) (node (lf 1056863) (lf 891797397272313882) (lf 1056863) (lf 1056863))) (node (node (lf 82209907429036952849072140) (lf 3309861) (lf 7453376399873705295892) (lf 82209907429036952849072140)) (node (lf 131403384938639) (lf 7527082315773431414812) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 8855419042361449857082) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 141303753916466) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 963857191877664914) (lf 3490139) (lf 1044917584707518486) (lf 963857191877664914)) (node (lf 3825639449) (lf 8855247890182446678046) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 1157507576733286408) (lf 1744981) (lf 1744981)) (node (lf 131407411798191) (lf 639585917232857096) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 52228882915351) (lf 8043492064049366286352) (lf 909818389160411174) (lf 52228882915351)) (node (lf 17114325175) (lf 8043681228427855724584) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 1044923633766301710) (lf 52232909840411) (lf 52232909840411)) (node (lf 66528440393785) (lf 7453151215494289850380) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 42334217707533) (lf 3285391) (lf 7453376396575170412558) (lf 42334217707533)) (node (lf 128104447385737) (lf 9371765728147973521432) (lf 1126008766682005574) (lf 128104447385737)) (node (lf 114912455598217) (lf 7822338320538517733428) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 141298250432548) (lf 2105565) (lf 2105565))) (node (node (lf 29139004497941) (lf 3227955) (lf 693636809342795798) (lf 29139004497941)) (node (lf 11879686313) (lf 7822257242551085383708) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 9372062992111659581512) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925323) (lf 1157552660871446598) (lf 1925323) (lf 1925323))) (node (node (lf 101715094462613) (lf 3211631) (lf 891797393312727066) (lf 101715094462613)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 65426915254295) (lf 1107974028146950152) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225898279995991999184944) (lf 8707538817509052563464) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7010483411371519295630) (lf 8855220860888101011472) (lf 8707773021182350671910) (lf 7010483411371519295630)) (node (lf 1564849) (lf 9372062974519473537064) (lf 1564849) (lf 1564849)) (node (lf 16846119067) (lf 1157509776561881108) (lf 16846119067) (lf 16846119067)) (node (lf 69827377979451) (lf 8560036924712169029644) (lf 69827377979451) (lf 69827377979451))))) (node (node (node (node (lf 13221568645) (lf 68727732019293) (lf 9076842996352382992396) (lf 13221568645)) (node (lf 99517413531813) (lf 9150512881256066826256) (lf 107759924707378) (lf 99517413531813)) (node (lf 117111747322053) (lf 7896107278036934131756) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 1157515274254319638) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582788) (lf 3277077) (lf 7453160227091591118868) (lf 7527046286980976582788)) (node (lf 11068316686594672459788) (lf 7379409283991684235292) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128656686547147) (lf 9297996782744185028662) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577798375) (lf 1157536166049300518) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670533) (lf 3227973) (lf 747680009300525078) (lf 117108525670533)) (node (lf 101167217803412) (lf 9372080982320913285148) (lf 101167217803412) (lf 101167217803412)) (node (lf 5436465225) (lf 9372081013107238862932) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590605) (lf 1157555961688080488) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 120409073885339) (lf 3219847) (lf 9224119724561060380708) (lf 120409073885339)) (node (lf 4094009373) (lf 9298140884738121613342) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 891801246301208588) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867093) (lf 74774575726600) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 581655) (lf 1153060608667254972) (lf 9224047654872394416142) (lf 581655)) (node (lf 100617059377319) (lf 6715326495137909162008) (lf 1062977062656868402) (lf 100617059377319)) (node (lf 127007486189767) (lf 9150404811357684154414) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070927) (lf 141297311449110) (lf 14967070927) (lf 14967070927))) (node (node (lf 927837191354318991) (lf 3490077) (lf 9076545763175022510100) (lf 927837191354318991)) (node (lf 91277957943850287122137102) (lf 6641602571436743295004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871749) (lf 9150666024534118629430) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361843598065704) (lf 141300532297778) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 5838725143) (lf 3457357) (lf 9224254824853300346902) (lf 5838725143)) (node (lf 105015642742935) (lf 7379481342685233922078) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948553) (lf 141303082745889) (lf 16174948553) (lf 16174948553)) (node (lf 1648386740367253550) (lf 1157562559160598638) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 85837127663781805736280084) (lf 7379382255796850196496) (lf 909817292467552292) (lf 85837127663781805736280084)) (node (lf 8523341883) (lf 9297969753449839362088) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 725164211931660302) (lf 16711885015) (lf 16711885015)) (node (lf 140204310323415) (lf 1107960283043627016) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 92919001391241) (lf 9445881518900173848766) (lf 9224119712466432475150) (lf 92919001391241)) (node (lf 89464347826477860678582280) (lf 6715425574329711493144) (lf 9076843027138708570180) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 9372062977818008420398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729169) (lf 1157552657918656538) (lf 729169) (lf 729169))) (node (node (lf 114908697059465) (lf 3309863) (lf 909808496374530068) (lf 114908697059465)) (node (lf 3288719377) (lf 9150395794262824747036) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 9150666026733141884986) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 1157533969039278148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3408225) (lf 9076861016248450646038) (lf 1253401)) (node (lf 8120639513) (lf 7379517371482252951582) (lf 8120639513) (lf 8120639513)) (node (lf 64327672045589) (lf 88519813251080) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203773255855) (lf 9076437670186895654920) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 34636696838159) (lf 7379454313390888255504) (lf 91267250143270) (lf 34636696838159)) (node (lf 516157) (lf 7896134297435675148328) (lf 516157) (lf 516157)) (node (lf 12765696389844770185242) (lf 1071934785297694734) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 113643749955258445950812216) (lf 6124994649384040972300) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 8781559984283183562766) (lf 1207006484530167821)) (node (lf 8560081976655523119240) (lf 7896107267041817853976) (lf 1107996566927343690) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 9371864822732938641460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777825) (lf 1157552658589745188) (lf 1777825) (lf 1777825))) (node (node (lf 1243022086335823893) (lf 3424565) (lf 9076491721079005593622) (lf 1243022086335823893)) (node (lf 16174686377) (lf 9150422815860589019164) (lf 16174686377) (lf 16174686377)) (node (lf 131405532717255) (lf 9371900864724097204300) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 108862456627270) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7969822190145161576596) (lf 3408241) (lf 1107970178647736346) (lf 7969822190145161576596)) (node (lf 67623924949019) (lf 7822320294045380313118) (lf 67623924949019) (lf 67623924949019)) (node (lf 12618104422856315822150) (lf 725157614727577612) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 132507192107241) (lf 693629112761401352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140627843072142) (lf 7822230214356251344912) (lf 8707908129171172032550) (lf 8191210140627843072142)) (node (lf 1548465) (lf 6715425585324827770924) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 88520618557460) (lf 6241869909) (lf 6241869909)) (node (lf 140204713140459) (lf 882782497342373900) (lf 140204713140459) (lf 140204713140459))))) (node (node (node (node (lf 11074183301) (lf 114852675792889672658419772) (lf 7305577264003856629774) (lf 11074183301)) (node (lf 125905424130181) (lf 9372026932528314974224) (lf 1044943972181000242) (lf 125905424130181)) (node (lf 117111478853765) (lf 7600977387255553949740) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 882794047717539862) (lf 1826911) (lf 1826911))) (node (node (lf 25840603766799) (lf 3408153) (lf 7231817312605183361044) (lf 25840603766799)) (node (lf 11879686285) (lf 7895918118056491204636) (lf 11879686285) (lf 11879686285)) (node (lf 59928551710789) (lf 9371846809433940754486) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 1157554857747251238) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822122132367603810436) (lf 3408201) (lf 891795194289471510) (lf 7822122132367603810436)) (node (lf 31339772796951) (lf 7379454321087469649950) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583965261) (lf 9372081014206750490710) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 1126027460996972648) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 981871590655615122) (lf 3441021) (lf 1044925280483164196) (lf 981871590655615122)) (node (lf 12685107373) (lf 6641602578033813061672) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 1157554856002420748) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 9076680864566774104072) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1677860873) (lf 69827243663455) (lf 6125057700878335901710) (lf 1677860873)) (node (lf 100067236446375) (lf 7895918115857467949080) (lf 1126027458379579442) (lf 100067236446375)) (node (lf 117661570236615) (lf 9150485876150976970798) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587351) (lf 1157562553255018518) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854093) (lf 3440927) (lf 1044916484390141972) (lf 26939175854093)) (node (lf 12819226791) (lf 9297933718055750565916) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 9372080996614564446262) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803301) (lf 141302814277682) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 118207768879251) (lf 3457359) (lf 9076689879462610255894) (lf 118207768879251)) (node (lf 1107989974287311014) (lf 6715425577628246376478) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430150803) (lf 725156514947497992) (lf 14430150803) (lf 14430150803)) (node (lf 132507192090831) (lf 141304022384756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6936696433977169445004) (lf 6862891436130552741904) (lf 9076843009546522525732) (lf 6936696433977169445004)) (node (lf 8523341871) (lf 9150404808059149271080) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 1157516373229092878) (lf 14564368537) (lf 14564368537)) (node (lf 1144050661371723990) (lf 8559928838321111941132) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 756688309946753156) (lf 1056889) (lf 1062927584633176078) (lf 756688309946753156)) (node (lf 92919941079177) (lf 7822230218754297856024) (lf 8560199086184591867974) (lf 92919941079177)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 106390194915959185433296928) (lf 141297579884570) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7674638256168252833928) (lf 3522857) (lf 9224416953340374351892) (lf 7674638256168252833928)) (node (lf 7583703085) (lf 7527091322972686172188) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534031) (lf 8855365006862502707272) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846266603) (lf 1157555959272161348) (lf 16846266603) (lf 16846266603))) (node (node (lf 48929945346057) (lf 3514795) (lf 9224443976037650251798) (lf 48929945346057)) (node (lf 16711622839) (lf 9371765731446508404766) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400518164) (lf 1157533965012746248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372026984762365821102) (lf 7305577260705321746440) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86441664234464075638292494) (lf 7379472327789397770256) (lf 8560172046994641551398) (lf 86441664234464075638292494)) (node (lf 499769) (lf 8855401018067335692328) (lf 499769) (lf 499769)) (node (lf 14832853147) (lf 1107974028549603342) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315186392) (lf 675616917704327180) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 95118293082253) (lf 3358983) (lf 1044913186661007374) (lf 95118293082253)) (node (lf 12550791341) (lf 9371864807339775852568) (lf 1108013059601760360) (lf 12550791341)) (node (lf 8560262142083443753096) (lf 8043735278220454035508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892581) (lf 141298250973220) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190675) (lf 3506491) (lf 7305649325995941199894) (lf 99516071190675)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 9372081008709192351820) (lf 131406606491847) (lf 131406606491847)) (node (lf 1639378441399271468) (lf 1126008769299300422) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 32437673631771) (lf 3506545) (lf 891797396399898650) (lf 32437673631771)) (node (lf 12685107355) (lf 9371864810638310735902) (lf 12685107355) (lf 12685107355)) (node (lf 14564384967) (lf 1157506477490077708) (lf 14564384967) (lf 14564384967)) (node (lf 9445818464107209818288) (lf 747672308289945608) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 270361) (lf 9150404794865009737744) (lf 9076861025044543668262) (lf 270361)) (node (lf 1515681) (lf 7600869300864496861228) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 1157533965818052628) (lf 6241820749) (lf 6241820749)) (node (lf 140204578791643) (lf 1062926485121548300) (lf 140204578791643) (lf 140204578791643))))) (node (node (node (node (lf 122889) (lf 139105067180253) (lf 6051207674188580175886) (lf 122889)) (node (lf 1026919682631073957) (lf 6198808653873847435288) (lf 1107994367903711282) (lf 1026919682631073957)) (node (lf 954875284611965060) (lf 9150666019036560490540) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376087583) (lf 1157536164975558678) (lf 6376087583) (lf 6376087583))) (node (node (lf 43433863667727) (lf 3522841) (lf 738671706104954900) (lf 43433863667727)) (node (lf 15906218149) (lf 9297870667660967264284) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 7896134305132256542774) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 91268123099174) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957885309060) (lf 3539273) (lf 1071939182068645910) (lf 7822230220957885309060)) (node (lf 65424633258023) (lf 6420241643651337650206) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 9298226494919463764140) (lf 141303082811500) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944730714125) (lf 3359103) (lf 1107975676205875236) (lf 15944730714125)) (node (lf 12685058205) (lf 9150368779262130241576) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 1107974028415385612) (lf 5973385289) (lf 5973385289)) (node (lf 66528440148023) (lf 9076689871766028861448) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 40133852274697) (lf 115457138711704186634747966) (lf 9076536752677232869390) (lf 40133852274697)) (node (lf 126456052433063) (lf 7379454317788934766616) (lf 1108016358136594482) (lf 126456052433063)) (node (lf 1646665) (lf 8855364992568851546158) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 1157516374034399258) (lf 17114587295) (lf 17114587295))) (node (node (lf 44531361882121) (lf 3178789) (lf 1125981278890770452) (lf 44531361882121)) (node (lf 16040583343) (lf 8043564128240474112028) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 9371864826031473524794) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 141303216980018) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985488019) (lf 3424599) (lf 8781559988681230073878) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 7600869293167915466782) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119861130461330) (lf 725160912994074632) (lf 119861130461330) (lf 119861130461330)) (node (lf 140203907735727) (lf 630578717978099720) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8117414157133615890572) (lf 6641539514444890226704) (lf 1125990074984333348) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 8855274917277769089064) (lf 12819325087) (lf 12819325087)) (node (lf 9150562459341049888920) (lf 891801246435426318) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144050110474928310) (lf 6124985642184786214924) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 900812294652559497) (lf 2105593) (lf 7305793436785970806798) (lf 900812294652559497)) (node (lf 101716168335497) (lf 9150395792063801491480) (lf 9076843028238220197958) (lf 101716168335497)) (node (lf 128107668906183) (lf 8043618184630142189620) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105567) (lf 1157562553523453978) (lf 2105567) (lf 2105567))) (node (node (lf 10403111059) (lf 3522861) (lf 1107966880113393684) (lf 10403111059)) (node (lf 11879702701) (lf 9371765730346996776988) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 8855401035659521736776) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040943819) (lf 1157560357318737988) (lf 16040943819) (lf 16040943819))) (node (node (lf 84628054252200188107210772) (lf 3178861) (lf 747682203894595610) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 7822257243650597011486) (lf 12416524441) (lf 12416524441)) (node (lf 14832803989) (lf 1071945231127920648) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946281) (lf 675614714251886600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421577519247) (lf 9150359758868735950864) (lf 9224254833649393369126) (lf 87421577519247)) (node (lf 1056817) (lf 9150666016837537234984) (lf 1056817) (lf 1056817)) (node (lf 14967070875) (lf 725162013311025172) (lf 14967070875) (lf 14967070875)) (node (lf 1153058409375531192) (lf 9076536751577721241612) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 112710479093893) (lf 3326221) (lf 9224434964440348983310) (lf 112710479093893)) (node (lf 128655344124076) (lf 9372062965723380514840) (lf 1108016358136643694) (lf 128655344124076)) (node (lf 181424653697099) (lf 8855419039062914973748) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906709733) (lf 1157562554194542628) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3408193) (lf 9076536757075279380502) (lf 117110136283283)) (node (lf 33538661720085) (lf 8043735265026314502172) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297862) (lf 9150666037728258162766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 1071967772794011722) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1270046982769180699) (lf 3375481) (lf 1125984577426194458) (lf 1270046982769180699)) (node (lf 1126004373065261210) (lf 9150512888952648220702) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441649815) (lf 738678858970333196) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007733) (lf 747672312719130632) (lf 1007733) (lf 1007733))) (node (node (lf 1319065) (lf 7600959357463881646096) (lf 1107976775718043686) (lf 1319065)) (node (lf 2105505) (lf 8855247897879028072492) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 1157555956050935828) (lf 6241755165) (lf 6241755165)) (node (lf 1144052860663316666) (lf 1125976880844259340) (lf 1144052860663316666) (lf 1144052860663316666)))))) (node (node (node (node (node (lf 9463472261) (lf 68727732084845) (lf 891789699818504204) (lf 9463472261)) (node (lf 160531650773029) (lf 9371846788543219826704) (lf 1044942872669356082) (lf 160531650773029)) (node (lf 178125984563269) (lf 7379535393577343860780) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853149) (lf 725164212468531222) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828891648401540) (lf 3490065) (lf 6051207677487115059220) (lf 918828891648401540)) (node (lf 59926672416805) (lf 6641539521041959993372) (lf 59926672416805) (lf 59926672416805)) (node (lf 129207314800843) (lf 9372062981116543303732) (lf 129207314800843) (lf 129207314800843)) (node (lf 15369543845) (lf 891803996489564198) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 3547567) (lf 7453232285785140805654) (lf 117108257235077)) (node (lf 846777897163456660) (lf 9298140883638609985564) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8781650092016033906830) (lf 9371909876321398472788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091597) (lf 1157562556744679498) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120407194837147) (lf 3506553) (lf 8560036937906308562980) (lf 120407194837147)) (node (lf 8389107771) (lf 9150548917749667250206) (lf 8389107771) (lf 8389107771)) (node (lf 16577650887) (lf 141296639819788) (lf 16577650887) (lf 16577650887)) (node (lf 8389599349) (lf 1044909887320375304) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 319503) (lf 1153060609606910140) (lf 8707538820807587446798) (lf 319503)) (node (lf 30239724216359) (lf 8043483061248158040088) (lf 111058459639858) (lf 30239724216359)) (node (lf 47834058006599) (lf 7822230230848925761582) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 1071945232067444758) (lf 6375989279) (lf 6375989279))) (node (node (lf 95668115996815) (lf 3391773) (lf 7305658332095684329492) (lf 95668115996815)) (node (lf 8707709976289488437388) (lf 7379454319987958022172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 9150548930943806783542) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129453998121) (lf 1157562554328760358) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691192343) (lf 3293515) (lf 7453367393773962166294) (lf 3691192343)) (node (lf 101717107859607) (lf 6641611579735509680158) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 88520082333708) (lf 14027432137) (lf 14027432137)) (node (lf 62129856700463) (lf 141303217029230) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 51131384569877) (lf 3506559) (lf 9076689887159191650340) (lf 51131384569877)) (node (lf 4228341815) (lf 7600869298665473605672) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 1157506477624295438) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672183) (lf 1062924286635638792) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 110510650499205) (lf 140204578824383) (lf 8707610878401625505806) (lf 110510650499205)) (node (lf 57728185999397) (lf 7822194189957278826520) (lf 8560181070686570725444) (lf 57728185999397)) (node (lf 57730333745221) (lf 9371909855430677545006) (lf 57730333745221) (lf 57730333745221)) (node (lf 761945) (lf 1157533966220705818) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072136) (lf 3326245) (lf 8560181044298291658772) (lf 82209907429036952849072136)) (node (lf 8781505959783715618958) (lf 7600869292068403839004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 9150566947541339553850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 137449758998578) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 963870386017198226) (lf 3539291) (lf 9076843001849941131286) (lf 963870386017198226)) (node (lf 8120639541) (lf 9150395795362336374814) (lf 8120639541) (lf 8120639541)) (node (lf 48933972254741) (lf 725164211529007112) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452495) (lf 7305550239107557474312) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 34636696870927) (lf 8855148803294062952464) (lf 1044926379994791974) (lf 34636696870927)) (node (lf 12819226783) (lf 8855337967672552390696) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195803) (lf 1157552657113350158) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528306077753) (lf 9076464693983683182604) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 891790799330131982) (lf 42334217805837)) (node (lf 128105521160329) (lf 7379535382582227583000) (lf 1044946172009840714) (lf 128105521160329)) (node (lf 128107668906181) (lf 8043699249423435006004) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810593) (lf 891802896977936420) (lf 1810593) (lf 1810593))) (node (node (lf 46731190542357) (lf 3277107) (lf 7305604289999667413014) (lf 46731190542357)) (node (lf 11879686289) (lf 7896044218846057807900) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 9372081006510169096264) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1157554859894734918) (lf 1941613) (lf 1941613))) (node (node (lf 119307280507017) (lf 3285391) (lf 909811792090644506) (lf 119307280507017)) (node (lf 67624059232283) (lf 9297996769550045495326) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907527) (lf 1157560353292206088) (lf 65427317907527) (lf 65427317907527)) (node (lf 111225898279995991998988336) (lf 675614718681071624) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 8191075032088930599054) (lf 6715425569931664982032) (lf 909818391979180070) (lf 8191075032088930599054)) (node (lf 1564833) (lf 9372080988917983051816) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 1157515274120101908) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727731871803) (lf 8707610877302113878028) (lf 68727731871803) (lf 68727731871803))))) (node (node (node (node (lf 10000375941) (lf 68727732019261) (lf 1107962482066882572) (lf 10000375941)) (node (lf 95119098552453) (lf 9371873810140984098832) (lf 1107993268392067122) (lf 95119098552453)) (node (lf 125907840344261) (lf 8043681230626878980140) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353229) (lf 747686058896179222) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3293461) (lf 675621315750838292) (lf 1171471)) (node (lf 11068532865974057410572) (lf 7526983236581629083676) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128657491853515) (lf 9371783759039157452854) (lf 128657491853515) (lf 128657491853515)) (node (lf 15638257863) (lf 1044926383820439590) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 3293509) (lf 9076545764274534137878) (lf 117110136348821)) (node (lf 103366241058964) (lf 6641584558137745408030) (lf 103366241058964) (lf 103366241058964)) (node (lf 7583965263) (lf 9150666042126304673878) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590573) (lf 127554154299496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 102815008776339) (lf 3375485) (lf 882795691481907236) (lf 102815008776339)) (node (lf 8389107757) (lf 9371927861033094037534) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 1157533965281181708) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 1107960283043086344) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 581671) (lf 2089087) (lf 693632411296284686) (lf 581671)) (node (lf 127005338443943) (lf 6862900447727854010392) (lf 1071984262045827122) (lf 127005338443943)) (node (lf 127008023060679) (lf 8043618181331607306286) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 1107974029086474262) (lf 17114587355) (lf 17114587355))) (node (node (lf 113261375897743) (lf 3522845) (lf 882786895388885012) (lf 113261375897743)) (node (lf 11879702695) (lf 6862963500321660567580) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 9372026953419035902006) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 111061479538738) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 47832447049751) (lf 3490125) (lf 7453376400973216923670) (lf 47832447049751)) (node (lf 135802505322663) (lf 7600842271570151194654) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 17247928353) (lf 14027399313) (lf 14027399313)) (node (lf 1648379043718479918) (lf 135250735710324) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 85837127663781805736280076) (lf 7895891089861657165840) (lf 9076707901557701165092) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 738678859104550926) (lf 14564384921) (lf 14564384921)) (node (lf 140204310323383) (lf 9224479997138087886856) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 110511187435657) (lf 2105473) (lf 882783596854001678) (lf 110511187435657)) (node (lf 89464347826477860678565896) (lf 7379508360984463310872) (lf 1107993268392460356) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056857) (lf 1157554856941944858) (lf 1056857) (lf 1056857))) (node (node (lf 114910844559497) (lf 3424553) (lf 9076707892761608142868) (lf 114910844559497)) (node (lf 7583703087) (lf 9297969746852769595420) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 9372026955618059157562) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579047833768) (lf 1044942876494856260) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13745439023113) (lf 3440993) (lf 9224434968838395494422) (lf 13745439023113)) (node (lf 12416639157) (lf 7600878300367170224158) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 882794046778015752) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 9224011622776840503304) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 52228882882575) (lf 7600815242275805528080) (lf 1107976775717503014) (lf 52228882882575)) (node (lf 516153) (lf 8855364989270316662824) (lf 516153) (lf 516153)) (node (lf 104576584825608357357895706) (lf 1157555955648282638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445145505848) (lf 675616913275142156) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 86321394720901) (lf 3482023) (lf 909805197839646734) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 8043681219631762702360) (lf 1126010965705261130) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 7822347327737772490804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2105553) (lf 1157554857613033508) (lf 2105553) (lf 2105553))) (node (node (lf 1243039680132481045) (lf 3359031) (lf 9224065673668950442006) (lf 1243039680132481045)) (node (lf 16174686353) (lf 9297996768450533867548) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 9371927886321861476428) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792233005) (lf 141300532674630) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7969822190145161576584) (lf 3441009) (lf 1125984577425653786) (lf 7969822190145161576584)) (node (lf 94905178124558541550665754) (lf 8043681222930297585694) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12617996333166656798742) (lf 1157503178955145228) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 132506789224625) (lf 6125057697579801018376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1318945) (lf 8855247882485865283600) (lf 1044926380800540710) (lf 1318945)) (node (lf 1548449) (lf 6862999537914772619308) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 141297176690708) (lf 6241869901) (lf 6241869901)) (node (lf 140204713140443) (lf 891789696731332620) (lf 140204713140443) (lf 140204713140443))))) (node (node (node (node (lf 13221666949) (lf 114852675792889672658288700) (lf 666610817961197582) (lf 13221666949)) (node (lf 99517413499013) (lf 9372062961325334003728) (lf 1062958370958917682) (lf 99517413499013)) (node (lf 125907571875973) (lf 9371864818334892130348) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087639) (lf 1157532866440626198) (lf 6376087639) (lf 6376087639))) (node (node (lf 43432789811215) (lf 3424537) (lf 7453178241490100633620) (lf 43432789811215)) (node (lf 15906250925) (lf 8043492070646436053020) (lf 15906250925) (lf 15906250925)) (node (lf 42336231399437) (lf 8855355989767643299894) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 1157555957258895398) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309074) (lf 3424585) (lf 909809593067388950) (lf 7822230220957885309074)) (node (lf 34638307680279) (lf 7600815249972386922526) (lf 34638307680279) (lf 34638307680279)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368016167084) (lf 1157562558757945448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981886983952629915) (lf 3473789) (lf 1062939679261081636) (lf 981886983952629915)) (node (lf 12685107357) (lf 7379481348182792060968) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 1157555955514064908) (lf 5973401673) (lf 5973401673)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2751602697) (lf 69827243663423) (lf 738668407570071566) (lf 2751602697)) (node (lf 1035927981531660455) (lf 8043492068447412797464) (lf 1108015258624950322) (lf 1035927981531660455)) (node (lf 126457663258823) (lf 8043699246124900122670) (lf 126457663258823) (lf 126457663258823)) (node (lf 14967038111) (lf 738678859909857306) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898509) (lf 3473695) (lf 1071938082557018132) (lf 44531361898509)) (node (lf 11745419407) (lf 6715398554930970476572) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 8043681238323460374586) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 129753177489458) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 100615985504407) (lf 3391829) (lf 9224263832052555104278) (lf 100615985504407)) (node (lf 1107989974287310998) (lf 6862999530218191224862) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698586259) (lf 1157502079175065608) (lf 14698586259) (lf 14698586259)) (node (lf 132507192090799) (lf 1126035157578367094) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8117288054694580748428) (lf 7379400270195359711248) (lf 1062939679798427684) (lf 8117288054694580748428)) (node (lf 8523341855) (lf 9371765736944066543656) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 88520215904270) (lf 16711885001) (lf 16711885001)) (node (lf 1144050661371723958) (lf 8707502790911056789516) (lf 1144050661371723958) (lf 1144050661371723958)))) (node (node (node (lf 900803498022609028) (lf 1056881) (lf 78073110609934) (lf 900803498022609028)) (node (lf 128104447402149) (lf 7896017195049270280216) (lf 909835984165224518) (lf 128104447402149)) (node (lf 110514274869385) (lf 7896026217641687826484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827037) (lf 1107974029354909722) (lf 1827037) (lf 1827037))) (node (node (lf 10134659219) (lf 3391789) (lf 1071938082960162836) (lf 10134659219)) (node (lf 3288670225) (lf 7896026204447548293148) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 9150512912042392404040) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 107762944999492) (lf 15906726091) (lf 15906726091))) (node (node (lf 48932092846101) (lf 3539297) (lf 1107967979625021462) (lf 48932092846101)) (node (lf 12416622761) (lf 7379535385880762466334) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 1044923633363648520) (lf 14564368581) (lf 14564368581)) (node (lf 9372026984762097385646) (lf 9076464691784659927048) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86441664369572614550798358) (lf 7895981161854204739600) (lf 8707745999584586399782) (lf 86441664369572614550798358)) (node (lf 499761) (lf 9150548923247225389096) (lf 499761) (lf 499761)) (node (lf 138003542139083) (lf 1157560353694859278) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 9076473701182937939980) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 9076842997451894620174) (lf 112710479126669)) (node (lf 15772016813) (lf 7896134288639582126104) (lf 9224480049914646020200) (lf 15772016813)) (node (lf 1663051) (lf 8855392017465150701620) (lf 1663051) (lf 1663051)) (node (lf 1925349) (lf 1107975679092113444) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235091) (lf 3522875) (lf 7453223278585886048278) (lf 117108257235091)) (node (lf 29140480991253) (lf 8855355975473992138780) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609439662223) (lf 8855401038958056620110) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091627) (lf 1157562556476244038) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 50029859676187) (lf 3539313) (lf 9076707896060143026202) (lf 50029859676187)) (node (lf 16845873339) (lf 7896134291938117009438) (lf 16845873339) (lf 16845873339)) (node (lf 16577667287) (lf 725162012774154252) (lf 16577667287) (lf 16577667287)) (node (lf 9445818464106941382832) (lf 7231871349203642138632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 270353) (lf 9371765723749927010320) (lf 9224434977634488516646) (lf 270353)) (node (lf 2105529) (lf 7822230229749414133804) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 1044923634168954900) (lf 8389369941) (lf 8389369941)) (node (lf 140204578660539) (lf 1071933684510507020) (lf 140204578660539) (lf 140204578660539))))) (node (node (node (node (lf 188425) (lf 139105067180221) (lf 6124994650483552600078) (lf 188425)) (node (lf 1026915284316102788) (lf 6346382606463792283672) (lf 1126008766681628722) (lf 1026915284316102788)) (node (lf 1026932878649892996) (lf 9372026947921477763116) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376054863) (lf 1044923634303172630) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938927759) (lf 3244315) (lf 7305649324896429572116) (lf 96217938927759)) (node (lf 12684992653) (lf 9371657643955939688476) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 9150512902146787754038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 141298385190950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3162443) (lf 82471157121046) (lf 1237015)) (node (lf 65424633258007) (lf 6641602572536254922782) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448525) (lf 9372081028500401651824) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007367613317292) (lf 1157560360003092588) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 33537051025429) (lf 3383707) (lf 1125990074983792676) (lf 33537051025429)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1157560353560641548) (lf 8120901717) (lf 8120901717)) (node (lf 69826975031351) (lf 8560199052099731406856) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 40134926016521) (lf 115457138711704186634616894) (lf 747675606824828942) (lf 40134926016521)) (node (lf 1384489) (lf 7895963151853741735960) (lf 1126030756914511922) (lf 1384489)) (node (lf 57729259987013) (lf 9150512897748741242926) (lf 57729259987013) (lf 57729259987013)) (node (lf 778333) (lf 88521021210650) (lf 778333) (lf 778333))) (node (node (lf 44533509398537) (lf 3195173) (lf 7305793440084505690132) (lf 44533509398537)) (node (lf 16040452239) (lf 6715425576528734748700) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629901) (lf 8043708259921224646714) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803273) (lf 10805477426) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118208171532435) (lf 3539287) (lf 909809595886157846) (lf 118208171532435)) (node (lf 3825655849) (lf 7822230222052832739358) (lf 3825655849) (lf 3825655849)) (node (lf 14363033746) (lf 666607520298729480) (lf 14363033746) (lf 14363033746)) (node (lf 132507191861423) (lf 7305541231908302716936) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1302559) (lf 6715326490739862650896) (lf 9224480012531250675748) (lf 1302559)) (node (lf 17114325179) (lf 9150422822457658785832) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 1157533965415399438) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 666609714020384780) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155085) (lf 2105585) (lf 7453367389375915655182) (lf 1155085)) (node (lf 128105521160359) (lf 9297969744653746339864) (lf 1062958371496099910) (lf 128105521160359)) (node (lf 119310502125705) (lf 7527172400960118521908) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 747687708901818404) (lf 1826977) (lf 1826977))) (node (node (lf 1237139) (lf 3359023) (lf 9224480003735157653524) (lf 1237139)) (node (lf 11879702697) (lf 7379535384781250838556) (lf 11879702697) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 9150548940839411433544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958123) (lf 1157562556342026308) (lf 1958123) (lf 1958123))) (node (node (lf 84628054252200188107210760) (lf 3244397) (lf 7305658335394219212826) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 7896044219945569435678) (lf 16711622825) (lf 16711622825)) (node (lf 14295802005) (lf 1157555955245629448) (lf 14295802005) (lf 14295802005)) (node (lf 62129856946257) (lf 7305586267904576503816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606218076303) (lf 6715398548333900709904) (lf 7453376409769309945894) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 9298239969427482083368) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 1157507577538592788) (lf 138003676356811) (lf 138003676356811)) (node (lf 2056315) (lf 747674507313201164) (lf 2056315) (lf 2056315)))) (node (node (node (lf 112711552835717) (lf 3375377) (lf 9076870019049658892302) (lf 112711552835717)) (node (lf 15704899756) (lf 9372080980121890029592) (lf 1126035154961088628) (lf 15704899756)) (node (lf 181425459003467) (lf 9298140896832749518900) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638241477) (lf 91270270042150) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 3440961) (lf 9224110709665224228886) (lf 86321931657349)) (node (lf 64324987297813) (lf 9371900838335818137628) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191291231262545068174) (lf 9298239990318203011150) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 1157555959674814538) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1270064576834273307) (lf 3408249) (lf 9224480007033692536858) (lf 1270064576834273307)) (node (lf 1548349) (lf 9371873817837565493278) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 1157515273583230988) (lf 135804250415255) (lf 135804250415255)) (node (lf 958515) (lf 9076545756577952743432) (lf 958515) (lf 958515))) (node (node (lf 1319057) (lf 7822320286348798918672) (lf 1125991174495961126) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9150395803058917769260) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 88520619098132) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034554964132026) (lf 7305793435686459179020) (lf 9372081034554964132026) (lf 9372081034554964132026)))))) (node (node (node (node (node (lf 10000343173) (lf 68727732084829) (lf 9076689873965052117004) (lf 10000343173)) (node (lf 160532187643941) (lf 9371864802941729341456) (lf 1062957271447273522) (lf 160532187643941)) (node (lf 178126521434181) (lf 8043618180232095678508) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832804045) (lf 1157509776696098838) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453732493) (lf 3522833) (lf 675621311321653268) (lf 918828892453732493)) (node (lf 59927477723173) (lf 6715326497336932417564) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173398221003) (lf 9372080995515052818484) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1062977070777794724) (lf 1157533967026012198) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 117110136316053) (lf 3178821) (lf 8560036930209727168534) (lf 117110136316053)) (node (lf 103366442524836) (lf 9371927859933582409756) (lf 103366442524836) (lf 103366442524836)) (node (lf 1712209) (lf 9372026969911710318676) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1157554862176436328) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102814874558611) (lf 3539321) (lf 747687705881919524) (lf 102814874558611)) (node (lf 4094074909) (lf 8855419026968287068190) (lf 4094074909) (lf 4094074909)) (node (lf 14430036119) (lf 882794047046451212) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 1062924286098292744) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 581647) (lf 1153060609606779068) (lf 675618017215954958) (lf 581647)) (node (lf 3691323431) (lf 6198817661073102192664) (lf 1107996566926999602) (lf 3691323431)) (node (lf 1468220762757857351) (lf 7600878309163263246382) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1157555956185153558) (lf 8523603999) (lf 8523603999))) (node (node (lf 113260302041231) (lf 3440925) (lf 8560036929110215540756) (lf 113260302041231)) (node (lf 1433647) (lf 8043537106642709839900) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 9371909859828724056118) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 107762944606258) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47832447000599) (lf 3342667) (lf 882787998121885718) (lf 47832447000599)) (node (lf 135802102669479) (lf 6715398556030482104350) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948557) (lf 88520216551438) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 1157560360137310318) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 85835946946058649289785356) (lf 3539327) (lf 9224263839749136498724) (lf 85835946946058649289785356)) (node (lf 4228341807) (lf 7822230227550390878248) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 725162012908371982) (lf 14564384981) (lf 14564384981)) (node (lf 136905775440055) (lf 1071931485890396168) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 92919001325701) (lf 9445881521099733975230) (lf 747675611254013966) (lf 92919001325701)) (node (lf 57727112224777) (lf 7379481339386699038744) (lf 891820486144081988) (lf 57727112224777)) (node (lf 57729259970569) (lf 9150666020136072118318) (lf 57729259970569) (lf 57729259970569)) (node (lf 761937) (lf 909811795781828634) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849055752) (lf 3162407) (lf 891794097865015316) (lf 82209907429036952849055752)) (node (lf 3288719405) (lf 8043591149838238384156) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 9298140900131284402234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 141304022384690) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 963870386419859607) (lf 3318163) (lf 9224416954439885979670) (lf 963870386419859607)) (node (lf 3825541145) (lf 9297969747952281223198) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045637) (lf 738678858701897736) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773452463) (lf 8707502788712033533960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915343) (lf 6641584550441164013584) (lf 1062940778772709414) (lf 52228882915343)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 67626072629275) (lf 1062938032275816462) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528305946681) (lf 9224038646573628030988) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1207006483456327693) (lf 3350935) (lf 8560199055398266290190) (lf 1207006483456327693)) (node (lf 6789194545579406164104) (lf 8043618169236979400728) (lf 9076843030437243453514) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 8855355988668131672116) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777873) (lf 1157533966891794468) (lf 1777873) (lf 1777873))) (node (node (lf 46732801155093) (lf 3309875) (lf 8559982887014198624278) (lf 46732801155093)) (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 8855365009061525962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 1071965573770756166) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6789122479188201341064) (lf 3309935) (lf 1044919782925025306) (lf 6789122479188201341064)) (node (lf 67624193450035) (lf 9371783745845017919518) (lf 67624193450035) (lf 67624193450035)) (node (lf 65427317907479) (lf 1125988426656464904) (lf 65427317907479) (lf 65427317907479)) (node (lf 111225898279995991730552880) (lf 9076473698983914684424) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8191210140627843104918) (lf 7379508356586416799760) (lf 9076707902657212792870) (lf 8191210140627843104918)) (node (lf 2105535) (lf 6641611587432091074604) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 747686058761961492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523833403) (lf 747674511742386188) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 11074117765) (lf 68727329366109) (lf 9224479999337111142412) (lf 11074117765)) (node (lf 125905692598437) (lf 9371900831738748370960) (lf 1126007667169984562) (lf 125905692598437)) (node (lf 112713432342661) (lf 8855337969871575646252) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832738461) (lf 1157516373765963798) (lf 14832738461) (lf 14832738461))) (node (node (lf 2080514063) (lf 3326229) (lf 9076473705580984451092) (lf 2080514063)) (node (lf 90673421238059478307602444) (lf 7600770212876601507868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491869899) (lf 8855337975369133785142) (lf 128657491869899) (lf 128657491869899)) (node (lf 15638257831) (lf 1157552658723962918) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283269) (lf 3342661) (lf 9224119716864478986262) (lf 117110136283269)) (node (lf 846777897163456660) (lf 6715371534432717832222) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436465169) (lf 9372026971011221946454) (lf 5436465169) (lf 5436465169)) (node (lf 130307497500845) (lf 141302814376040) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120407194820755) (lf 3391869) (lf 891802890870865956) (lf 120407194820755)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 909815644810723340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305913909) (lf 1125974681821003784) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 9666409167489918418952) (lf 69827243729007) (lf 7305604285601620901902) (lf 9666409167489918418952)) (node (lf 127005875314855) (lf 7379409281792660979736) (lf 127551134302258) (lf 127005875314855)) (node (lf 127008023109831) (lf 7600959373956556062766) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 1157560354231730198) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187857) (lf 3359007) (lf 891794094777843732) (lf 1187857)) (node (lf 11879702671) (lf 7822194192156302082076) (lf 11879702671) (lf 11879702671)) (node (lf 130306960629963) (lf 9298276005921082507318) (lf 130306960629963) (lf 130306960629963)) (node (lf 132506789404841) (lf 141300800766002) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87421443301523) (lf 3539277) (lf 8560181045397803286550) (lf 87421443301523)) (node (lf 135801968320663) (lf 8043564129339985739806) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948497) (lf 10805583988) (lf 16174948497) (lf 16174948497)) (node (lf 1648386740299874350) (lf 141303753916532) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 85837127663781805736230924) (lf 5829873768000938803216) (lf 9224281854147646013476) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 7896026211044618059816) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 1157515273717448718) (lf 14564368585) (lf 14564368585)) (node (lf 140204310192311) (lf 639588116256112652) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 110512261177481) (lf 1056895) (lf 891790796242960398) (lf 110512261177481)) (node (lf 97318121824421) (lf 7527082313574408159256) (lf 1126007667170377796) (lf 97318121824421)) (node (lf 114912455614661) (lf 7527091336166825705524) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056849) (lf 1071945232335880218) (lf 1056849) (lf 1056849))) (node (node (lf 7674638256168252850316) (lf 3457321) (lf 1044916485195890708) (lf 7674638256168252850316)) (node (lf 3288703017) (lf 6863008536317934354460) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 9372080998813587701818) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 1157552660737228868) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 31337759301653) (lf 3473761) (lf 1071939182471790614) (lf 31337759301653)) (node (lf 12416639145) (lf 8043600158137004769310) (lf 12416639145) (lf 12416639145)) (node (lf 12544200349672429617172) (lf 1157532865501102088) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 9372026984762366017710) (lf 6124985639985762959368) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52231030431767) (lf 6641602564839673528336) (lf 1125991174495420454) (lf 52231030431767)) (node (lf 516145) (lf 9150512894450206359592) (lf 516145) (lf 516145)) (node (lf 14832853195) (lf 88520216444942) (lf 14832853195) (lf 14832853195)) (node (lf 113643749955257345633878072) (lf 7305586270103599759372) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 95117487743109) (lf 3514795) (lf 9076707889463073259534) (lf 95117487743109)) (node (lf 8560118009301034123400) (lf 9298059816646293913624) (lf 9224480033421971603530) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 8855364995867386429492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1712289) (lf 1157555957124677668) (lf 1712289) (lf 1712289))) (node (node (lf 1243039680132513813) (lf 3522871) (lf 6125057705276382412822) (lf 1243039680132513813)) (node (lf 32439284441139) (lf 9371783744745506291740) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 9372026965513663807564) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600868428) (lf 1107994370789785670) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 882790197145141274) (lf 7969822190145161560200)) (node (lf 11585104751533025091610) (lf 9150485867354883948574) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12618104422856315822102) (lf 725160913262510092) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9445818464107210014928) (lf 738665109035188232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 270367) (lf 7379517363785671557136) (lf 9076843010646034153510) (lf 270367)) (node (lf 2105533) (lf 7379508371979579588652) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 882794047583322132) (lf 8389369947) (lf 8389369947)) (node (lf 139105067163867) (lf 909804095509250060) (lf 139105067163867) (lf 139105067163867))))) (node (node (node (node (lf 13221798021) (lf 114852675792889672121417788) (lf 9076464695083194810382) (lf 13221798021)) (node (lf 125906229502117) (lf 9372080975723843518480) (lf 1071965570347876402) (lf 125906229502117)) (node (lf 117111747289221) (lf 8043708252224643252268) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087631) (lf 891801246972297238) (lf 6376087631) (lf 6376087631))) (node (node (lf 43433863553039) (lf 3473689) (lf 8707556838504631844884) (lf 43433863553039)) (node (lf 12684992677) (lf 8855148809891132719132) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 9150503894947532996662) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 91267250044961) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230218758660702340) (lf 3457353) (lf 1044917583901769750) (lf 7822230218758660702340)) (node (lf 65425170161715) (lf 7895963155152276619294) (lf 65425170161715) (lf 65425170161715)) (node (lf 7583965257) (lf 9372081016405773746266) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 1157555961956515948) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983818403986) (lf 3506557) (lf 1071946878650040356) (lf 981886983818403986)) (node (lf 16980091067) (lf 7600842277067709333544) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 88520082227212) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511255) (lf 8560181037701221892104) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4899086345) (lf 69826975227967) (lf 7305649321597894688782) (lf 4899086345)) (node (lf 126455515512999) (lf 6641584554839210524696) (lf 1126029657402867762) (lf 126455515512999)) (node (lf 126458200129735) (lf 9371864819434403758126) (lf 126458200129735) (lf 126458200129735)) (node (lf 17114587343) (lf 1157515274522755098) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854089) (lf 3490079) (lf 81371645493268) (lf 26939175854089)) (node (lf 16040452263) (lf 6862972507520915324956) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 8855337977568157040698) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899593) (lf 141303082745906) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118208171548823) (lf 3424597) (lf 8560199059796312801302) (lf 118208171548823)) (node (lf 1107986675685179542) (lf 7379508364282998194206) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14698602643) (lf 725157614459142152) (lf 14698602643) (lf 14698602643)) (node (lf 140203907735783) (lf 1157562559697469558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414157133615939732) (lf 8043483056850111528976) (lf 1071946879053185060) (lf 8117414157133615939732)) (node (lf 12819325111) (lf 7379535391378320605224) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 882794047180668942) (lf 14564270233) (lf 14564270233)) (node (lf 1144050661371592886) (lf 639588120685297676) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 900812294115631236) (lf 2105599) (lf 1107963581577969678) (lf 900812294115631236)) (node (lf 97318121824393) (lf 8043591147639215128600) (lf 9076707920249398837318) (lf 97318121824393)) (node (lf 128107132035271) (lf 9297978767246163886132) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827033) (lf 1157560354500165658) (lf 1827033) (lf 1827033))) (node (node (lf 10403094675) (lf 3457325) (lf 9076870022348193775636) (lf 10403094675)) (node (lf 7583703081) (lf 8043600157037493141532) (lf 7583703081) (lf 7583703081)) (node (lf 52232104501263) (lf 9371873840927309676616) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941739) (lf 141300398456900) (lf 1941739) (lf 1941739))) (node (node (lf 84626873552489231146975240) (lf 3211625) (lf 1125982378402938902) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 7527109338470707314718) (lf 12416622745) (lf 12416622745)) (node (lf 14564368533) (lf 1157552656710696968) (lf 14564368533) (lf 14564368533)) (node (lf 9372022478413690945710) (lf 6051207670890045292552) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86441664369572614550798350) (lf 8043555114444149587984) (lf 882796794214907942) (lf 86441664369572614550798350)) (node (lf 466993) (lf 9371909852132142661672) (lf 466993) (lf 466993)) (node (lf 14967070923) (lf 1125988427059118094) (lf 14967070923) (lf 14967070923)) (node (lf 1153058410315055288) (lf 6125057699778824273932) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 112711552868493) (lf 3178765) (lf 1062927585170522126) (lf 112711552868493)) (node (lf 15772115117) (lf 9371900836136794882072) (lf 1108015258625015916) (lf 15772115117)) (node (lf 50033081294923) (lf 9298113875234985246772) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925351) (lf 1157560355171254308) (lf 1925351) (lf 1925351))) (node (node (lf 99516339626131) (lf 3350935) (lf 8560027923010472411158) (lf 99516339626131)) (node (lf 64324987412517) (lf 9371864809538799108124) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532684431) (lf 9150548944137946316878) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 1044946175029739594) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 50031738724379) (lf 3211639) (lf 9076870025646728658970) (lf 50031738724379)) (node (lf 16845889723) (lf 8043708244528061857822) (lf 16845889723) (lf 16845889723)) (node (lf 14564384919) (lf 1157507577001721868) (lf 14564384919) (lf 14564384919)) (node (lf 9445818463007429755056) (lf 8560036922513145774088) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1319071) (lf 7379535378184181071888) (lf 1071947978564812838) (lf 1319071)) (node (lf 1450145) (lf 7896017206044386557996) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 1157552657516003348) (lf 6241820701) (lf 6241820701)) (node (lf 1144052860663447770) (lf 76973598982156) (lf 1144052860663447770) (lf 1144052860663447770))))) (node (node (node (node (lf 319497) (lf 139105067049149) (lf 675618012786769934) (lf 319497)) (node (lf 1026919682362613892) (lf 6862891440528599253016) (lf 1044946171204288562) (lf 1026919682362613892)) (node (lf 1026937276696404100) (lf 9372080991117006307372) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523604055) (lf 1157552657650221078) (lf 8523604055) (lf 8523604055))) (node (node (lf 113810124972175) (lf 3277083) (lf 738671710534139924) (lf 113810124972175)) (node (lf 15906349229) (lf 6641584557038233780252) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947084) (lf 9371873831031705026614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1107976778603741222) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3195211) (lf 1107967979624480790) (lf 2080579607)) (node (lf 65424633159703) (lf 6862963501421172195358) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448521) (lf 9372081032898448162936) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 1126029660020228204) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 3408255) (lf 882795694703280164) (lf 51129237069845)) (node (lf 12684992669) (lf 6715425583125804515368) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 1125988426924900364) (lf 5973385241) (lf 5973385241)) (node (lf 13798732086666477617206) (lf 909801899304763400) (lf 13798732086666477617206) (lf 13798732086666477617206)))) (node (node (node (lf 40134926082057) (lf 115457138711704186097745982) (lf 7231871352502177021966) (lf 40134926082057)) (node (lf 22542605918217) (lf 8855193843688383250456) (lf 135247850012722) (lf 22542605918217)) (node (lf 40136939708425) (lf 9298086850338686091310) (lf 40136939708425) (lf 40136939708425)) (node (lf 778329) (lf 882794047985975322) (lf 778329) (lf 778329))) (node (node (lf 82208726765350394861289480) (lf 3227941) (lf 9076680871163843870740) (lf 82208726765350394861289480)) (node (lf 105015105872015) (lf 6862999529118679597084) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 8043735281518988918842) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 17247928370) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782210711) (lf 3359067) (lf 9076707893861119770646) (lf 118209782210711)) (node (lf 3825655833) (lf 7896017198347805163550) (lf 3825655833) (lf 3825655833)) (node (lf 14631469202) (lf 1157506477221642248) (lf 14631469202) (lf 14631469202)) (node (lf 140203773485263) (lf 5534662808028219293704) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 17044242358287) (lf 6862900443329807499280) (lf 882796790993535014) (lf 17044242358287)) (node (lf 12819292335) (lf 7600959370658021179432) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 909815644944941070) (lf 67626206978075) (lf 67626206978075)) (node (lf 66528440393833) (lf 7231790286609372577804) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 882783600075374606) (lf 24740957921293)) (node (lf 128104447402121) (lf 7379517368183718068248) (lf 1071965570750857286) (lf 128104447402121)) (node (lf 128106595147913) (lf 9371846808334429126708) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810649) (lf 1157516374705487908) (lf 1810649) (lf 1810649))) (node (node (lf 1269907) (lf 3162419) (lf 6051225692985136201750) (lf 1269907)) (node (lf 11879702673) (lf 7527109337371195686940) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 9298239987019668127816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 909835987185123398) (lf 16846250187) (lf 16846250187))) (node (node (lf 84628054252200188107194376) (lf 3309933) (lf 747682208323780634) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 8043618172535514284062) (lf 16711622809) (lf 16711622809)) (node (lf 990910679573102740) (lf 88519813791752) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 62129856946225) (lf 7453160220494521352200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 105014031999119) (lf 7379481334988652527632) (lf 8707755006783841157158) (lf 105014031999119)) (node (lf 1564861) (lf 9372026945722454507560) (lf 1564861) (lf 1564861)) (node (lf 16846119115) (lf 725164212334313492) (lf 16846119115) (lf 16846119115)) (node (lf 8523849851) (lf 7231871351402665394188) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 112711552966797) (lf 3408145) (lf 1107963581578510350) (lf 112711552966797)) (node (lf 15704998060) (lf 6198817663272125448220) (lf 15704998060) (lf 15704998060)) (node (lf 181425459019851) (lf 9150666023434607001652) (lf 181425459019851) (lf 181425459019851)) (node (lf 15638241445) (lf 141298384650278) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 3473729) (lf 747680004871340054) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 8043744272225569259548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781587041621250719886) (lf 9372026966613175435342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130307900154029) (lf 141300801110090) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1270064576834289691) (lf 3424633) (lf 747687701452734500) (lf 1270064576834289691)) (node (lf 4094124085) (lf 8043735266125826129950) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 747686058225090572) (lf 14967038151) (lf 14967038151)) (node (lf 1007735) (lf 882780298319118344) (lf 1007735) (lf 1007735))) (node (node (lf 1351717) (lf 7896107262643771342864) (lf 9224480013630762303526) (lf 1351717)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 141297177231380) (lf 14832853205) (lf 14832853205)) (node (lf 1135045110511911098) (lf 9076680866765797359628) (lf 1135045110511911098) (lf 1135045110511911098)))))))
set_option maxRecDepth 524288 in
private def p43074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30dc3f28273197530d63f187e1197209cc61a538b90ae18dc33853898d7e1f6a9c3c5f10c2a4d12559d387070a0e045595387955a0e34576538590a6165c30a8652875b165c4298341075a1e6c9c1c3dd0f9a4d1c47e536b8a4a4daa9a2d345035d4e061f3865b03d11c2e3858678a6ff19f4210537d821a0c229bdc84f0bd61fa49bbc65326ee20f29bcc65325d64dde4cd8948a6eb4d4c0db537391d20c0a992c85b2649061e0c38002a6e30efc9a4536f8d0a087a9b6c67f043d4dae205846aa6d3082c18253518a3e18ac9b193510ce212042d78420a6cf102c30384c0a6cb1ac435d86788eef21743bb53638bfe1804210536191f60f729afc75b0e594d4628f93510ce14d7606b8002a6b712042625359a6b2025c04a8b2aa6b32da40498c2ea6af16b42d9853ca65f4cbc1ee5355841609c29a9c0df00054d4622884fca69f037c0cb534d8b2e4d129a5c87112a94d261158330a68f21ac4bf53458ca622944c8894aa6874c4c0d3428b87ba0a2c47d93419322235299fc26704e21a3c11d533d8ca6153c4a5933b932224d24a8c86f12a2194a99cc0f900054cde1c69332a66b102c2af53338bf21bb414784a111b224b64a9892ca6630f74975932f91f2266e4ce899aa65b2644474532b876e0ee4985489d92f22272994c67d083d4c9e34d8678a64b1b0c3ed4d7d85c60e641058d7b9afa35ec1fe4e7b8dbe12fa73cce791cf60ff2991c1fb260a19a41fe5321835e0c0c453898111d54c7e3708678a637082c98d531d8cf619e298dc399060d4c66184822082cf07ec0b341e383ee078a98bc40b08e54c563698678a62722ac1ee886f12014c466f38de907f9289e0fb81fb144d2116422874ea61f1b6497e530d8ffe2164306882aa6171a6c11d53098ef246aa983c1fb0b6e05b2982c1fb02d94c0e34d8438a60307dc1dd81e2a5ff1b6497c52fd8d2619e2974c38f25d14bee36e92f98d2219e297bc6850cf14bd6371848ea5e7210c34887baa5e31b6433c52ef8d2e10e2976c47709392106427862310814bae4278840a5d321442fe83dd035e23ec973c99111494b9642a876725c70f744b7897111fd4b864c8896aa5bf194c49f899d12914b7614c80809313267449c4931933a24c24adc98912b54b6e06e81e6a5b319b4331800300164b5e00284c89b0b0fe41f7801700220a925ddc66d07f60fe403b80ce976f217442d8bbd176e1a845dd4d0d90ba216c686486790ce243a101c20304464b5c6c28e370406088c96bc69111c54b560058002a5a7217442d86a50d4e32aa686c6a50d4e3432490c9791241080e42c88570dc2080c3fb52d190ce2312950c85d10b24a82967c011095a1082964c85d10b24b22444c989111105f60cd817ca59b018c6c952c985361c52960c4530d894ad606a8002a54312ac38942038446080c47192a11c6f1df471b52a18446238c6c24e638022000a471c85b10ae0fd41f387b30f6a162419842038dc221642ef85bd10ba19cc95082031d5e238c75b87130e2a1244141829b08fa398c48e8ebf10be22ec10282410ef23acc3458ec291c7238c95a8ebf25821de476152c38a6a000a960ce631d5e088c42e866d0cb60fe41fa86970d1613ec7558eb304d213343ad82411799238e4718d859d861de475f4ce7833603ba471ceaf1b0a125c37286630cda131442e865b0d2e1a2c27d8eab1d6613343ad8ce684074b2437085df10b2215c3fc82230b7a4a8410188e3256a0fd41f392c106664b1437286630cda13141f783fb03721df47298eff1b3237fc24b819b15a54b0637085df10b2215c3fc85bd2542080c11188e3258200a496152cb81ce37fa960c3f507ce0cc43d880dd258214f2964c31106360c6496192c78efa3cba961c85b10ae1edc2c492c2a58b036495c52c38efa38aa960d2bb00054afe3bc8dd0a57b19cc42e885b0cda19a4346846b0d9d4aee33486630026005c2af52b98026000a95bc3191c5d4ad633983f507de003c14c822106124ab606c800291c71df44718e378f023cba471ceff04462174336865b07f20fd434b868b09f63bb413492ad1e1e13343ad8bcc8407080c3be8efe90c7237c430c9891175080e339836310ba216410184911c6d080e339885d10b211f448e89211246217c43088631176238c44f82031c6f1c4c3be8f1a840719cc42e88590cda198c1fd83f507de080c06c92b501b219b433184c51bc700340014203844619b433183fb07f20fbc1f381b71bc6131425f8df90022080c13e8081058a032400f8d5884070a0c14c8e6d05ea080c11382f09bc7217442c871505060a6c15092b71c6e378c17a8208a56f05f495b877d1bfd4ade0cd877d1b3121de4c48876a56b1c5414d82a1060e06e426080150aba0462950d2a11d7523964b288e4a5671e7462552b18f363402957d2a7080924964a38924a55b39cc1208f0ea55711f4954c409254f2474952c989120d4a8e42d88570b0a1eca950c77d1e494a7e06480a8a53b1de418f8e2aa5274a4c7924c3f987e3bb294dc289092e4a660cd806aa52f124c204529593162442949c7791e4d30fe3bc8ef09847216c42c8c23187a1e3461f52918b0e1502947c029005a3862464c98b11914a3642e8857056e1d3a945c43d1da54a2634c87b4a50f145c16b86a50ecd4a161fc83f5250708ac13452818cda19a493fc42908d1) (ReplayFast.packedGroup 6 0x1d8e328885710b632c442e8cad10b232cc4268d591e0e117c23393bd0ec625b4435897f277e4eec650878b0b3a1f3a9ddc85710b632c43288d59277e3c1c22f846710ba32b49de876312da21ac4668ee5277616945318051176a00b412553bf86920d2c5da805114c54eee3288d591e0e117c233885710ba32b49de876312da21ac4bf88951a56216c65888591966213433486630f9e1f343c693bb0abe31640ae810714c51d8e328885710ba32b4426866d0cc6196c3b487630a26143428d871f1932327c4fa84c90192140a9dec2d705b22ed402789f4a77704743c9865110ae19a432d8f0708be3b942c78569194d4ee6328885710ba32b442c8cb3081632643738d5908ce3c1a9dbc6690cc64ea6070855e8eab146c063465190ae216c658885919660fd41f793a90ca21a0c33d87551e1d4ed616c851b0ed14e8e1c48818a6772b6c03f81baa57b0e3c2fe87cf10323a0e4be88c59322263a328c85d10b21b5c389871527521b9442b885b196232b4659884d0cc60fec1f788c5176a0d2416b865101c23a0c95e87cf12fa25fc434886b131e25b43b486470a3620644fa838f00ee4e8a95ec65101c2217442c86d70e26215c42d8cb10cd2198c2ce85a119424cd46494e8390b2215c42d8cb10f0a32ca328c85710b632c44628bb50692217442c86d70e261c549d48cb3109a19a41fd83f52676328474193b5276e1f3c3c68c590ca24af49d989f50072298c083816ea76719b41fd83f927654af642e885b1a7e355c2ae92bd0d8d194642b885d195a0b5c42d8cb106924ea4372884d0062093446688cf10d621b44b688970ed2194428b851b02be324c4fa804d14c54ede426885910ae32cc42d8cb1275223145da834926763a0c650885d195a0b5c36b87130dca19b4334864b0b2e16843b48ca7192625b4205886b0cf22334216824d006211aa9dac85710ba32b416b885b19620d2442c86d70e261c549d486e5109a19b41fd83f912fe260c435886d12da233c3b4824d0a3600c44fa93b380ee034a99dc78b0b3a17d43e78551267625f2741c8c510ba216436b871309221c5414193a910ae216c6588cb319423a0c6fb855d1e1e3b3c3c6938fa7661022741c8571942216c658849110b232cc42e86c70d1e1a2c367843b08163a0c3c6938e9d07100c7418d951dae1dec76e440388064ece48793b1a5a208229d7c8c3275b251c48648c590ae4eb442e88590dae1c541fa93af2755219e462886708114e3e74e8f2f1b2a4e3a9d7c85710b632c464985a110ba216436b87130e2a4ea43728cb3109a1e341c483450f9e25f4434898f103217f456d807f19194eb636b93ad0d6219e29d6c8570dae217442c87152752216c6588cb307ea3c3c3c693aba63631629d4c85710ba32b442d8cb10d42324c3518bb50d3e1b5c336866907f20fd49d593a904de4c9c23853a990ae216c65888591966217465686a3176a0fd436b93ab0e2a4c6c62c878d1d7e1a8464980492592215c42d8cb110b232cc62c878d27514eae42b885d195a216c65886a119261a8c5da869f10b232cc336866907ea0fbc340868308e60c1c0248c590f1a3afc9d4ce7305ea4ab46ff53a790b2215c659885b196232843c58c8ca74b21c444d53a383762b6a9d0c04900054e7e70187bf1bed4e761f783f506114e6e1fa83ef060d4e6664f862516a54e562fe81aea7271e3473993991bfd4e3e3bf8f328eab1e341838c588ea71d5433b8752991b215c33183fb07ea0fbc646938f00064e4c6ff81bb272a2b6a9c9ceed10ae19b43348007002a358476b846b087e324a9c7cd9910ae34b456d93931ca6066c06c8dfe9a5b198c1fd83ef271d32366cc88570cc60fec1f78d2d191a2b6c9c7c1bb01ae06e2646c8570cb60fec1f3938f191a4e4c729819b02e637fc5a980d503cd4e4e42b866907f60fd41f780db01ae0c240b58dff18b2038c531538f90ae196c1fd83e701be394c0cd8dff01aa4e4471581e71d3a2d4c34d81bf04760ad46e84d2d800634b47298d9910ae198c1f783fb03722b6c0cd8dff0cda0fe4003801501a64e4c4fa80611932130427680a9056a4e3a696c8570cc60fec1fa83ef1a5a37fc0dd8adb00064e569ca8e73061e31649ccc2f51d7d4e5642b866907f60fd495d8009194205bc0728a629a5b05c442b885d195a21646598d2d109a0fe41f780e1272a2b6c2fe838f035622ac437899710321b943748c03272f4ae4152539590ae06c400180fd14c6366442b866d07f60fe41fa800700263584069939313ea00e45da8267056a4cfa9c9cdd110ae19b41fd83f91ac2034405889f4a7230fbc1f3820306f54e3e42b86690cc60fec1fa83ef271e002400992bb001e05bc6ff81bb1942298c0728adaa71f3a7475f885707f20fd41f78e73060e316417a8dff000e3584133823f17694e3634984389df3000433183fb07de14fc0c9806d021606ea6cac85910ae1fdc2f18202986b161c21c48bb91763caa483c2fd041122ee3c18eba90bf217442c88571df21b5c61b87190ce630d4340868305060a843a685bd1da63c947378d951dfa125445d885f123a11f245dc8bb120e08243c884089df3217442b8ef91e2e1b743a687530d260af477284cf1b9130de42e88590dae1c4a61ac85d10b2215c33986750e9a1fdc77e8f171e561c6434082a11da6365424a8c3519da)) (q (ReplayFast.packedGroup 6 0x27d416c875510fe2204441886910d621b4452889511fe253c0e7815c976b1d8c42b885b196221646598b530f1a31640808a630696217465684d119261a842d085170ca219b433183f907de132415283ff03fe082c2268bb512360b5c1268c8d90e2234a5a9c85710b632c40808a630696217465684d119261a842d085170ca22164659884d0cda198c78d87cf0dce260c64c886d122e1d8c2268b5307fe13223b1c8570202298c2688c93006200ec9d989f48203159c42b885d195a216c65884d119261a842d0865110b232cc42683f907de32346508d2b01c2041c0808c5915b60e241a287cf0ec625f4152886903fe4dca695c651191a159c334866307f60fd42af816b1b0a329e06e80029943159c42b885b1962216465983f507de1e3462c8107061132362b3885710ba32b442d8cb109a2324c350865110b232cc334866307f60fd41f78c030dd23c1c78d878d18b2041c2af830f02de19f4005826304392d4e02e885710ba32b442d8cb109a2324c35085a10a2e21341a587cf12fe21ac3b181f311022b6c03989f505b2031a3b1c05d10ae2174656885b1962134464986a10b422164659884d257a1d8c37389f500ee32622b3c85710ba32b442d8cb109a2324c3508859196632843c5856716a600446464b53a6523c3a2b3c85910ae32cc42d8cb119421e2c42e8cad09a2324c35086510cda198c1fa85671932132402e8f1b0dd2300c03b807f13ea2b6c5a98349068a4eac5da45678dce100476844d18ca2215c42d8cb110ba32b442c8cb30ace326437384d119421e2c78d44d18cda13440188669194e11c434f933b08260ffc42b885d195a159c64c851310b232cc37385f910b632c442683f507de4eec02e84a1125224ac434886d12d626543b483d505a60b5c40c8c03176a1e3462c8e6301f64da2653d33b08260ffc328885710ba32b442c8cb30ace32643738d2b0a2617e4268803110b632c442683f907ea114c78386a3176a09c4137869b04764eec02e84a1194e24a4434894b0ca64e6414c8084a733215c33683fb07f20344050809d27314eee42b856719321344018866d07f60fe406993bb13e94cee42b885d195a2164659856719321b9c26880310ca219b41fd83f9277e4cec0698d9313ea01849dd810b15b54cee99d93bf89a200c4334866d08d6215c42e8cad10b232cc2b38c990dce19441fd83f51bf205bc531814d1c4603742c38144a677003426880310cd219b4239869f10ae217465688591966159c64c86e710b632c4001933b01f61e3462c45678ca219b433486630ace102c264855f250303646f1456790ae2174656885b1962159c5da86a306921344018865110b232cc426866d0cd2198c1fd83f519421e2c2ce85f50f9e25f4434893525021ba460193b313ea00e4531816f260a038406a855307fe13249dec07d00054a0642c88571966216c6588ca10f16194478d45678ca2159c9408f1aa74f036c001533b90ae216c6588859196621340068ca7000603ec07c8c5915b60d1495e52818ca2215c42d8cb110b232cc33686690cc61e2c3c68ca118b2102c2af84c9001a3c722b3c4d10062194442b885b196221746568859196619b433486630dd24f0c60193b313ea159c264847300ba01f403f869f15b62d4c6508ca70ec61e342af8c591e3b03ec0014ca789a200c442b885b196219a41fd83f50b4a298c0b78c9f81ea000a3b1c85910ae32cc1c785fd10ba32b428d82d903ea216c658884d07f61d8a5a9c85910ae32cc1c785fd10ba32b428d82d903ea216c658884d07f61e2c2ce87638f9e25f44bf886910d62294440894d035a030c3298171038e02349c08b528acf215c42e8cad10b232cc3748c0327861344018885b19622134334866307f60fd41f783ff081632843c5859d0bea159c34f87cf12fa21a449a855301c205bc53180e52675159e42c88571966102c650885b19621e2c42e8cad09a200c4336866907f20fd4238826f0d3608ec787875b056e3c92268c65110ae216c658885d195a216465983f907ea1d8c34f86a3176a13446ac82710dd2300c1058c590f1a3582268c85710ba32b442d8cb10ec61a8c5da869f0ca22164659884d277a4efc028804f0092298c4fa81f30b4a146c9d38c990bf21b9c9dd805d018e21fc4408883110a21a4435886d10de24a444a894f12e6128424f815d0ca61d941ff84d1193e4a0465387b70ace3c729ddc85710ba32b442c8cb30dce19446c9806115b64ee66968002a74f215c42e8cad10b632c43b186a3176a013c4fa805114c601249df93bd0ca219b433193b90992102c9d353b990ae2174656851b10b632c42d281f30cc60fec1f7805d018e21fc440888310d221ac43688a5112a23fc4a7815f02ba03840e7937515b5073e08e885910ae32cc426865b07f60f9c2fe838f0ca606b41ee81cf02e2079c5a947638ca2215c42e8cad10b232cc33686630ec61ba43738c0319324f0c9dd93b90992017403b807f13ea2b6c0fa82d90bfa0e3c3aa887f10d222949dbd3b7035d4f0e42b885b196219a41fd83f506960d149df8a6318b24f060b7930502064ad29ddc85710b632c4650885919661e2c6b0885710b632c4650859d10b232cc3c5884d0f9e25fc435888110ba32b43b186e719321ba460186510cda198c9de87550992119c787475580ba01dc4fa81f50ea9) (q (ReplayFast.packedGroup 6 0x216c678885919e62174677884d0cc60fec1fa83e7009e0144503808314e607d416c851b018e16941a5887d110221d443588f1112a25fc0af815d0f96038408e8793036e05c40c38189060a0cd465d8ced18d601fc1c282ef0fca0dc217fc1b1042e215c42d8cf110b233cc42e8cef07f20fd460a86e91e0e1a843518cd1179209c40278049140e298c57b8085277106c610b885710b633c442c8cf310ba33bc201800f03622f2435182ff182a0874374867f1e0d235675087c98f0239fa1b3c0fb06110bfe14c84028363100c02e81ff10ae216c678885919e62174677884d036233442d085170d420b4c60a820b041e31ac3c68389068a1f3c4be886911d20bfc7878cad0d890b4e16986e9071a0a3c3b492e111a906c6201805d03fe215c42c8cf310ba33bc0d88031009e281c0fa82d90a36031c43f886911aa0d9c635820b182a1ba41c6828e86cf215c0d8805114e6013c503885b19e22164679878d06cd06c6201800f10ae216c678885919e60fd41f781b10f1a1e2c6358ceb04164df404441b18806003c02e81ff10b6215c678885919e619a41fd83f50362281c3e48af7011217f41c7820b18d60d1462c80e101c64cea62cc1f126411f26201821710ae2164679885d19de01cc9b941b1842e215c42c8cf310ba33bc0d8820b26e506c642e885719de146c16c81f5080601740ff885b19e22164679884d0cd20fec1fa8c6b07120d141b38a7302de038418188e911d621a4435887f11f6229c06183dd03624e5457b41b1811a215c1fd81b127022dcc0e28e5286cf216c42b8cf1068a2164679838910ba33bc16c81f50806003c0ff884d0cc60fec1fa83ef07ce16943e480e101c62bdc0db8d2b10d223a44c782ff06ce0f7447e886b12fe1f2c3c98187000632ec06d82ef066a01fa1b3c85710b233cc4268c5916e6060c0c28cbb19da0d9c2f7881498b3215c1d48c589a57216c42b8cf1068a2164679838910ba33bc16c81f5109a23ec1ee8187000632ec0c083a916e51f2642d885719e216941a2885919e60e2442e8cef0a360b640fa840300ba07fc426865b07f60f9c18188e910d221fc44988fb0186056c1ee808d023a072c0f58b72880707fc10b885b10ae33c442c8cf310ba33bc33686690cc60fec1fc83f507de100c34f86a10d4633445e487c9140e34ac0fa938f041631ac1c4939903762bdc996847104de05bc34d8a73251a038c6fd875b1bf14cb61a2803100a229cc2d280e302be0c0c9968892a733216c42b8cf1068a2164679838910ba33bc3518bc90d42334410b80e1060623a44348893273200c40288a730b4a057a9ccc69f0cda19a41fc83f508e209bc34d8f1b0eb63c94946c6dd25194e3e695885710ba33bc10b885919e64dce60a86e91e3534ae42b885b19e2217467784030d4233443518bc90f92281c10b885919e6198c1fd83ef0f1a1e2c6358ceb0416084460a8a6315ee04340dd47c98cda0fec1fc804f01a5100e10b885b10ae33c442c8cf310ba33bc33183fb07de1f246358403041634ac60a8af70dd206ec78d810d0f1633aa201c85710b633c442c8cf30f0a100c42e867f10b61b1c6568ebea67705bc5394f2f93061f3a695c8570f9231ac201821710b233cc42e8cef0cda0fec1fc820b0422098c60a80d314c6281a658c67f10ba216c34782550d8d1f2642b885919e6216c678834507121e340ff884d19620bfc47488eb10d221ac4be89930f9e1f24322877f102932c6201885b10ae33c442c8cf30f1a217433f8cad0d8e09543c088e31e5d32b61fa83e70d1e1a2c74e8f2f0666328618d807e8807215c42c8cf310b633c43c28f0e842f32b4179885910ba1c64141885710b633c46798cef0cda19a410b878b194230dc339867b0d0232c43df86a119a211a49518edb080639da658ce6b271e3b3a650c85910ba0a6c38c4217995a216442e871910ae216c6788cef1942082c10b8bc90e261a8c33b86c71e1d32b642c885d0e32215c42d8cf119e633bc635878d0536328642c885d0e320a0c7398c370cf61a047878ed70d421a8c64cc40519274ebc1024c59830e32ea601c85b10ae33c442c8cf307ea0fbc3c6878b18d633ac18780e1021a041c57b8a7303e217f41c781af0b4a0d2c0af8bb5914a26444494b538d463c3a38ec86d12dd1c6638e86750e312b6e00282a494c7066414186e900be022c6c949f590ba216c7878e7304c61b3e36786730d9919466a98d4f087a355a2b3c7cf089a260c268c971122d073e1fc83f504d209bc080c009000501fe42e885b10b2215c42686690cc632cc6568cb109a2324c28b85a10d42159c0808a6303e60d2c03f8c0305a61ba43b4896d10d6225448a81cf02be1d5422641cf839e017442b810114c61344649866d07f60fe4018803b01a627d20e7c85710ba32b42688c930a2e216c65886a110b232cc03f8c030dd22134169876912de21b44a788ff12da21ac44a896b10d2235445286511e361e3462c838d0202298c1a581f30ace16841fa83ef051e07fc18780e1021a056c0e78ada80ff215c2b3885d195a216c65884d119261a84328885919660fd41f78b530f1a316403f8c990dce3c1c3b1830f01f6043e08780028ec7217442d821704161b3a3aac3ff275101fe42b885b19620404531834b03e6134464985a110ba32b428b8763176a017403f807715b6) (ReplayFast.packedGroup 6 0x29dc787878d021e317a53bc2170cd2215c336846b0ca2036442d8ce307f20fd4507cceb257209c210bc66d0cd20054340821708e2157420f47c78d4a334210bc015042e157499442178ec6216c42b82170aba342210bc69f0ec6217442b884d0cda19a41fd83f907ea3c1c6ac821709764dac0698d071a0a283c0fa851b05b21da44b5896d12de21a4435886d131e22544bf88ff264231e499687c715fa0d2c1a08a7700fe04e49824afd81c2215c42686690cb61f343c9858f023a056c57e8a768f8f215c426866907ea16943e38a77260a2bf607f813702722bf45c0807f071e0ebc1ee532d90ae21349908c79267620641e9838f0f9e2bf42d2932ca677215c42686450bfa1f3c57e834b265b03fc53b53218f1a0d145e486450f9d3566248855d1ab14b861c781ae9e0f15742b08ced81b214f25e4c78d27452f1e1a287ce8ca32f243288ecb08823b3a3b1cd2b0ec61e2c72686690cda11ac42e885707f20fd46b08ed71dda10fc67080d9257233b45e382710cf6281a676c85d10b608f435186cf1e1d0bfe1fa83e71c563a7475f833105fd33ae42e885719d61a846764ceb90ba215c6758ce09ce70fe41fa9354995b1a8c6564c8590ba216c42c867b0d8a19dc38a47639a5632143b14b73812a194c06192b7129d29ee6e489488ec739343b14a158ca61e2644a898112991d8e42b885b14f621743c488590cda19a433183fb07f211ac5b98ce32502130406986d5142a00ec328867b0e2a281c6b087631ce5321642d88571e0e1e449658c84a56f21b44414f079a563c1c2a192b7259703cc0818002a56f216c42b866d0cd23b5c77680d90232001c2358d61087e338a783c0f11d6f03f40014e738f2232126e4c99d115d34ae00a92ac8f13150c6e48e7300da215c336866907f20fd461b86830cf611a43c4878b1dae3c3c20086a3178e393413847899a561e2476b4e7380da150c42e885b10ae19b43348d1b0f16372476b840119c211a433d8c369b931a046e44e6d90b2215c685866d0cd23b442008ce508d6393600392ac9b9300542104d59802a4dfa695c85b10ae19b433483ff080211a46714d2182be2ed40d74977931625da60ac31d00fd2f2632884471791298e42e885910ae298c60a8d1c99e30fe41f782a514c6300a677c0d3142533b63538bde99d71a8c5e34cd1807a355a65dc85910ae216c68f885d1a3a19b4334847319ca1a8401d8d5698d7216c42c88571a3e1e6c6894c158dd6307a601c85910ae217468e866d07f60fe41f780d3054a285c60f80630dd6364a531c85d10ae298a5e4c43f1dc52dce42e885b0cd219b423586cf10ae338c53d8be3007e194257bc85d10b61b3c42b8d1b14f22f7c67086a7007e355a539cec3256e3a82531c6e70dda3072503c85d10b619b433483f907ea099c235868f0d8924361fa83ef07ce0cd411580db06f60a020d8c78d259501b642d885719e2216467981b107ea0fbc1838c6b0f1a39cc75f82f51bfe01b495648f188ce1072432c40908074ebc103437190ba216c347825f0d8d080603681b1042e215c42c8cf310ba33bc1fc83ef054a30541008a0714c64ee457b42ff863201fa100c1b1042e217442b8cef10b233cc1f783f9054a3054374806d05fe19b432d83fb07ce034c06780031a5a2bdc10080d701aa39340f38b7302e632ec9c88e930d1e097c169c2b5046d080642b821710ba33bc42c8cf307de0fe40d882a5182a1ba473683f51bf2100c75b406d85fe06c410b885710b233cc42e8cef10b6198c1fd83f907de01b410082a5182a1ba46c98d59000e06ec57b805f140e010c02286ce840301b417f869f0362085c42d885719e22164679885d19de213433483fb07ea0174002800d18063564690816f0dd229cc60a85a5069601bc3e78a07130e0b6428d80c7021321c4443406d8362085c42b885919e62174677866907f60fd41f78031040200340b78a730212281c037806d182a2bdc3748df901c60c3c635410990b6215c67883fb07ea00c43348201001a05bc539834b0b4a004402e82ff02121a7c10b885919e6217467782d90a3600ec1698c1500f22bdc1b88c6b0f1a038c6ff437187de06c41fa830e85a7213437482d30ed23b444b6840510d624344bf88650f9e230c3c68206840300c41fa83f90362215c0848bc904ce085c42c8cf310ba33bc336866307f60fbc15280d3182a281c3748d9300be02c457b8dc903720ad413c81830149042601881b1042e215c42c8cf310ba33bc336866907f60fe41fa83ef06e20a940698c15140e1ba401c8e6d1b2629cc100805f02de31ac0848af686e3216c42b8cf1069200c417f869f03622164679885d19de213433483fb07ea0fbc006816f14e6169401c8a07061e01bc0368c6b182a2bdc3c686e925790bfe47883710362085c17f83ef07f2378c152437190b6215c678885d19de0dc45e486a31a520b5c1a4821707de0fe40d882ff054a017442c8cf30cb60fec1f3800111e2038406b80d51c96387c0f38b7303824ba457b807301e2281c0298a73195b00e46ab48f190b6215c678885d19de0dc45e486a31d6606c473583f507de37dc201c30508050dc60d8821707de0fe417f82a500ba0fd413880311806216c42b8cf110ba33bc1b88cd10d423c3a201c2f518d50dc610b83ef07f206c4152800510ae000c02e80311806)))) (q (q (ReplayFast.packedGroup 6 0x1e3407c8d9907f60fd442b885d10b6346c449818314f219a40d880e102d60d1442c8d1d0f1a21344be87cb11f622c41c781f101f219b41fc819b03a6343c09b8139171e01fc1d781d107ba0234059824883a7252c458885910ae217468e85fd03e203e442d8d1b109a19b41fd83f90f3601fc09a8b8f0c42194c0e9808d016a09260678a128363215c42d885d1a360d1442c8d1d0f1a21344be87cf1126060c53c8dff0362216442b885d1a3a216c68d878d1c561a7c42b885b10ba346c179819901f219b41fd83f907ea058406a80d3142601841008a0f0cda19a42398015081604620d8c69f10ae216c42e8d1b068a216468e878d071e17f407c83f907ea35cc6bb8c5902c207fc69a8271048e2f7a0c1c34503e21694071815a81f3216442b885d1a3a216c68d805d11de29e40f985a50696092464180f9062e03e40d8885710ba060c5c788ef14f207cc33183fb07de233c0db8171030e21b40018ccd131a06241d488751a2a22bc30d81d4919f03e442c885710ba347442d8d1b0492320c3c681b100060354715486d90b2215c42e8d1d10b6346c1248c830f1a0e240d8884d030e000c66681891a2a17bc3f2881481f3216442b885d1a3a216c68d824919061e340d88183171e23bc53c834b0b4a017442683f507ce0474090807f066a1e4c3e5897d10d222941808b0926a603e2180c1f30bfa038c97040f990ae216c42e8d1b11de29e41a585a5109a216468e824919061e3408e8183171e048403f83f507ce0cd43c987cb12fa21a44c788e9071206c433183fb07de06dc0708301000603e47298d070bea20543ee836b19b10a2e9cf8dfe849331e41fa83ef049232c41834249851606c41fa83ef04920c1c342829904390b1e4b888ce84930a2c163866d0cd211cc0188248859f07cc690424990ae21741458bdf18f2088c42d8d1b11de29e41a585a503e60fd41f78309060e03840ff815f112e0a644368c1d119e0b3c12442c7836223bc02c8af68517215c42e8183171e31e442d8d1b11de29e41a585a503e6216468e884d07ea4e74070931b183a0e34145811d01aa056c0a08895045621ac62488fd07620b1c1ee428b90ae21741fa931b183a0fbc18381ff273a060c5c788ef14f2216468e8e771a0e17d462f828b1a1139de0d88f1c9c37161419a428b90b2215c42e8d1d071a060c5c78c7910b6346c4778a79069607cc02e884d045631241d882c7051538561ee815d11fa380e4c088948307217442b88591a3a216c68d83f507de0f9c0c18e03066a04ec001800f001a0c149c98c829c07060c63c885710ba216468e885b1a3619b4334865b07f60fd41f783e70d320cbc0f38d591c06000c731800f000a0c14641878d254611ac67086518ca23bb2701c3e70cb60fec0c18c79065e38526acc00d26b9060e63c885710b64a2403f885710b6217468d88ef14f20d2c2d281f300ba216468e866307f60fd41f78e030006003c0068005060a320c3c68e1b023a060c0db8317961217f407192e1176a056a0c1c11d10b2215c42e8d1d07de380c001800d07ea003c1828c8307123564002885b1a3623bc53c834b0b4a07cc426866d07f60fe40ed80d11426060c0ad8ded1b4a34fc44a8317016e21ac177c8fd07b9060e42e88571c06000c1f7800d07ea003c1828c8311de29e442c8d1d01c62c2403c807b030606140368719199a34543fd8a630fca0bbc91b4e1b9c5635840a68dfe9c2b037c0f34e0381be196c1fd83e725b5060633183fb07de06040db4d599d86217442b83f507de003c00683051cee380c17a8c8299b30dec6664c7998f206c46534c798362215c42e88ef14f20fd41f78cd9000631e4184885d10ae320c42c885710ba347442d8d1b0f1a0bfa63cc85d10ae196c1fd83f507ce035c63c4d09824201fa0d8c85710ba23bc53c88591a3a216c68d86690cc60fd41f7800f001a00442af830f1a0e06c46414cd999b2383c0128da89a0b19f43624cd99a0a215c42d885d1a3623bc53c834b0b4a07cc02e83f907ea023466c8031000a03240ae8a1300a6015444a845f10d609a44408299017e0b4460e4cd99a0a336400782991a1235643468e149ab3350c707885d10ae0fe41fa8e1f04de356270ac67f0cf1342642e885b07f20fd433a86770dc61b5c10e8d09258209ba6acc24317bd342670d8e230cda198c70a84bf092601b2682d28f1c1d33666a18e0f10ba215c1fc83f504ce382c11f8bde99a307cc0af80c7190b22544c0888098f3079c5c78121066201fa086cd07021a320a2e3c5c71a29317e070885710b6217468d88ef14f20d2c2d281f300ba216468e8e2b02b61e2c3c688931a0e320c434810d114a4b845844a778cfe1b12477ca7701e2317a191c85910ae217468e885b1a361e2c3c68d07020e320a078c11d10ba215c42d8d1b109a04bc07881330262036c5c78b091a1e01fc3db85970f360d041d78e571d8605cc3be8ccd0f964e444c3832310e223ba62fcafd000523b64ce88ec97030c246414afd8cd20fec1fa800d000a05ba53bc3f907ea0fbc1f38afd264503c633183fb07de03c453b80db036d2bf6002800314ef0fec1fa866901b205aa3b1c9531131085e1668768821f217442d866d0cd2085c235810f0cf61b3c642829b140d19466b0843f1dad043e334866d042e11ac3b1885b10ae19446718cd901b2) (q (ReplayFast.packedGroup 6 0x80440c81ff0dca0a9418b41b1821e019408e80f910ba215c33686690cc6196c1fd83f507ce05c40f38b8f02ea34540d88a7902d60c8c2ae8d991dae3bfc260849500d9154e0878065023a216442b885d1a3a0e3c2fe885b1a36213433486630cb60fec1fa83e70f1616742a9817103ce2e3c0ba8d150bce1f7440a899310d624dc2a880e101ca21a22a9c85710b6217468d859d10b234743c5810f00ca04741c785fd03e203e4426866d0cd2198c1fd83f510ea29e40b580e10356229c455886b10de24dc4cb855310320ffc260806d0936366243ac59d03e20d2c07285c782be2ed40d541d3800e000a087c1d310ba215c08785e11a29043e42e88570b8e019408e86690cb6185c67f83e707f6186c5c781eb09da216468e81d30b7a037c29f80030cc61b8c24688750956157c003810e8b8f16f42e3487581f219b4331848d0992060c00145c783a605c4032811d033203e442e885710b2347432d83fb07f20fbc1f386e325ea21d42e380d7032607ac05184ed04fa000c0098007054a043e372810e8b8f019408e80f910ba215c33483fb07ea05ac6b985c714f121d6032811d10ba215c33483fb07ea0fbc070816b14f2038c5c0486d87ea0f9c1988699066921a60b58a7883a7019408e885d10b2215c32d83fb07ce079c5c781d31a2a05d44348e5b0dbe1fda434c85910ae217468e83ef07ce1f743f28cd88b8f215c42d885d1a360d2c2d288591a3a0e3c2fe81f101f2213433683fb07f206ac45288691126252c0af8653006202ec67741d380ca047442b885d0cd20fec1fa81d30b8e29e40b583231ca5171e42b885d10b6346c0e988591a3a06c4683878b1ca506c642b885d07ce196c032811d07f6079c0d88b8e84930e3c2fe88151d061f2a0e9c85710ba0f9c32d8065023a0fec0f38b8f02e633341f781d18bbe0dea0d8c1230a62343a0c1c85d10ae0054005840f082e338468381b1049104e633f80f18d1619e2032c85910ae217468e85fd027221a40c1884d10b6346c4c7886d00ca04e443488a501f2217442b866d0cc613242e380f125b2074c0e88d0708163382078c1f110b2215c42e8d1d071e17f409c8869114a06bc07080f91aee060c1fa83ef01e229e418283011905171e2e3885710ba03e41f783f903060a9460e86630cda019426283fb00be0a245098e0b019e034c37192d904fa09fc06d82b52722397a2e3c85710ba060c09c8869131e216468e85fd10b6346c42685c680cb060c07c885d10ae0fe41f7806d10ea0a9460e8a6300ca364a43ac183027221a44c7885910ae217468e85fd10b6346c426886d8dca171e5e4939b1905060e0c180090b8e000c06c80dd01be37740cd8e068b8f060c00480f9194e35da24ec685083d0c5e2628a6300d90c0e070939c84031e341a28302830704e443488a510b2215c42e8d1d0bfa07c407c885b1a3619b41fd83f901a6284c0e98d07062e1e34641849d25c2017c60e820b0306338457b81070491060e07c885710ba19b41fc83fb01a6284c42c8d1d0bfa07c409c8869114a0c5c42d8d1b0f1a320c24e92e100c208040e98d070cd2060c98b449d90ba215c0e98d070cda0fe41fd80f901a6284c49488a510b234742fe86690cc60fd4070849d02de157c53c83ff081601b403085150b8e128218bc85d10ae04e443481d31a0e19b41fc83fb01f2034c509898f114a216468e838f0bfa213433483f510321b9418b80e102de29e40718c83093a060c239840b00da01842e3ca631a6a082c01c8bde893b215c42e83fb07ea19a4070816f14f2038c641866d07f203e40698a1319c22bdc0e8820b00be307218bc85710ba19b41fc83fb01f2034c50988591a3a17f40f8866325c2018410084c9081633842ae824990ae217433683f907f603e40698a130cd20fd40b78d3f007629e20e9c85710ba19b41fc83fb01f2034c509898f126a229442c8d1d071e17f40f8885b1a362134331878b0b3a206437281b125c2154c03083ff099208020d8c85d10ae19a41fd83f501c203940d841d190ae217433683f907f603e40698a1310b234741c785fd03e219a41fa81af1a6a038401d81b182de29e20c1ccb110ae217433683f907f603e40698a13027221a449488a510b234741c785fd03e2198c32d818307fe102c03680610a2a06b46c0849d02e2080c23a8da10bce171a0c1c67f10ae217433683f907f603e40698a13027221a44c788a510b234741c785fd10b6346c42686690cc611ac34686c70306017c0308c1d0402082c2648c830dca2f220c1c1f1276d04e642c885710ba34741c781f101f2216c68d866d0cd2198c1fd83f9112604e4641818314f216941a5815d02b600c407080e501a6341c509803900762f7c67081b103fe082c60e805f0abe0b441ff840b00da145499941b187ea0fbc187418390ae217409c8c8325964e7209cc8fb1162224c42c885710ba34741c781f101f2216c68d884d0cda0fec1fc878d068a060c53c81b10c7e165c2d08d0f19c238ac09b8139171e01fc1d783dd03b202340678a1303a2217442b866907ea0f3c16a80b317be07640288b8f026e4c120e8c85710ba216c68d81b10b4233842cb8d0f0c7e224c0c18a79068a23ec45888591a3a0e3c0f880f9109a35dc09b8139171e01fc1d783dd03b20b5405b8bdf00a234d20d8c85710ba216c68d88591a3a) (ReplayFast.packedGroup 6 0x11a40058f0f09ae00c442c885710b6347c1fa83ef12de25d44b8890511a62a7453e805117ca0d2412681ff1892058462fcdf7061e0bf46434c4987f619a41fa8c4902d52a7644b89831a523b8c42c885710b6347c42686690cb60d2c2d287cd02ba1e4c2b4811d1539135e032885910ae0b5c16c8be5009e285a17fc03110b2215c42d8d1f00ca213467285170b420bfc26b8a7d02c2317c7878dc51dc637dc5ef844d1232254c4b98c790ece4a1c16c8be50096285a63cc85910ae19b432d871f09b2140c6814bdf90b2215c334866307fe15345ef4c5f85fe215c42c84d714fa058442d8d1f19ca1684032851710ba21341fa83ef0d9e097c131804b061e285c64382d9068a2e3c38f86890ece1b144b7867d12e2159c7974b8f8cda196c1fc83e7171d135e17f811d10b2215c42d8d1f19ca168403285170062217442681f30696057444c889b12a624144c2891b0f9e11341ff84d70d9e098c2a5856790b2215c42d8d1f0cd2198c1fa83ef061e157c2a3cc870f1e342a26bc85910ae216c68f884d069633942d0803105fe04740f9815d1132254c4c287cd00ca145c44d89051236112c4aa897307f619b432d83e71b8a151c329856709ae15945c88d031a2604f40f484fd0a06178438f86db091a1d8437292d88acf371442c88570cda196c312861b038e340c68b8e4b0bc213f22a3c06510b2215c67285170062216c68f85a1023a07cc1a5815d1136241448d844d07fe213444c8953130a1f3c33486630a8e342c2af854b800e4ad217fc85910ae339401883fb0cb60f9c0f58b9118be29f417f8f0f1b8a152c70f42ff90ae216462f8a7d19ca00c442e885b0d9e097c13182ff1906074c42c885710b6347c1a58065109a19a433183f507de0c3c6438c790ace37fc1ff80e717bd320e42b885918be29f432d83e707f607ac5c88ce50062320c4fa42ff90b2215c32d83e707f607ac5c8939b01b2321c17f8c791907382c2a58dae98f3216442b865b07ce0fec0f58b9105fa37746d2854b839a152a62fc3fb0cd20fd4726816a98b31b949da4c4990b2215c32d83e707f607ac5c88dc51c3e06fc9ae8e4a8a9707bc42c885710b6347c2d080650d42145c42686690cc6196c1a581231a26163c3c987cd12fe260c4c2898112e2254c4a689171132194c226815f0a960ffc60ec0e117bf157c6854b8f8a060b14584c85910ae340c0328c4d0e4a2c225c0cd5301623632584c85910ae340c42e8c4d0ea6025c6e64b0792a6221257bc2d90a36030a577c1eb039a2e4254ec58f1a2529e642d88570d161eca494c85910ae0fd41f3892894c717b49764a13995a2f92507c49b099233ca4c7c34906962f940288a7c8acf145c35085a10acd24a619a8928926b32cc3db8870925321c465948fb80ca216442b866d0cd20fe41fa827108e22f943e3c7c719c923be15a80ac8aa7161c0a1406d90ba21642a9806c91d7019442c88570dd2017c58548e98016115420e487190b2215c63588711a25035e06b92b89157254c45548cf8cda19a445cc43908661a3423948a590ba216c34686c690e3049c717486f8dc619e2436c75b1d25043e0878b0715de05e454e410f821e2d9c0ba8cc890d73644725819b1bed21a620584c88b8f0374948420190e222e20d8c6a3069206169718768821f05dc0b98b8c821b3a3c788831b1d6503e622a805480cb0fbc07c866307f6215c42e8065161206ec08680072771043608680f91b32043c42b885d0cda0fe41fd80f901a6284c086866307de019458481b9037619a46b080b11ba206c453c803b19c2080400a84c1099211ac36a84ed091e0614053420190ae217407c806527722c220d8c0f910ae21740328b091a5a0fbc33183fb1d6e06ea087c85710ba19b41fc83fb01f2034c509810d0cc60fbc0328b091a5a06ec6b0810f17be00e40d8410f90ae2174086810f04023382086c3ef01f2198c1fd885710ba019458481bb10b2347442d8d1b0f161e34086420190ae217433683f907f603e40698a130cc60fbc0328b091a5a06ec6b0803b03633adc53c410f90ae217433683f907f603e40698a13021e0fbc3318065161206ec69686690362000c00a84730d7630da0d8c66301f20fbc1fd885710ba019458481bb1a5a0fe49cb410f80da03e442e885910ae307438c8a632599019607c885910ae217468e885b1a3619b41fd83f907ea0fbc1f38065023a08040699323142629e4087806d00c234d401d803919c22f7c6cc878d190606c42a9c71914c6364a0d8c3f907de39cc10586bb030730dc152410f90ae216c42e8d1b07f20f9c1f783f500ca0474100932314f20d2c2d2866d07f603e40698a13021e216468e838f0bfa060c3c5878d1a0e320c0d8936719c22bdc01d8d35062e017c07093691839060e33680f9021e198c2608183098a1b9442b885b10ba346c1fc83e707de0fd4032811d04024c8c53c834b0b4a0fec0698a130332216468e884d1ac24af46cc814d007600e434f805f1bfe33845ef8c1d26ce39cc08d432390da08ca100c85710ba00c42a98d07040229e442c8d1d0bfa0e3c0d8885b1a3616941a5831701c60c0c641431783e2171a100c1b1021e019408e885910ae217468e838f0bfa07c407c885b1a36213433686690cc60fec1fc83f507de05ac191810701c2320c0d588a7115621ac43788eb132e))) (q (ReplayFast.packedGroup 6 0x72e02e885910ae19b433186e527721324585806119e5022e1a4824c80f74b140ff807510b2215c42d8d1f00ca21741fd866d07f20fd41f7807b142e034406780090396339435089f50f8e022c3468a768f8f1a1420e80772631072e42c885710b6347c032845508be013c0458b5317c901ee03a885910ae216c68f806507f619a433183ef00f600240e581bb16161f1c22a845f0abe022c6858f0f1bfe366407486a300be321c5f2820b183d1f1e42c885707de198c1fd807b0012072c0dd8b0b00ca02bc42d8d1f0cd20fd4672805500ae1a840b58263274e21aa0e5c03100ca146c16c81f500ea108c42c885710b6347c02e80c7110e220c482897112aa246c44b81cb19ca1a842d0844a839700c403a885910ae216c68f8065109a0fec33486630cb60f9c22a845f0abe342c2ce87c7011637447878ed70d4615245f2865300a229f4653834b15de0572045c85910ae216c68f87c717be3b3c3df86511db501ee03a885910ae216c68f86690cc60fd41f7807b00ba003c0e58ce5011637fc45284530abe283e68588eb8f1e263a452c85910ae216c68f87c78516194634b92a28117216442b805d039633941fd83f50cd205bc53e80af00ea216c68f80650cc6069458580e51a16157c229808b1425072e42b885907f60fd4334816f14fa216c68f8065007623ac6b08bdf1a7d01ee42b885907f60fd4334816f14fa07fc03a80650cc60fbc0dd81cb161603940718d0b190e157c342807b00be018460f8cf30416102c5f288a50f8d01ee1ff885910ae216c68f806507ea0f9c69a88eb007233945f2840b1afa01b203ac85910ae0fec33686690cc60fe41fa83ef00ea034450b807b0ca205bc0dd8a7d1616072c071898f8612321a328d2ad00f6215c42c866d07f20fec03a80d1142e194400a801311f719a4336846b10ba216c42c88570cc623ec3678a070cf613246018cf28ca301ec42b88590cda0fe41fd807501a2285c334866307ea0fbc0b781bb14fa2c2c328801711a6072e6b98d3f0162369203dc07510b2215c1fd865b07ce01ec5c881eb03d24e9c6ac81ca80f74a0403d46b1895a020a03dc85910ae01ec585805d0cda0fe41fd807501a2285c42d8d1f00ca19a41fa816f14fa072c32883ff11d63394238898f00722f94358808b1b4a37cc63c802d1bf64a346f4498f80ea215c42c866d07f20fec0688a1700f62c2c328866900ca216c68f805d07ea05bc53e83ff11d63394238867d0396217469c8d531a7e024c04a8c79011631346818d5d0e921b1a475c5a50a360b640fa86a10076031c2268887110b241448d465190ae21641fd83f50cd205bc53e866d0cc611ac2af8ce51a1600ec0728d3e8397216442b866d0cd20044007846b0ace1944672407b90b2215c33486630396000c008800d00f601e42af8cc9183d072e06c83fb0cc60fbc06f81b6834b0fec33183ef01c24dd203ac85910ae216c68f806507f619b4334866307de00c403a869f0d421a8c6728be509ae11a4028804f009229f450b81f30696169428d88eb018e33444428887110603844a9890512e224044aa889702ba06949ba808b81c2216442b83f507de2c2c07280e31a16321c205830f0416022a0d2c85910ae196c1f383fb023a07ac5c880e1109a198c1f78d6d0376072c0e68b0b07ba069432948eb90ae2164032885b1a3e01d43508ce50d462f940278a1700a229f4024866d0cd21a7c23484d700620fec33183ef00ba263c1298b8f0e3e23ac07081bb1616017c0718c1f0416321a475c05d00ca146c42c885710b6347c53e85a5069607cc426815f1132254c4b9876527722c2c4758061183e33cc105840b190e283c685878f1bfd263e02e806510ae216442d8d1f00ea1a8467286a317ca013c50b805114fa012433686690d3e11a4469896f131e4e6c507c1171a5a046a4c7c85910ae102c679806126722c2a4b7c85910ae0fd41f78dff061e379464382f71bd9234e42c885707f6198c1fa83ef01c206ec18782ff9616038c643407590b2215c42d8d1f05fe263c17f84d7153a119c60e885710b201d450b81f50062320c4a98885018a031c5078975120a234c4b789711306226442d8d1f109a33345f2805104c629f42d2815f0f9e03842b34a0f80ba019442c8857109a19b433187670ed231e43728a0f1d95333611e805d10ba216c42c88570cda198c1fc83ef0496093411181ff171e1a24363867b09920a946798063183d320e42b885900ea285c17f8a9d08ce307426b803110b6347c032884d11a225cc3b3871f171e088c12f8be50692092a03ac2ff153a119c26b803110b2215c42d8d1f07f619b41fc8045019e013c026805d17ca29f41a481f30b4a01d46418d0b1992307c0398b0b01ca31240af83871132321c4a9939b11a207fc1264cc990ae2164679806510ba0a0c37587191e363b447368bdf1bf1320e3348663255a157a03ac85910ae216c68f85a500ba19a4331807700ea000c60f8b0b0716312468580d90abd312607285f7059d3076018885910ae216c68f806507f619b4334866307f2192c323851b0a26285c67980cf009e013403b807500ba2f9453e8c1f16160d241c582cf01ca307254ec2ff09ae019442c8857109a0fec33686690cb60fe46e284691dc631e454e87670a3614342898a171a0633cc06784ad09f92a76336866905fe) (q (ReplayFast.packedGroup 6 0x342c08181a581d2263a081c85910ae19a403d86630abe342c42d8d1f07ea0fbc4758dfe80db215c42c8cf3183e018c036407b80f6216442b885b1a3e0fec33686690cc60fe41fa83ef0016004400b80150376034c187816f1616285c6438a7d01c637fc69f878f0076342c2098ce480f7000c06c81a500f6216442b885b1a3e0fec33483f507de040c6ff846702de29f40e68a0e834b01ec42c885707f619a41fa80e10206119c0b78a7d039a342c07281a51615073629980dd14f224a2081c07b0cfa216442b885d10b60fec33483f5083e1b14345853301ba24a40b58a7c80f701d4046885910ae216c68f80650cda19a41fa83ef00f6040c685859d039a1a843518ce517ca11c402780510062135c50b8a7d03ea146c062834b110625c444b815f01c2039c4c741cd839a34ac6fb41cd90ae21640818d0b10b6347c787878f0606321a081c1cd02060bfc577801700050bfe0e68103002a000a081c10301b237da081cf0f10b2215c1fa83ef01c2040a0e6c07b00ea023442c885710b6347c032866d0cd21a843518ce517ca11c42058413009e00c426b8cf30006285c28981f5018a221c48289550a6614d46898d170bda4e1203dc06510b2215c42d8d1f00f6339435081cd002e1a1400180df00ca216442b885b1a3e339435083ef07ce0bfc9c8837b1d1e0d9e370932685ff392c759807510b2215c667836b1e2a080c3708e8f01af0ad4140407b90b2215c42d8d1f00ca115403d801701ae1a8c5f2800301be0fd41fc826f00ea108c42c885707f619a432d83e705fe038406a81e702da2e4453e81ef13ea10a447742ff90b2215c1fd86690cc60fd41f7816f114a06dc18482ff14f903fe68580e51615035e22a807b002e216442b80ff17ca0fd41b380e11a52216442b83fb0cd2196c1f3800301ae03540f38e1f0ace05b453e456790b2215c5c8807508460fd41f3812113ea32cc214934901590d9e787885910ae0fd41f78df702070c2475982f9190d03fe03d8685002e216442b885b1a3e01941fd866d07f20fd41f7823d043e087407f8a7d195a285c06980771cc60d9c21040ff87f619a41fa93c080f7216442b885b1a3e01941fc83f504e22f9435181cc80eb216442b885b1a3e01941fc83f500ea01ec07f81030ace371435086a319ca2f9422a82708acf217442d868d08a63412081c0ff00ea216442b885b1a3e0fec33683f90ca2284c0818a1701a200c422f8a768207040c3db854300f603fc6d78db91ba2159c42c8857000e0034082810b1a7235b453e8b0b007600e402f8c93080d040e07f8dd100f6159c06c807510b2215c42d8d1f07f6196c1fc83f507ce342c3c78c870a7a161c0f58da917221edc00381031a7229f401d8039024233945f28cb30852099c1158b088f6f03fc6e8807b255a159a07fc07b00ea216442b885b07f619b4334865b07f20fd41f380ff122e117c22980d1142e24d4438816d112207a409b813519661edc6358d650162367400693a69123216442b8b9101fe01d433683f907f6245c22f80d1142e0254681842900f6114c49a83f50cd221c40b680d5112222660828002912301ec03a80ff122e117c2298ced126921c642c885710b6347c53e85a5069601ec03a80ff122e117c229893501c2019433683f907f6034450b851b05b207d4346869f0846213432d83e701b221c408e8587186a056c6898143112222640f4899d12a624e44b9856d0ece185438f8d170bc21402438c85710b219b41fc83fb00ea03fc48b845f01a2285c32d83f507ce07ac5c88093012a313468184291a2629e409188711a8632cc01c833904562f9249ac85910ae0fec334866307ea0fbc187816f0ace157c6438a7d126a37fa48bc0ff00f601d442c885710b6347c03286690cc60fe41fa83ef122e0c3c5778c870d462f94138845500a225bc2af8a7d126b039c685491781fe01ec03a885910ae216c68f806507f6196c1fc83f507ce245c3518be504e2013c0288a1714fa2a740f58b91012602546268d03250a10a449a4a9d80f60fe41fa827100924ad248bc07b039b3c3c735885910ae0fd41f783071d660bdc64340ff80f601d4211885910ae216c68f806519ca145c35085a1153a112c48b8971112e29dc6948aef01c203fc53e834b02bd03fe42b885916a6321c03d806510b6347c67286a1153a29dc5778d291aae145c2d080750846112c48a8981129a21341fd865b07ce058408380ff03d6387c6858b0b172207342fb865296a72a74032885910ae216c68f8ce50d4229dc6ab807b15de001c0708d291e1e145c2d080750846112c48b8971112e0d143c7815f1a16327c53e4aef9e1e39ac42c885707ea0fbc62f4a7780ca216442b8ce50a2e216c68f85a100ea108c350844b1232254c4c2807b10ba21341fa83ef0d1a1b1433e8a77061e159c5e38c8694ef216c03a868d10b2215c21b806519ca145c68f85a108461a84225891712e2225c1fd86690cb60fd41f380e114ee07ac5c881ef01b216140e98d6102da359453e87c302bd29de53b8074953b216442b8ce500f601d41fd866d0cd20fe41fa803101a2285c01d803d14fa2f940b6827114ef1a342c38436942737446e287bf1ba927d642c885710b6347c2d2834b07ea0f9c68981230c4238ac0ad8891133a24e42b887930f7e31ac70f8cb319620ce23e3c6832591) (ReplayFast.packedGroup 6 0x2d4e3968699126a37624fac72d0cee0fbc1f382b50502037c1bd496380de0a92494cb0b19ba1a8c5e0472d8cee216442b872d0d2e30544b1872c919f19a4331842b082624a4467496f8d2e0f9c1fa83330d1a1a4c216858714e62f7c57789f49253001c2af4917905e01fc53b8e8f063e387a436c929122e21b24b1c69712dd21b642c807f12521f8c654472d8cee216442b8b530ff21fdc1bc85bd040636cc71d8c1d0d221a2c2ef8e8f1d2a3a1c1b186770ce6217442c866d0cb613ec74584cd08fe247c491898b12ca258c44f817f037a02b415382730e5a1c544364c1d90ae19dc42c8c158ff20de410188d4982719dc339885d10b20fec33686630cb60fe41f784fb015201bc06982a500161304389488590ba215c4424c0383362b525f2cef50efe3bc2596c6a719f52bf657e83fb0cda0fe45964b5396a629f653e8ef49733217442d8b9897bf3a9478a8bdf15dd2f8e0168ea497bf3b1c18c8e3296a700b45a98ea497230f9c1fa83331dd23bd47788e8717223aaa5ebcee917ab3c9c2b48e2696630fec33683f903b605040018b3101492f4e3918cfa8f37217442b879b18712f3e64d8bb78f3233da585c85d179d29ce5858e0f14e60c7473f410d94ee04324b3ca7710ba216c4b387e3176e332c3538cb692cf217442d885912cd2f3e5e98d0d19b529de42d885700ca33ac53b86a519c52f3635186a518652f1e0a68a3a9733311c5cc86a718612efe2f08ef8976317842a04b91905e32825c7c5e1091d27d64fa8f1096fb216c42b80651a221a8c5eb4b538f0639fa598cafd165b01040694aef90ba216c57792d3191e1a8c6484b0ba53a29ca584c9351e292bbe42e885b17622ecc3508bac953b328c5d786a3194929f63c18eaa94f72f345e786a1177d29de42d885719d62f8a50bcef50cd2196c2c78e330ad20c7464d478990b6215c3c44a13926a3cda507c85d10b630f461d86a1185d27d67858e1f1d6620bc60a479b99f21c8c67a47898f121e6c3cc879718511e6e42b885b0f1201fc3cd8c4493c7076c056498f9316258a086c3f507ce0ccc086807e92ff1a845ea496f926a22ba4b3cd1917ba1a9c66f49398cda19a423492d508e124d63bf87831d8524a642c807f19121f8464549178fd21f9403648fb8fbe331a478c72113c6025459848eb8cda196c34a869b09f51c9e21e84048e4b1c9c392806491a74afc6ea48af9e6e1de479948a587f20fd41f783e71dea3c8473c84cf092e0a24609489b812a025c597489590ba215c5be8b790e462cb2448c42b0839221e33b867310ba216425d8712910b30bc66b872319a5220e9ac89fa90e307c4072834702bd21360af844b110a226a0ddc03b05a2017c668410b82160e7c0dd47b785ca033a3c7c72d08f624944b3478998564acc621446f8a5e0bb4068446d88da199c23747678a4a1804338456790aa1d9a2a3c1fb026e07aa26bc52d019d0c0e166876485ff182441341bb83f206ea108c38f102d046e005867d11e1045608d800102290736340841c839716a4318851f0ce106962008511094106263298a7b03b1061e0f8838302ee06aa0c0c5990246056a0b6c01326d9040e0fa80610bf606ba07fc1f10716017c0d740fd85ee0bf4857407b86961694329878902b501d62d6816a80db0fbc1fa86630cd20fec42b885900f601b42af81810206342c0dd81a5161501b6726807b10b2215c42d8d1f07f619b4334866307f20fbc0c380d3142e07d40b6811d00ea29f41a585a500da260444a815b01c2157c0dd80fe80eb19b4334807b00ea11cc34f816d10ae21641fc83fb030e034c50b885b1a3e0194426866307ea05bc96580d5190e000c1a280fd020a2c2c685859d0f1e36643e7806112fe33cc4c084c912da316203ac07502da215c42c866d07f20fec0c380d3142e01ec42d8d1f00ca217433483f519ca1a840c48a7d02de4b2c06a8c870006004c08288fb1a161e3c78786cf04ce1a3415a8437026e02920c4c85910ae216c68f85a102da047433683f907f6061c0698a1703ea0d2c036803b130222540ae416d90ae216433683f907f6061c0698a1703ea01ec42d8d1f109a19a41fa816d14fa0d2c2d28cbb0d3e01b44c0897f112a1f3c0c48ce50076353c0af80e117bd062642b885907f60fd4334816d14fa01b44c088950cda0fe40c380d3142e01ec65d885b1a3e16941a581f510ba11ac346818917ca1b1c01c867f11a6057a0c4c85710b219b41fc83fb030e034c50b807b07ea19a40b68a7d197611ac346807510b6347c42685a506961a7c036898112fe1f343c987cf039606240018d2d161603640e641cb87f20fd41f38267056a0cd411d418990b2215c42d8d1f04224aec2a3406d90ae216433683f907f6061c0698a1700f632ec34f80650a360b640fa8075011a2134331888112da031457b93b500721b945f284c919e601b4678820d0395061e0c082ff2559060617f8075011a216442b806507f6198c1f78303006203240018a17039a07d416c851b018a2c2c43e81b7030e06040c4899d02e2333c5c88d17115e0ea430d81d686070fd41f7885710b219a403d86630abe342c42d8d1f11d6215c42c83fb07ea19a40b78a7d00f6198c2af8d0b05fe0fbc6b08dff01ca05345858e2b274e06da17fc07b000a003c0068934839b01ec42c88570cd2198c1fa83ef0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x9a4137800900061a2434888f1039e245c1f383f506660fe408682690e5a023433b86690cb60fbc06e80d914e6163c3a9848b183a0dec13f82991776284c42d888500fe0fbc1fd8663036e0a2c3cb886b15a91d4e32d86910cd203742c78a7301b21a2447881cf122e217442b875307ce0fd419983f9021a09a439686770cc6259c6ca93910bce09fc43689391e6d259e74384cf1d1524e603f872d011a19dc42c885707f619b4331865b07f209cc14c87f9019e179c145886d1e29073e086872d011a2f0c0e7491787f204341fa826904de002400183e707ea0ccc1fd86690cb6037406c8a730b1e05ac5a68a611936048c3928e2e91e31a24086872d011a19dc336865b07de0f9c27e8749183a0a041bd80df039d23ae1fd808d270222543928e57037e38ba467c8cf012627ec3508a08919f2de43508b68910f2dec0498a0a85170fbc1fd8663036e216c44388850f7e1e5c1458e5318063662443c7990f3a2e1404a8a108e4b216c42b8725256201fa392c7970f3a3272191c3fb0cda0fe40688005019d0436396810d0d1e1a6c19187248f931a3c34d872d0e4b009c7714323821a1a6c39686990646009c7784323821a0c8c118869b0cb619b4396808d0d2a140c33b885b07f60fbc1f3872514ee1e2457788d30f3a1e64245848f183a2e3c475837b270214dc13f800317762f7c3e488871dd220bc77a488789b24a2a392c10d064608c434d865b0cda1cb404686950a061a6434786770ce60fec33483f907ea0fbc2348471044a002c06e80d902d60c24029821f019e221c39288d3117712b424547258cb619a42c7885b1736217c3928b7d176e2a7242fcee90eb63b92392cbd50ad21d6c7114323821a1c9411280dd06451c961fd872d011a19dc086869b0cb619b434a85030f12234c5c793810916217413e8b531776025c04d89c513821a944dc42258d361a3c49c410d8e5a02341f383f9044a0b1434888d50e5a02341f383f9044a0b1434887250cee3654396808d07ce0fe411282c50d221a24584872d011a0f9c1fc8225058a1a441fa83330cee365434986890e92216c42c83fb07de217c086878915de1e6418d8ec71d56133c757848b171e0dec9c0827f12ce2eec3e486a512fe2ef242fc72d011a0f9c1fc8225058a1a4c344866d0cd211a4238800b10be000a442cb51012a27ca42fc6690e5a02341f383f9044a0b1434986890cda11a4238800b0d220fd4199871f0e920a9c33b885d10b621641fd865b07de037406c80df0b1e29cc0b5837b153a01fc029827f0f2e2eec64e8cab195e122c42f86e7192d1f265b7809514051e2642e8a7b0f121a9c3518cd28f13217442d8cfb0d4a3352112c72d011a19dc42e885b10ae0fec13e82250f121a4c34686971d423c4479382a916a610ac5e784d51e06122c5c78bbb270223c45ce4789844a1cb4046866d0cb61e243e48ea10d221a2c2818b0b179e3a3a3e4c0250e591e263c48e9d0efa39fa3c4c2250f121cb415486771b2a22ea3c4c6910e4b19dc6ca8a12844b19dc11287250d1a22143c487c9085a36545a98e8e910b1e4c5ec47c98d1a1a4c3c4842d0b0e2d4c78589171e291c963e482250f2619dc140872d011a19b432d83f507ce0ccc9c880df110a1a242818725171e234a442c93916a600b47714725984e216c42b8c410f3230f2112c2250f921a2439686771b2a0aa43bf8f2a844b1e4c33b82810e5a02341fd83f507ce08943498333119e3a54747872512de2f2c4428379085a4e0471d8895037e383c06e814892df10ac5e08bbe919f1e4c1f383f506661a4c39686771b2a0aa49c8896f1e163aec06f853d06362bbc4678002844b1e4c33b82810e5a023442e88570cda196c34e875309fa08943e44c1d8cee216442b8be18bbe1fda112c79307ce0fd419986771b2a4e4406f85e11272043411289298f023aca112c85d10b62164577822506361e645f08bdb12521f847634c158efe3a92609c003020a050a5efc6770ce64a846c24bd987ea0f9c1994bcf90ba216c5cb8c3d0d4630ea5cec06518961a8c5ce4bcb90b6215c39282a91d1e3a84752882f00ca34043518bd097830fd41f38e8f1d4229dc3ce8bc097870fec32d83e703d2036c0f54b2d8bca080a442c88510ba216c5968a7697830ccc5774bbf8e5a023434d83e707f21a4c16286970d1a0fd4215842f11d63a3c7858f1105520ccc3c44bb18d321a54347885d10b6215c67a8cf919ee1e6c7938f0b0f321a8c64d822f17952e6e1fa83ef060a217442d885919f633f49c98c6e965b29ec5968a0e97332f3c67c4b95808e09c25a9c85b16a52cb63918b2c94f7217442d8a7a953b217442d8a9c96173a1c26c8e9491a72c2c4698ee896a72e645e68b9b0d422e52494cbd90d422f0a475c85b11d624a2585c4d509b23b824fac8051dd925fe3f18be091d7216c5858d0d12fd234e2678efc8e5b1cb434c88d310ae19dc42c89f50fee1cb434d869507f619b41fc82b504fa2d4c00185df11d6304c05480090532034a5a9c72d056a27d442b867710b21fe41bc87f707f6196c1f385df01ba23ac0f380ac96634b1c76149f58e5a1a6434d86950cee19b432d83f507de0f9c5a982b513ea09f4140800306f62cc419a81db13c602945df84fa9663000c34c869b0d2a19a432d8233166208342c78bb118252bf60a18afd0149) (ReplayFast.packedGroup 6 0xad4001827d12c602a2036c0650dc2365442b88590fee177c46a807f0cda073c32d84fb0cd20fd41f3858f066a1d4c366886d0e4a2cc2032c049039e217442c885707f619b432d83f910d60194281810d1b7a3ba477a8ef1105e01b444a83710f8e034477688051dca1b5c38992a10976234c5c08a0c821b0434371807f10b6012442e86750d8a21ac3e3822501ba1b1c36b8cb10cb619b40e780650a06000c1018011126a2292112c10d0dc60fd41f38335110d043632d866d039e0194281886b00920fd41f783e705162e3c245837b0502089419a822b01ba0432112c04910d60a2c32d866d039e0194281848b07f232c411283ef07ce2e3c1bd827f054a01f400180dd0e591f1e658807f10ba216c3638371140d0a2e024886b1962196c33681cf00ca140c1fa83e7115e0cd43e3886d051619ec33e8935119f0fbc1fa83070cc619b425f83f907ce3b1c7828e791dba3ccc79082f7092631823e3c65b0cda073c281804910b2198c7958efd1b9a234c3e3867b0cfa12fc78b8ed31e4a124c4028ce88f8f03740018049196201fc42e885b07f20fbc36286c706e2281c101822b002230dc3e348af80fe21ac024823904be32c4336866307f20fd41f783e7051619ec33e86bb097e0c1c49a8ec71e0a39e476e8f331ad23c8417b843f09263172452c3f907de0a947828dd9114a3682443c65b0cda073c03285030cd2163c366886d0e4a284a366c65b0cda140c7938dcd11a61c92032c86b0092073c03f866d0cc6196c1fa83e7056a1d4c19a80dd00060194371888709f6278c2f3406580fe1d4c15a8065027e1b32435c1cf10d62e4244ac67b13ea3b92443c07f10b6012442e86750d8e1b1433686690a7e4e84001841308d521ae49a8be28ffb267446e47c9895a0a923e3c2a504f91b3603f885d10b60fec33683f904fa029403780d300860114366472d926a3cac7638f371bb2136450b422580fe217442d866d0cd219ec25586c506e211aa101c66d0cd24e841014049844a073c03f885b10ae19b432d80490f66162439686e309f6238c191807f07f619b432d83f907ea0f9c15a88ef046e02a40f380df0006010c138800f01a51cb6024885b10ae01fc3d98589039e21641fd866d0cb60f9c396840f0fee238c1bc85df03ce13ec3cdc8ef06451e2623f8eae8e5b060c763877d1e65060e3c18182864700ac0138da883071dec75f404990b2215c02486e317c20124371893506460fbc1f38ea510d60dec14082b5004e3762032c2b505020fbc1f387c906f5012649a8323039e01fc42c885707f619b4334865b07ce13ec46a88cf0f8e21b445786e10cf21fdc2f181e9166201942c78537030624a403f86790cda19a4001804904561e2420a8468809301fc11b807f0cf20fe41fa80030e5a084c1388049000e283c3918b9a830701fc1fc83f504720504443800280cb0fd41f38725066a037429e818312521c9442e885b0f120194115879b141e1e5c5e947c780fe0fbc1f387c70ffa0dec37088950cf1233e0e79292912b01fc1fc83f507ce0ad43a980ad015209f411b83350276083c001804304e11c96392885b10ae2e62443c2131729019642d885700ca34043508cd68ffb01fc1fa83e7056a1d4c05687fd02760cd2396c85b10ae19b433480651a021a8c3508bd10e5a335a442c6d7054209fa436c8d3099a3702435c6e3039e01fc336865b07f20fd41f380df171e140c15a87530f9209f411b8003066a04fc106885e8f8f01fc1fa83e70ea61f1c19a485f84e2010c05247fd80fe0fec33683f9056a02a413c8237000601bc02180d28f9301fc1fa83e7056a1d4c11b8335121a076c57e80028f8f0ad44f14753856a08ea191c22300fe238c3a983230cea36544574753844601fc47189348e5b4e842384323844608bc191440f90b2215c3fc4323839e0a2c37086d7005a3ba47788ee31dea217c4178064851701fc33c4203881e11aa0e7c07f251a08bc03f928d11aa1b74336885700fe21743a6865b0e9e0af427e8203039e216442b8379165a1ff2117c07f11c50896755877d1dd9080e03f928d11c619b442b807f10ba1b743a6865b0e9e0af427e928d04063a8442c885717c23052101c203039f00b45f241838cda19a42088468821b01fc42e885b0cda19a436686c70cf619f496c846a80ff01fc1fa869b021a0fe4346826f04d2002400180df0d2e0f9c396808d0d260b1433b82812722235203fc65b0cda1cb4046807f0d2a140c086822d0d1e19dc339866307f20fd41f7827d0502073c06f8b8f00060834138800b000a13040c141cf8cb619b4396808d00fe1a54281810d045a19dc42e885b10b2215c1fd83ef07ce4e043e4837b0fee307446981cf000608941918a0f119e221a0e7c65b0cda1cb4046807f0d2a140c086822f045a1a6406e8537176223ac5eb407f8e5a023433b866d0cb60fe41f3807f0a060b1414081cf11a62c2c5c79390839f19dc396808d07ce0fe403f82c50502073c345828b06f2009c5c8428b87ce19dc396808d07f201fc16282812722009c74341cf8cee1cb404683e707f201fc162828104fa196c3368503021a0fec1fa8269039e1f1c14c820b041a033c145935327210a2e04683e707f20b1442e8e951d1e3a4c74e88950eb6308c0498a0880ff04341fc83f50d1209a4137800926a61a241fc810d07ea)) (q (ReplayFast.packedGroup 6 0x3d725b7c4cd08f52da631b84fa96a710ec21b4b2d9c3e38741fe4b0b918a4d8223ec493081211f42a185bd0a7d2c2633f826308be280c10e843505ce259a57ec0dd223523ce2e5888b11e52bde344867895df178c06f8540922b0a0c48a4ad583ce02b254ec39905b60ff253ec6930869211636c82c1108929ee00f8f8094f3149c3bb4a778cca19bc0fc81fd097e020a539c49709263faa50bc49709263f7a509c5b302d52846173872494171a3c5054a0fa5be172a506c6070989282e12a823694134cbc41f4901888e24023dbc5290f6d281e0078002940719fc131845f0d9127ee346843493eb0014001494388ce250a4e2c587186a10dc28f89c493c7150c29f49c5886e150422d8980937314fc29e857313011396272894c933b20043fb83970cc50cee1a9846e866f0cec1f083369323200c41687f68ab703642ad853e91d710ec475497192e214fa4c5c26900a526062e885d90ce125fe3ff866307be14124bcc53d12e30004210496fa54a10124b3c5210e492596202806912bb21cc4874957887210dc265843b12ab4abc23d49538016115420f494f8696080a4a6c44f0869252e34684530869252600a841a928f08fc102494380164ca24a0c51d083924de3468936927f21ec1ee493b8b7a11fa49cd347134124de2298436926b1b24362835d126716ac237492b8cfa19e2494c161000e016248cd2a708f5245e478883e922b08f410e4911862208f411c490d869e0cd2482c2510669240e4be88c510292406249840491ff02c403448fd8a4223f2475c8eb086923f6175877691f3091c10248f7859a0bba47ac2c3046d23c64a889a491d7132c23d48e3801a046246ec76511b71c743eb48d781aa304a426c5a3109906c616b81b091ab07c49a248d383e24d0a467c1f1270d23361d5937a837714640dd424990a2092203dc1f300f522de42892bc915f0d3c9b848ad8b3e312243ac5f710e922960f892e890e3167c438430390aa0c0a0c0c1f3030106962f981a48423214410848a190a62f2210bc855042d227e0f892e090b7216c9c447cf90a61f3a3e6c8530f9906b60f881ac835707c40d541a783e2069a0d4c1f1035106be0f881ae907b213c41e483f909e20fa41cc84f107120ee427883a817f07d405f40c183ea03023e5c8530f95204e4288812818f07d406340c383ea030a3b0c8550ec11da642a876882bf07cc0af415983e605620adc1f302b5055e0f9815682bb07cc0ae481590a2205240cc8511031205e42888168ecb21543b24895920a23d2447c90511b5223648288ac9117254c4a1488792a6246243dc953116d21e647b888e90e723dc43d486d928e2282435c947111921764a3887890b325c4499485792e224aa425c97111ad21264c0893a908f260449b482b93022452414c991128100be4ce802e904f267449f482592ca227a411c96511151f6e4bc895c8fb3262c4ab465392aa194a3ebc94f0ca51f564a686528fa7252c32947c79292194a1eec90107b9151e47f83dc805f21cc01741d583de07520ebc1ef03ad03160fa80c483b307bc0ec410b8c6a151a03cc07902150bfe42c82fe8f6f07f43db44d783fa135a358c0110d6101d60fd8074893b005c24e479b83ea2bda0c3c5f1030d1e2642a93b48eeb16bc9b547738a4a4d9a3b8c00f25b91dbe1aa931a81a707f406940d183fa03420dbc1f9036d033e0fe80ce836b07e40da41b383f206ca0dcc1f9037107ae0fb81ea83cf07dc0f3472d90ba1dd2392c85d0ee51b3642e87708cdb21743b7466990aa4a1a0b7c1fb02dd05a60fd816882d707ec0b5466390b220aa32dc85b0fb5141642b884a89ff216c3ec446f90b61f5a207c85b0fa90fee42d87d283cb07dc0f241e983ee07a21fcc85710910fd642b884687df216441443e790b2209a1b8c85910490c8e42c8822851707f4237422f84960f7447e822593022332101c3dd0ca64d2c48141cf91f20f720c1c3dd120a240a086c69309ee10e203fc0c9010901b606480a480cb141432c84fe809301fc42c885707f619b432d83f507de0f9c0e7804900ca29e42c4806d0dc2103c3fb867911c60de42ef867f03ce13ec18388ef021a38647558eed1c8a399c6de81bf05ee234c59d410d80da215c03286e110b21fdc2ef804900fe19b40e7865b09f6238c1f38a790b120fec207837903ce1e6a036ca7d00ca01fc0248a79039e19b4331865b07de0f9c08686e30cf219fc33d867d00da060c2818b8f0916123c1bd84c90a6e4ef413f41838dc619a433183f907de0f9c15a80d704fa0dec15280df0bc235642af853e821b216c032807f10ae1ed40248a790b12073c42e866d0cb613ec036810d0cea1b1c1b887c704560c8c1fd866d0cb60fe41f388ef0152079c06980df1cc504360368049196219b40e7865b09f601fc33c867b0cfa0434101886d0306233a101c6630cda12fc1f783f5060e21647958ebb1dfa39bc78b8ed31e4a0bdc249880518d104361f783e701ae23bc086818d06f501b61178065987e0194370804900fe19e433f885710b21fdc2ef866d039e196c27d867b0b7a365442e885b11aa01b406e810d252621b4101898b122208942b084270876008401386cf04be34e2112c8570dc221643fb85e30cb60f9c1fd81e901ba012403f86790cfa19a4331853d1826157a101c91f1c6e1e22086c3f907de) (q (ReplayFast.packedGroup 6 0x7ec729814d01c635d40a0830513ce2cdc5d08267045602946108e57812635aa729c011002a005c72b4e4b8022005c00a8e4b1ca6395e6b783e507ee0fcc1f68d7b03f60c146c182f51499394e6b783f303fa0fb40718039060a279a725cd6f07e60fb40fd8a3b01c60c145d04e4586a208e26d2c5231b4925661aa834d04711aae22387bf080e25643554e3b801e0a8c1104e3788be10d2719c67b15ed259624a89649c5f0b6428d8566990b0d2c2d2815d190a0312715c09307620762713c34f05ba08ac1374e2386961f2a70fc63b03d538762d785a7086d386632a86610a01383e34d82bf014a0f0411d4959a75a2562705c4ed0915381e34d8cdf087216a42394dff85c233846b48cde91eb1a5447a4dfb8d3219e26fcc6db09e2122a6fbc5ab07f537ce195823a9bdb21e44874de98c2206da6f2c5210cd9012611c83bf069a01226eec29904fd37661b886630caa180c28288009bab11cc21b42758cea09d410d4dd19ba2135426c92109ba3488c26792169a9f09441ab83511a9e086a47ec69511f9373613f8281052e0a446e2c2b306193706347825506a608e26d4c2991b5136f614d86830e2d36e6346867f0012098c10e829b161136ce33f8daf8d164c7a6d4c27d04fe32446bb4da585be02840674da185320a6c2644d9d8c5a1fd41fa4d998b6a16c424e4bb7878e2eda6cac39704fd364e371848b25ea364621a84391a2318a46884d8d85361a0c38d4d858c6a2e526bbc00f053230546b68d77044135f613f827d043a08846b983911af935de1c88d769b031b7413e4919892a24642044d7d877235de16e830c9ae708841aa821c9adb0a640078c1506aa08826b4c52b0e59359600482531aad35862da865a9abb1a54161823a9ab3181c1fe4d57843a0e6410f4d5384aa1a3c11c4d4f8ce608e2263c51d0a01130e26386610985350e14b8771001e0e6c1104d3f8f6a1eec2d5865a9a7318dc1fc47c989561f225dbc637176d34d61ad81409a5b096c1194d298c5618c42a04d21856a1b7434a8d059a0a035a68fc5df0a813476140839304f9346e15682eb046d346667d827f0dba019268bc25f046d34563fa8ca89a27173c1fe4d118b521d9a687c3530cb5343614f8d0b86ea09fa0c5c2a1110a021c0428395031600340db4d09895211441fe4d078d360a04682c23704fa0edc1a78cf69a070a0467b827c9a030f0409f863503d533fe36e82b70d2a33f467f83bb03d609f411d8237064a33da67fc6dd056e0a0267ec6390c761d5a67dc6e304fd33e605780a899ef0b8c1c9830c99eb095434786ca99e708dc1198677076e0a02678c24f052208dc33b827c99df38246a08ceb83fa07ec004825300a533a60fe81f719cb0ad40524c9d8d2e327253ac5e1032528ce00a8112935b07f40fb81fb14ea26b404a8a328e2b1c5438b839d0c1a0f9a671cce10a421cb427d806505da18e40524ce18a421cf4170872c99bf1a6c21a4cdd8e2a336e293872c99b30adc34a823a99af14ac3364cd58c6a0792669c5a7199f18c41fe4ccd8d22210c3d948fd8e9e1d5c47e82369997177c246496385ca258a664c0c9000a01fc041839f036d32ee06982df04f932de36f848c8f4f0d4c19d865b0f4e2a72659c7a9067532c606e85890a7932be1ae9324995b4d041464cab826a05aa1a2c3450f1a1f2a654c63307861ebc1fa4835895620d2652c5b906be05ba651c2ed01a532862dc816a8e6b1be439a8724993f05ac0b7811b0abe03742c485ff0a8132762c68438976b2ed40ad4ba78b72196a54fca37174e039454f4c978cfe086a649c2b71795324613e83b904fd323e30086070a7d322e044808305ca034254ec6d3263901260248a9c938b01244e249b9809226e24c0c04913011d9e0248766839701240e5467180924d421fec0490ce10c3602483fc86170c341f4830a990f1cb433682e1052b0a5413e4c83809209f411b823b052a0d3c1fe4c7998622e2a566cc7714ba03945664c6b82ea2bb2201c403080d245635489150de1317e276848e98bb189c1da937698b30ed441f4c4d8c4e0ed41014c4b95e62dc40b98cb8963f037c2f1819295032a045918177163d31260648054988f1b841bc827e988b1b9c3748bf0988717f40d74c41835a30fe3cd92b7115130f61a585a50f9a159c61cc71d130530de0029352975f2c3c5d7812314712f0e3708bc2986716341994c31998e05cc582407f800a01fa617d3470fa930ae34f868698531f6c3784c238bc2123260fcb5d1692049c5164b678fc22d9a35dc0530d76015260ec8110405305614c800f0439304e3ca883c98071e4c41e4be592f6266c41e4bd980122f625f1c1d50402194a5f0c5310f652f7e95b88b497b3094c10e4b3185fa081a328c2a109810126598865100912cc659887790f023afa5ebc6d70cf12f5636b8bba97a72f043b24bd18abe14f25e7c33504712f2e36b82a104f904ee09d81e6979323143e94bc386f20a025e0c71d13452efe1298236977b1b54259848a97771a0c33c48358daa122a3e2c2d90a360e3c2fe81f1132e25cc40b88190eca1da43e2883507b92ede3a58504976307d43eb87d5256e380c06283d702bd2e760da81b90736045a5cdc5ff0bcd2e6600b841c972b0f140f44b9180a20d6c0b74b858b5e169c2184b818bc6037c29f4b7d85be034a5bdc01f0052) (ReplayFast.packedGroup 6 0x165430e865299a71b8c245435986b2196a619c2e501a53086255848c976b1b7415e828097434e346888a7c96d71b7c270848e966f10dc28f843896570e641824b138da62002568c48d0a3a123a55cc00b08352a9608585ad026e0f840b542b988aa10da157c2b9055e0c32538c4ad091122e632b8659117129be141836304fd29b636f899c94d71b84140880105720af42824a698a3a323c2a08cd30a7d29962aa932894bf1b6c247482390462302526c8350c561232523c68b1255290e34684530cfa1b22518c289040928be1f981f707ca07ec0a08c330285281602d89ff80aa002413449f78d2a0adc3a849e783fa07ec0028054936b07dc0fd8a31024e2dd24d5c66f0cca24ac33c867b099120de0fe81f7014d1fd633581fd0cde07ec029805b001611a2325c1fd03ee13b405345538bbe39643bd8e50884f08fc64c41a99a8208fc704419183ee07ec06e8552806b4d94134402f835607546e488a2801b19ac0fe81f90cca07ec4f38035001a00bc4da89ab03220394725419183fa07dc01789c103f626ac0fc89b5006a0014006800107ca34ec0d4864b0a62109c4fe8ddb0bee167c0a0879f106e27dc0ea8ddf0c4e06443fa8a0493ef07f40fb89c103f226d41f2817313ee1fd45028627003607624bbce0305dd20de45888b325ce380c0d783d302b51fd63d78d9c8f3f0f2c1e68bb5035d192e0fe81f7138207e44da8193140205d46ef4427805e109a2a8c627076a075a213c1fd03ee27040fd811f135506a60fe81f7138207ec4d5814313fe048c6ed402f806a0014006802f1a7600cc01a800d005e001469d800103ee07e40fd8a21145e06a40ba8a6d0aa217dc213455183ee07ec5348531028600746ed4427806a003401781a902e207ec0fb8a2f03f228840ba817314ca1e7c536800f0fea15443f8842714de265c455889e8aa300d4007800d005e07ec0fc8a2103ee28bc0d4817514da05c40b98a650f3e1fd44bb83ed0cca20dc1f78a6f113e229c4548847256e1544325827314860b4404780c292ef07ec0fb8a2f03fa029452380931b4520de0fe86650966062a3fac3f307da19940fd830f149a177c3c883e714dd1e7e0fd8a6d03ee28bc0fc8a210cba19942f387dd0fea1fc45388a6f0c4e0ed444f88a31156266c4cb883d0ef2109a0d4c1fb03f2288401a800d005e00040fb8ddf03261e7c2fb81a88f3f07ec0fb8a2f14d214c40a18a6b0256376a0d4c1f703f2000401a800d005e377c0c985e3001e0fcc1f6866503f606a418783e7149a1e4453741a9805e07ec0fc8a21035222a495b88a7108e228c6e481f7145e154431f864b0f3e075c1e780c28f3f07dc0fd808f145d109e3ee87f114de04961c78814805f00bc4f38035001e00340fd81f9144219ac332812501d2157c534412587e60fb40fd830f149900be01a800513ce00040fb81fb005e35340a68e13028604946a6814d1c263a0401685871d9104960fd81f702820cbc048cea70f023b62017c001006a003c00680050122297c09280e501c6101c484890f252a25dc968820907162ae400081fb03ee00e401a80051a8205041888143001a003c1f983ed005e023c552402f8ac200e46a08d2305aa0d1c0fe81f703da34dc05f80a710fa220458384cb1c060f740ae85a5005e00b46a8858d09ee358c6ad88370f3d00be213802e957300d4006812501ca279c33581f70cca047c2af8b6a954b0c1459b4125800200d4007800d000a297c01c809107e607e41f681251a95297e04883f303ee07e41f683f703f6395c5458aa504ce297c115814115a2048418281f915820bd47084a5f83f207dc545809107e607f41f680a51572024c6da8125860a0bd4560409187e607f40fb81f907ee07ec6a3814d007238240a0809115162a94133822b014a049455c409183f607dc6a3814d1c12050401c83f303fa0fdc071809117422cdc133822b014a3084092c0931b5902461f983ed060900d60fe81f714be27040fc8a8b1b1604945a5803514762c4c1158b2b014a02446b54d6f874e0f7252fc001006a047c6ba81f903fa297c4da8d8b1b0607ec0fb8141065e366a52fc00103f607dc01a811f1aea050418889e71b0e0fcc0fe83ed07ee0f947298a3b011e00cc6b58d33014a002402d80071af608ac6b78a5f1afe231c1144e5b860e045252fd2a510c2101c0738206947707f40fd823d0072016c699403583fa07dc0fc81fb135628845178d8b024a394c52f8a470456016c51d80351a65366e3c08d9a824b00040fb81fb062205046ba81f703f604a40928a2e9caf039407184029b1707f40fd8d7f1b16016c00f8d329ca707f40fb8e569c97157c4fe4bad83fa07ec5d68a5f007227ba6c5cd7f000207dc0fd8e4b1ade362c18881411aea0c646c14d8b847a07f40fb81fb1b1626ac5178e531caf0a9c04980a51ad5394e4f38d8707e60fb41fb83e5003e34cc0048d7b0452232c46393ad10c2101c07482069b1708f44f38d8700020fcc0fb83ed07ee0f940fd80e501c6100c6bd80091a6605346ba81430b0e00b46c54e4b87e60fdc009800704cd279e00083f303fa07dc0fc83f703f6005c0058011002a35bc69989e7136a2a2c510814d007235d4552814104ce08ac0528e571571279e00580111a66279c11e8e4a93cf002c0088d33002a35bc00b800107e607f40fb83ed07ee)))) (q (q (ReplayFast.packedGroup 6 0x1c94582871f0e7a1cec5b68b77021e200428c862307de20fc74388f0983f15bc0b9893d03fa07dc4e18383146a19ac0f682ef07ba380c5838b0316da307c6578b88983f15bc0b981f7146a07f44e181ed127a0e0c1778e0307ba2c1c5818b6d160a2e1c0c1899907da1994331856f070605cc05e81f703f23a1c5c58211102a1e343748b410ede2a02582c66f07ee1b043bb4b038076146456dc15f12ef066c063493d83ee21544298b871cfe2e22409c6df0cf115be0fc83ed0cca15bc3318b04901f00e416a897702bd202601884708adf07dc0fc8a95075207f44db8a350cde200c1c2856f16060d2c2d288090ff6203c34f881305a20b2c16c8ab115762c0439d8a10902716941a5885103da060c4c387850f9d203e401834b0b4a20243fd885103f207f44db865d03da19bc1fb83e50eee2c0416c851b0306261c40787cd25ca1e4c38f8504901f26640fc83f70cde1ddc58088030ff602f40fb86650d422bc44078813102e1e2c2fc8afb1896102c73d87fe901f07e41fb866f0eee2c043508af11332261c0fb80bd0dce312c40787851029203e2d2866b0cba07e4337866507ca203c2fa8e2315f61e4c2058505097e11a42758a5e901321440fc81fd136e07dc54a80bd0cba07b433783f707ca3c7c40483f5021e189c49e869f0eee2c0416c875b141124f60fb81f9152a189c42881fd136e07b449e8b0105b2146c0c18203130e203c3e7493d83ee07e454a862710a207f44db81ed0cde0fdc392871f107e26844d289a7268e060c3e782cb101e2aec4a8873d0a1e2be2404c85103f207f44db80bd03ee07b4337879310121a7c3e6897b130e266c0c182d105960b645588abb1602284439d871f1076043a404c793017a3c7c42881f903fa26dc0f6866f07ee1ddc7898b0105b21a8c3748183154e2ac44c383450ede2b1a2b7c803146a19ac1f9856f0ff6196c05e8f1f03f207f44db81f710122c0437386e918962ac447d8d67007600e457886c3154d23ee0fe866f0cca07ec40686c308ce4b5c029480d83fa0fb41fb81fb00b601541318ada901307e40fe89b703f639fc35e8aa70b7f016c01c8d668adf200c32e83e50ade14141fa86d90ffd15be40181f703f22a5451a80bd03f61e943d18ad7028e048471883218dc21ffa05ec65d03ee07e41f6866507ca07ec3ee83ef11f60fd419087a50f46051c05e8809146a15bc0b98c3115fe16fc56b456f83ee07ec0a3866507da1f741f78b8b169e2e0c093856e901307dc0fd81470cca0fb43ee83ef16be331c6608c890b7f04b42b7ce21100a38a205ec7dd0cba0f941fa879307f219941f683ef03ee07b40fd85bf0b8a0d941e88c6b10a202f40ba880b183e2d742cc87d5109215ba05ec85103ee07ec0a381fd03da07e454489b3159e2b94090833f075e16642b78e21127a262440693a5039e1f1c05e815c86cb07dc0fc8808864323ec33283ed0fba0fbc0fb81f906420d94404c17902ee1f9454d43658fba19741f283f50f260fe40fe81f91d160d94404880b02ea26cc28d850f15d21ce4570480987a216941a5866507da1f741f78c6b10a217142df81fd03da07e433783f7185e254434f89850eee1f2c4048203143e05d44d982d915d1287e0fe81f7137e0b645b043658cca0fb43ee83ef18d60f4432e83e507f21c7c1fa8793143e0d92745c1f703f22d8c0ba8aea98d707dc0fc8c6a943f07f40fc880b02ea0ec44d98ab70a361cec574480b83fa07dc4df851b0a1e2d8439c8b5887a307dc0fc81fb143e05d45164365879e0f341e885c50b7e07dc0f681f90cde0fdc2d28c2f12a21a7c4c289730eee1f2c402876516c205d457443218fba19741f288fb07f21c7c1fa87930cca0fb41f781fd03ee07b433783f703f60c843bb8e8306ca2d7c4fc8cc714ce33146618851071e0d2c2d282d90a36202c08493a5030607140e08ab58f36066c0ad436583fa07dc0f6836506d228d40b98b891716270c55a8b869d0707f40f681f903f62b9c5828b03136e2894580836506d22ad6428834b0b4a0b6428d81831017261c4ba87cb100a1d92190c7dd0cba0f9447d83f50f260fe433283ed07de07dc0fc869f1d060dac1b2836910160c84476cb0302e62e22190ca350f2607f40f681f910a60d2c2d287cd12f6260c4c388ed0e3a060c7458c2f1d1e05cc3128621038626dc57c8aff06420b2c3a587af15693a3e38f81fd03ee270c71782cb170e1cec5974e8b8e3e07f40fb8e8b02e6270c717850f170e1ce45bb4e8b8e3e07f40fc89b71c5e143c580873915f1202e33283ed0fba0fbc0fb81f91d0e2c14403880b1e313a1e0b985fd171528d60fb81f903f628d40b98a24985f214c1a585a5185e1f32741c71f03fa07dc0f681f903f62d7c4fc8cc715ce299c66288510bfa0d2c2d287cd1306261438e8e2f19861ce465e86250a1e254273fc66f07ee39e635f877691f707dc0fc88fb021d39de06292b70a8d23ee33283ed0fba0fbc7398e6f11f524fe090833f127e0762739c1f703f21fa43f18c789cdf07dc0fc87e118d731ac5b240f581ea05aa736c4ad002222ec2468e0b0ce21072735c6df0bbe332c29c86071ccf38741fe4e5f81d21022729c7810efa46e2725c3c70e8e0b1434c85049bbf0b6c1524dd58c0a06da6cecb371ba9366e2d9816e8ea31b743a84d8b827e360e31a81e69af7) (q (ReplayFast.packedGroup 6 0x2d542b7c6bd0eed049616381f703f2051c54485f103fa26fc1e881ed0cde0fdc4a887d30ca6265c46892e702124e940928b610eee39fc35e8b1116aa0b541a38b02824b0b1c0fb81f9028e2a242f881fd137e0f4405e866b07e60fb433786650eb20b6409286630cb611bc635869f0d16084437386e916ae2a042b78b5b0d922cd41a18301160601744348b548d9307dc0fc8a89071e07f44df83f307da1b2402e8c43018e038401c830f04162c42364c3ed0cde19941fb82a5099219fc105840b0d9115be0fb81fd137e07e454483ed07ee03943c8889f166a017415281ff04162c4401c8347049904960fb81f915120fb4332812505df198c5b2414787da199433187c103fa07e41638175136615bc574851b05b207dc0a3810f109e0bbc30d83d1017a07b463587fb0bde3c7c79486e90dce1d6c5568adf1e261f0c745834b0b4a080c4a88811130a1f3a3e1c1fd03f226cc47d8d67007600e456e86c315451f060fe81f9058e05d44d9856f15d2146c16c81f7028e043c42782ef0c360f4405e866b07e607b41f686650e3e20fc4d189a50e3a159c34f85bf07de31ac2f789510b4a196c74545bf8db220022b7c1f703f2051c087884f05de07f416381751366186c1e880bd0cde0fdc0fd87250eee1c7c34f8e23107e31ac3fd89a1134a269c2f78f1f268e15bc7458e7f0d7a16fc551456f83fa07e44d981ed069616943e789511022143c0c18ae105961cf455b414785de07f40fc82c702ea26cc30d80bd0cd60fcc0fb81ed0cde0fdc0a38ae90e4a307c39c8e23156e2b840558aed18d60b2c049850f1b8e375c42888431ba611bc6e78e8b0f821f0c60e414783f20b1c0ba83d1017a19ac1f981f703f615bc5728c311d1639ec6938acf028e0484718884308dd30c60fe81f902ea26cc55b851b10aa186c1e881ed0b4a2bb43e38dc9023e38aa572c65d07ca2b922b7c2ef058e19741f2856f15cb0fe41f686650cc60c822b7c1fd03f205d44d9851b10aa186c1e881ed0e3e1d2c570809515da15bc7458e7b1a4e2b3c57281210b3206222b7c5a50add2bb60fc83ed0cca17bc3318aec8adf07f40fc89b30a360b6442a866b03da19bc4a887c70ca625cc49881090ace137c062869f0d42108c018847115b90bbe0fe81f9058e05d44d983d103ee0f3c1da81c503820ec41d7810f156e2b3c60f8e7b15d23a2c28d803319090b1e0fb81f9058e2d7c74e8cc305de0ed41d8810f183e30b2177c1f9058e2b9c0fb8b5f0cde0fdc74e8cc30e4a388c618838f0bfa1c7c0fd8a6705de33142d2834b0ade07f44fc80bd03da3a840878627107e26944d389510306143c1658cbd0e7a30b2750c66f07ee1c940fe89f903ee2d7c0f68c1f0e7230b465e82cb0c4a143c1014c598c4e3162481c9030f9d3a760fd82c714ce0bbc662856f03f22b9c0fe89f903ee2d7c0f683ed0cca31747504ab5956a146c16c820307ba067c0d18b070ec61e6c0df815a956b0b6455a4c5d85b216941a5838f18ba2ad60e481c703860f745838763156931761c785fd0a360b642d2834b0406194c0e281c102121e6c0cd807a85df15bc16381fb14ce07e457381fd13f207dc5af80bd0cd60fcc0f683ed0cca0bbc1a3833f1772322473f8e7b1986043c28d866308de32bc6188793196a17f42d18c5c8adf0b1c0fb8b5f03f20fb433288511d410bbe1638eab1d4a15bc0fd8a6703f22b9c0fe89f903ee2d7c05e866b07e607b41f6866507ee0f749b082ef160e2e244628225196a3a745dc80390cc6196c618869f0d7a17f4108824d198607fc28d86e9018e301c02e82a49d3b0b1c7558ea50ade3a72755c1f716be07e41da83af021e39ec6444ea583f20b1c57381f716be0fb4332838f1d43198c6184e9d83f6299c0fc8ae703fa27e433581ed07ba2e246578cb497131d8c58385a3160515be0fe89f905aa0b645dc8e7f19850b1e05e81fd03ee07b40fc8a350ade05cc1c189c3058e18fc32685990b4616945c18b6d171224f4693810f1d263a540c182d505b22c645828b869d2b19ac0fb8347195e2c62749c66b07e6269c73bc83d0f2611ba693c66b07e61e8c237493d83ee07e41d283ab169e1cd673d810e858f07dc2b7817303fa270c1c18a35017a0fcc0f681f907da1cd458c803905aa0d1c49e810f1a4e2e1c42a851b12ee0e945a78e7b17121a8c1638cd1018e038407188811682089404581ff061d0b1e1a382d5007207dc0fc83ed07ee017402f819b1502057c152889703fe0b1c0454977868e0b5401c83dd101e2c1c4bb4d2783fa07dc4e181ed0cde0fdc3928739183e2ddc0558b2f0a1e226c1d38d271ced24f651a834703fa07dc0b989c305aa00e41c181ed0cde0fdc42783ab101e060c1ee819b134e2c1c06386410a3620fc5c3871f0e491cd60fb856f02e607f44e18a35017a07b40fc83ed0cca24f439a83cd067e0d2c5a78b891cfe2e1c28d8e7b021e3a3c3c987a91706187c41e89a512a2198c7434e8f8cd60cea73dc66b0f4a0cea39ac56f02e607dc05e81f90e6a0e9c1d283ab165e2d3c0878e23171633043a08e7b0cba0f943ff83f49cf707dc3c987a517121e141244cc18cba0f946604e2387da19943314cc186420fe260fc66f07ee1cec39247358ade05cc49e81fd03ee270c05e81ed03f20fb4337866507ee307c16882cb05b22a045978b870e6a) (ReplayFast.packedGroup 6 0x1c7c112810f0b7e0eac1f7883f1536268c4cd85ef0e3a1f1c2b385a50d3e196c54c422586761c7c0a381f9058e01f40bc81fd03ee05dc4d7808b152e146c42a81ed07da199417783451c5e25cc1128950868b0b1c03e817902ee0bbc19d814703f207f40fb89af01162a5c28d8855017a19ac1f981ed07da199434f856f0f26210c1f78f1f153617bc37487d515024d1c32d8a990d460d1453f876f150915be34f856f05de07e40fe81f7135e146c16c885503f62864335865d07e60fb433283e507ea13fc36c8a9906961a843518a8b14fe1d043648785044b17bc112478585de07e40fe81f7135e146c16c885503da1f5c95b802301891d0633583f30cde0fdc48146c983f207f40fb89af03f628640f6866f0cca057444b8e03256e1f5406385ed0bd601745468869152115be0fc81fd03ee26bc34986950e8e1d1454180ab151e025c6dd802d1b610cee2b78677028e07e4163807d02f207f40fb8177135e022c54b851b05b221540fd8a19017a19ac1f983ed0cca198c5728a9b0ffe043c2f783851e3e3ca41d5875b06763c4c2d2868b08de2a622b7c14703f20b1c03e817903fa07dc0bb89af01162a5c28d82d910aa07ec50c80bd07da19bc3328663153617bc1c28ae5021e1fec1d58f1f1e521b9c390875b151a2a3c789833b0b3e168c2d28a9115162a6420586b7097e120c33c433b83ee07ec0fc8a190cd607b43e3820313360cfc1a5883d150e2a643c9833a85df07e40fb81fb143216642d28a931a4e2a620a3c2c700fa05e40fc81f702ee19741f6866507ca185430c86171526043c547879103f20b1c03e817702f207dc1f68665028e0e14112c6631535051e03e82c702f205dc0fb81f90c32043c30b8a8f0e962a0c1d387450e7e1c7c0fd8a190c2a2a4c6938a99069607f44d7808b152e146c16c80bd03da4b943508a8b08521b246548ef3047600b4751408b858e01f40bb817903ee07e433783f70e4a022c30c8617021e1ce4547408b858e01f40bc8177044a051c0fb81f90cde0fdc39287771c462a6c1c285ef10a21a7c0fe89af03f6286405e866b07e607b44a886530faa265c46893a5105620540458a8b007611341ff82ef153239fc237805b1ace210c3fd42ef83ee07ec0fc8a190cd619941a5878b02be4ea4548408b844a07dc0fc866f07ee1ddc7118a9b0d3e07f44d781fb14320fcc1f6856f160a2a6453f834b0f1a00e416a808b150a057c0ff80e1061d08960fb81fb03f228642d185a5151615bc54c414780fa07dc163817902ee07e433783f70e4a388c54d838510a21c7c0fe89af03f6286405e81ed0c82143c28c8a8f1516049439e856f021e2a0c54c83ab05960d2c504407d858e02f40fe81f703da07e41f6866f0cca0fdc1e88147151226fc112807d1d160d2c17786410a36143c5b08b590e4a049439e86630e3e043c5948c6b07660b2c1c78a0885df0b1c1e8807d1d1616941a5822503ee07e40a38a890be207f44df80bd03da19bc1fb82ef021e18644a88653134a04249d287410e4a1c7c41f83cf160623ec5aa8039160a2c423a0c2c707a201f474585a503da07dc0fc8147151217c411282ef021e18644a88997130a26941a580bd07da19943c287410e3e16fc41f883907de0f2c3df881518d51e163ca87cc8e8307dc0fe8147137e0b1c1e881f9151201f474585a5044a17c40f682ef021e18645b08951017a0fb4332866303ee07e40878c6b0ff61f143ad8f2885df0b1c1e8807d1d1616941a5822503ee07e40a38a890be219740f683ed0cca0f944088951130a0bbc28287930f96198c3c28c6a85df089416383d100fa3a2c2d281f703f2051c54485f103da204432993a5021225444c2834b03fa26fc33783f715b62d641778777183e1a7c7118b290f9e31ac16580970f162c0c0618b5b0f822d52177c1f7028e2b6c5ac871f044a0b1c1e8807d1d1616940fc8a890be207b44088653274a04243e3893112a225cc1a581fd137e19ac1f9866f07ee2d8450f82ef0ace2c0c47d86a316aa00c4588827108e611c434284230d26137c04b8b290e8219e256dc71f044a0b1c1e8807d1d1616940fb81f9028e2a242f881ed1022194c9d2810912a225cc1a581fd137e19ac1f9866f07ee049439f874516c2287c177856716061a8c5aa8b1111f6240e018827125ee11ca47dd3a502122b6a408c2c703ee051c30a861716ba2d64408873f0e960a0244fc1f7085213ac5aa86a11ded1b261f686650d91204632e83ed0cca0f943c8c50507f21e443e1c65d0cde161427d47918dbe1b2633187fe85df1a7c0a38a1f03ee2d8416383d100fa3a2c2d2834b03f22a242f881fd137e02f438f86891c4638bc635897312d60e3c58388ab118a240c108878b0f1a1b9c3748b5b166a2d5c3648a80824b19bc1fb87390e4901f611281f7028e0b1c0fc879100fa049430a861916ba349c087422583ee051c1f6866510a20bba03ec1f7028e07e416383d1017a19ac1f9859f0b32168c5ad8b5d16aa349c08787c10cb615bc50f81f716c2349c3c881fd137e19741f6866f07ee07ec34f86c3162200e41a380c711022c1c1128973049a159c0ff871f0e422d6421484fb0dc633ec400848d054a359c03e80528f8307dc0fe89bf03f22a24337866500ba01844348b568adf19bc1fb856e8f2307dc0fe89bf0cde0fdc28d851916c2))) (q (ReplayFast.packedGroup 6 0xc4205883908e61a7c0c240ff8f2206840b981f716322db40fe89c3070601f4372866f07ee18f40e4876510721b0439680ff101e205c05e87390e76226c5bb40ff83fa07dc3c881a102e6270c1c18a3500fa1b940fc87070e0a2a045b8805f051e03fc72b84a0839318f404681f70f2206840b981fd138601f4372865d03f219bc1f2871f09b62ddc280850308ea1b54214842b1706187c08783f90ffe1c2c5b88061093d068e0f681a107064d840dd81831332151c38e92b703fa07dc3c88173138601f4372865d03f20f940d180c30c7a017c0308a8118961c44384880f1072205c36487dd017a1c7c1fc41bb83fa07dc3c881a102e6270c1c1807d0dca07e428a851b189620e43848a8100be32b20d1c54704064adc0d180c2834307ec533838f0f8a169442981c9034207f44fc81f716be1e4403e81ed07da19940dd8cc318ba0b6428d8ab5198e07140e083b1075e0f9c6428c2d0f821b4c018803900762ee465a93651c4d06ee0fb8b5f0f2201f432e81f90cde0fdc1f281bb076a0ec40878c2d0e761cb41fc83018a0a1a2c54e41bb83f6299c1c787c50b4a214c0e481bb034207f44fc807d0dca07b40fc866f07ee0f4c34f872d070e060c1808999180e017c6cb80870e0a203c2fe8818870f07ec533838f0f8a169442981bb034207f44fc81f716be1e4403e86e503da07e416882cb180e30b41c387090e76203c65c810f0bfa206428a862717910f4e42986e5116e1f3c66389870e0e060c1688c06871f07240dd81a103fa27e40fd8a670f2201f4372866b07e607b47558d2f0cb61a7c0c28cc310b61af45dc805b0072357a0e4c1fb14ce0d2c3e2833f0f820d1c5dc83d700fa19ac1f983ed0cca216c3d38cc307ce0e3c40741bb83f6299c03e866b07da19940e48cc707ce06ec19f834b0f821e9c3e241bb87da07ec53383f30376038407183d2837707f44fc882f180e0b440d081fb14ce1e440f681bb0c9a19142d280ff0f8a22ac75583dc837701f41f686650392331c1f386d303fa27e44178c0700be0b440fd8a670f2219ac0fb81f90cde06ec65a878b0c8e17ec2fb8cd1189632fc018803908162ee49b284728f1707f44fc81fb14ce20bc60381bb196a017c16881a103ee2d7c3c8866b03da03fc16788a7115600e47018bb902b632bc0e087c510a60f720e4c1fd13f220bc603805f05a207ec53381f716be1e442fe88ed0f8a16941a581c901c222940e0879e839323b43e2878b197e1e3462d81fb14ce0d2c0e481fd13f220bc603805f05a206843c8807d0dca19ac1f983ed0cca0c3c2af81ff08160a3c65a8b8911b123b60fe89f9105e301c168838f198621440d081fb14ce1e4433583f303da196c755885b0d7a2ee465a834717120f720e4c1fd13f220bc60382d1071e330c02f81fb14ce19ac1f981f91972021c0e487c50cb6216c35e8a3b177107260fe89f90a2a20bc603805f05a206840fd8a6703ee2d7c3c8866b07e60fb4332878d0f1616941a58c5b197e0724070830f0abe07fc1ff9336839317f442888a503922352417c1a103fa27e40fd8a6703ee2d7c3c8807d0cd60fcc1f68387101e21442fe830107ae0b5416c8bb91986216c38487c519721e342d2851500c2316c105830f01c206bc46a88a70386380c0ad4301870e203c2fe81fd13f207dc5af807d0dca1974337838f19861c2465c851500c20c0495b88570186127c0468093012a11d46168cbd0e7a1402180c1fd13f201f41c3880f071e330c3848cb900c206840fd8a6707e60fb44548103060203841e9c30918b50e3e2fe8851034207f44fc81fb14ce07dc5af879100fa1b9433583f303da07e462e851b0f8a196c755869f0f1225cc4ba871d160e060c417833f17721f046578e7b196a043c2d186270fad0e1e0d081fd13f207ec533807d0e0e1c446618cb900c217ec1c388a9035e03841c780e318b50e3e1f983ed06110e1e0fe89f90a360b6403e86e50cba19bc95b88570e3a1e6c24f8765011a135423a871f0a0232f20d0c79100fa0f4c1ea838b03420e1c0ce838f180e316c6638707198623b40fe89f90a3607ec533807d0dca19ac0638cd1160e16944b987c50ed21a7c1ac48ed980e01f437e8c5b03fa27e40fd8a6707e60fdc018803900762ee465a820b26ca09c20c2c2d90a36061246ec1f903fa26dc573879100fa0b4416c8ab10e0e20e246dc51b11b61e2241cc1f703f22c040b98b86902b07dc0fc87910cba0f941fa810f0cd60fcc27f8a3500fa07f40fd876b0d7e1af402d8839102a00e401f8a00907307dc0fc8aa702e62c62417c039068e031c0d08182902b359c6b1882f1ab5204636892f88f8b1e443e28cc4901f1e440fb81f918f11f961d5883c8f9705cc56347c583ee07e447647c18f2207dc0fc8c89169205d4567470b8da61c2a3cac6d31c651e460fb81f9032a0b1a3c2c5850a811dbe719865a8e831b4471946e989e2297a364c2d90ec916fe37a86788adf0b6428d88dc87df16944a743458daa12cc246433b904e172a177c03b180908961a3880e80fb07e433281f7032a01f41f686631ca20c8411242c79ca21df471e42258ef639620a3c34b0b4a4e0a05ec0bd0fca1f8c5c640bd96ce2d7a045c0e1035501f633583f303fa07dc0f681f907da19940fd80bd058e01f40bc8177143226bc0458a9710aa0b6428d81470676) (q (ReplayFast.packedGroup 6 0x2a2c16c851b0f12168c01d8973160e221c0628027089503fe0fb81f91d1605e454c40bd8cd60fcc23740ab8cd60fcc0fc80ab10b62baa055c0330f2219ac1f981f703f205e442d8a9880671e4433583f303fa07e405e8ae7136e00cc16a82d9154e20e4055885b0f8902ae03e80bd00661e440fc8ae703fa26dc16c883901560b4455887030df20b5455382cb15760f5c0fb8a9503f628941f983e50b4a03fc0ae811d0242048c56b8aff04560ce43d8867881ff02f401988dd101e07e40fe89b705a22ac403e879115ce0b6441c870915e617e428a83d507b607dc54a86e503da224c70188c50faa205c31280ff15f102de0df81c7142a0572055c1f903fa26dc16a8aa705962aec1688ab103f628941f9866f07ee00c401d80b9016e2bc4360827104de1cb415182c31ad500ce03e81f9017a00cc055808d03ee2a540fe89b701262aec04a8af9051e068a1b4c5a506963852147c65d0cde0fdc1f2874b1c960fe428081c98e161b4c24640ab80660fb433280ab0fba0f9a055c1fb03f202f4512803303fa26dc0558039154e00ec578803100fa19ac1f9866f07ee030c3699365034311c413782710d362eea061c3ed0cca0f9a055c66b07e602ac1b481f903fa02f44db81a103ee2a540fd8a2507e60f94642811d02420cd456b40ab83f207f405e89b70342031443e899b160e2b9c0fb8a95075207ec51287910f2602ac3e28c850242048c0e18ad715fe20f43d7810e815700cc0fc80bd15ce07dc54a83a900fa07b405581c907ba0e0455886fd0e1a030c0d141c983f202f4573879100fa07dc42a884f1a6220e408786d30e02030e3d08678815707ec0fc80bd144a0cfc56b8e7b034500ce0d081f9017a2b9c3c881f7152a0ea40fe89b7039218f405580c3021e0a3c01980c510fa0e0c4cd8c02806707ec0fc8a2503fa00cc4db438383f202f4573880f070a21440fb8a95075207ec512866b07e607b458383dd06960da623787c4851f030c3fd81f703f21e440e480ab017a2a540fe89b70cba19bc04681bf012a38c457c828f0322140a147c0bd03f207dc54a81fd136e025457c809315761e44061810f039202ac0d08ae700fa1b9438f873d18b22f4c41c40c383f207dc05e8a9503fa26dc0618af9051e024c55d874b19810a3e05e81f901862be440781c90bea2bec0fb87910bf2312c31e8ae7070a21440d08a95075207ec51281fd136e07b449f8ad71cf61f141a5854707ba4adc43d80c503b200c401d812315e22bfc2148774818707e405e880f039217d457d81f70f2217e4625863d15ce0e1442881a1152a0ea40fd8a2503fa26dc0f68095127e2b5c73d87c50696151c95b8859018a030c018803b00ba2bc43b9877508ea108c26e40ab901e07dc0fc80bd152a07f44db8ae70f2219741f287dd0fc6201c07f810f15f20fe404a8dcf057a02aa0e4c1f9017a2b9c407838510a206840fb8a95075207ec51281fd136e1e440f681c90fc6043c07f8af9012a189449f83ef15ae39ec3e240ff8fba19741f281f703f21e4440780bd15ce1f8c08783f50f260fe438f807d0cd60fcc07f873f0ede3a0a0e4c1f9017a2b9c1c2885103ee2a541d481fb144a1e4403e86e50cd60fcc0f68817131a26644cd8183067e0d2c56b87c51cf6043c3138e76834307e405e8ae703ee2a541d481fb144a07f44db879100fa1b9433581ed0c9e191c28a851b0a1e312c41c8af90e121c144078ab301fe205c4cc8183068e0cfc1a58aa715ae1f1435f8d0e81ff1e4432e81f703f20f943ee87e3017f043c39c83f8817b1e4403e86e503fa07dc0d08a3502e6270c05e81c901fe0f341b4893d0f8a1694147880f1d0e08444c989951c064adc1c1815f02ba066c01180be87071e440d0817303ee07f44e18a35017a072407f83cd00fa1b941b4828f1d0e203c108899717122db44ca871d074e2cbc1d28b4f006200e458c8e270d3e1b043c48838851f1e440d08a3502e602f40e480ff127a1f142d281f703f20eac08783a7165e0e945a781fd13860e0c03e86e50cba07b4337828f1072146c1c38a810e221c345b880610bf60f4c4b98b07125a2544061849f09a6023423a8b770e9614021e9c1fd03ee270c28d865d07ca1b241c7c71f07f214143d6931e870f146c02f828d11b24d04583896b018e1da401880390d3e389c58c428f8cba19bc1fb83e50e021cec39683f91b5e14120e4c1fd03ee1e440d08173138601f40fc885510a220e45c587050e0e2dc404380611a4902f60fe81f70f2206840b989c300fa19740fc83e505a20b2c16c8a81165e20e437c8707017a06ee39d87ff07f102f60fe81f70f2206840b989c305b220e403e81f905a22a043848b7100c21c1c40787fb017a22146cf40ff83ee1e440d08173070628d40f681f907da199407f863f0b3216942d18b830f8a2db46938e95021e060c74987dd07ce39ca07fc1f70f2206840b98a3500fa1b940fc80ff067e0d2c5a787c51cf6043c0d1880f1d0e1fec7398211132e26344cd81bb0c3e2e0c3d48e8e837707f40fb8791034205cc4e181ed12a2146c41e88390f2620520d1c07d07da19940cfcb1307cd03fe0fe81f70f2206840b989c3070628d403e86e50cd607b40fc866f0a8e060c9b083dd1096215c38e899925ce1d8c5c48b6d037625dc0d180ff04063a1c2fd819f0bee312c0af8b7f0e0a) (ReplayFast.packedGroup 6 0x7e402f8175136602f4574851b10a6186c0f68653021201f437288db0d3e0d2c0e38aa305b207141d883af018a2adc3e080311c4d02fe05585a503da00cc30d885312a2265c1a5879100fa1b9432e81f703f20f941c68817189a1f741fc810e817b07f40fc80330f22017c0ba89b30c3602ac1e8834b0b4a214c03e86e50cba07dc0f683e5039202fc55180bd0ca61f5c4a88109274a215c4cb824b155a0b441088adf0e0a055c6358ab30fba1f84101810f07620fe439d8ab6849707240fe81f913660f441a585a50dca0fcc1f683f70e0e31ac4508abf04160c3c070815f006200ec13886c115b908460fe81f9136619ac33782d100c6031c250803100760ffc56e86c108e5055e0e486e503f21c243828ab3102e31aa05ec0330f22017c0ba81f9017e2a8c0fe89b301560f441a5885300fa07dc28a850f0a322b7c5708add0e121b04556815705a2043c1da824b017902fe03e8791006605d40e481fd03f226cc30d80ab07a20d2c2d288530cba07dc0f683e5038e14542878adf15c21c1463582110fba1f8405f421182ea07e40fe89b303da0f4430d81c9038e145456f870518d61c24559803905aa1b9405e88170382264c701815c839307e42f785ed18d61c1456f41c780720b540cfc0b70ca6042406240bd83fa07e44d986e503da191c28a8adf0e121c145598c6b0306266440b405f81561e4401983d10696169403e866b03fa07dc0fc8665137e2a242f880bd162200e40e3810f033e092c28a851b16ae2d84384870515021fec1c5805f1b3e22b416784bb27522d6a0e3c1f7017a2c440fe89bf015600cc3c8807d0cba0f940e385150a36202c5ab8b6107f21bdc38287fe838f0f440fb81fd137e00e416a81f9151217c41a585a510a61b9432e81ed07da19941f288fb133225d432985c50c2e08445ac8c6b07ce03fc5b081570e720c0207fc6a30f1102f60fb81fd137e1e4403e81f90cde0fdc05e8a1f05a20b2c5408b290e122d5c28a819f01fe1cec39640bd806607dc0fc8a890be207f44df80ab0f220f441a585a510a601f437281ed017a043c30c81c716aa0724125819f0a2a146c2878b5716c22d64384870519c22a046358b290716205c1d98b0a833f1e4401981f703f2043c1258619151217c405583d10b4a214c03e86e503da0fb43328951132e08440cf8c6a84970fb433287dd07ce39ba0e4c1f703fa26fc0f6869f0d8207220e3c03b0a3223ec32940bd806607dc0fc8a890be207f44df80ab0f220f441a585a510a601f437281ed017a071c34f80ff0393236c5b040ff8cba0f9407f41c783ee07e454481fd137e19ac0f6866f07ee071c5b0872d02ae1c7c405873b16b21f1c3298b29126204249d288fb012e137c5818031084611c45aa41c78dca19741f981ed07ee0f9428d856f0ca61c7c47d850507f200c4369826f04e21a645dd40bd83ee1e4401983d1015601f4372865d07ca19042e186170c2a2d645ae80bd02ae2d840e3850507f21f0c3d586d303921ffa0e3c1f703f22a240fe89bf06961694335866f0e3e227c364897312ea2e2447d880916a9055e33783f70e721cb205ec1f70c821b9432e83e50d3e02f43b48b6101ff1dac3578a9d07f102f634f81f70b8a07e454485f107a20d2c2d286e50cba0fb433283e512d625b4462934704221f34635879307ce1e5428240ab80661e4403e86e50cd60fcc0fe81f703da07e40fd80ab02ea17c40bb89bf145a2d8c07f8caf0cb6216c5aa869f017a2d8450f85a310aa1e244b98b8912a20cfc30c87350f8103fe0198791015605d40fb817716221e4401980ab02ee07ec0fb8175145a07f44df803905aa2d8c03e86e50cd60fcc0fc846f0cb61a2c05e80ff018e017402f806115022d5c37f89aa81ff07dc0fe89bf07e619ac32d80bd0d3e07ec516803905aa0d1c3328881160e380c415897310e21da45ad8b610d7a2d542d1844d0eaa057a05ec51b0a322d8435e8b54815700cc3c8807d0dca19ac1f981fd03f203fc05e865b0156071c1e889b302ae092c28d851915d21af456e424b83fa07e44d98aa300720b5412580c482af07f40fc89b3154600e416a834703ee2a241f9866b0cb61a7c37281ed07da02340df8095038a2b8419c8ae910aa1e240c2897312ea1d8c6468157049a03840ff82fb061e2afa19cc68b0cba07f433781fb0d7a1dac02d85031a82163421b424b83fa07e44d98aa300720b541a381f71512186c1f9866b0cb61a7c0f6866503f6220458381091c0620ac4b9876915d21af402d8add1a46168c226865302be0ffc2f580e10abe2b8a0e3c3f30cd600cc32d869f0f2201f40fe81f703f20fb40fd8179135e286453f834705aa00e40e38a970d7a1dac02d8a8b1ab6357c2d1851906722344126824b03fe0e0c06288811c06057c07082fd061e2a121c1c22303ee07e41fb83e5011a0aa41628a82867307e40fe81f7135e14640fd8a190b4619743378b07110e0314225808d084613642818a8e838f07dc0fd81f90f2200cc0bc8a1903fa26bc01c82d5068e01f4372851b0f1225cc4ba8b07191a0314012824a83471fa43f240ab8f2200cc07f83f30cd6196c34f807d0dca02ac65781a303fa07dc0fc83d113662a245748add05b2146c3c4803b12e62c1c04780c483470fcc33580330cb61a7c3c8807d0dca07f40fb81f903f605e44d78a19152e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190612f80588bfb13ac2478ba1091515ee22d857b086d17e62ff8607091917be17b84028bd715dc29e45c58bbe0c042e1ca69091d15be2ff83fc8a8f19cc4878b53080d137622f8436853b0a7405e44db89620ff2269c5df06020d142588a6c89774c1498385ad086103be077890703320a0c044429385260ac413e44a18dae320a1f7c1f307dd127e4278c4c87ab215446d436983e60da20c2c1f50309051e0f98146844b07d411243d38b66327a1e8c68d16110f3e34689c4879b07cc42641b190a606c21e5c61911990f260f98c2e8767142c6bd43b1877235da1d7c44f1a110e3e683930a80f7214c03d438d895629321c5c2b319e50e266198cba870f0ab46784385800a31221c1c50914c501f61ae807c80bf169402f40f58b6603d2136c6d5184109ae13683f104d50e0636e89f686ff1194532436586a232aa19ccd211ab90c3e3708d0c86031b7c66542fb83ee33fa168c67f19e90a3e34a8844851b1a34501424f8dc61232126c3c11b15092e3468e3684231a0c71d420b8792387a0f6c69b086d07262da8cae838f0d7c5d341c58b5632ca0ddc52f194506861af8ca0833f1b8c14041578b6e2e42087c685173101e6305807881ff08e411d8251049e3712061c35b02d502fe29180ce817b1b8468540b78d320cbc11d40ab8b421a843e6407d8b62216a031c2cd0acd017e1a587cc806719740fb81f907ca01f437287910066017c0bb8179017a043c05b80ab0c7a190430b8a8f00c62a6c1c28817132a1c7405f83f90da61ffa05fc1f903fa07dc4d7871f0e721b2454b406383ee07e43c880bd021e00cc02f817902ee01f405b80ab0c2e2a3c30a8a93017e170c0fe89af01861b4c3858679151a1c34540808700c633ec6c740bf8cba0f943a287ab0a0902de1f686650fba0f9c1b240ab83ee07e43c880bd021e02ac019805f02ee07ec0bc8a190b4a07f44d7885300fa1b9432e81ed07ca02fc1e583a5074e2a1c54180ff016e2a6c40b899712a2145428d8a8d152e1bdc0dd40b780fa02ac42987910066017c0bb817903ee07ec0fc8a190b4a02fc1e580bd021e0e9454383a7150603fc05b888f079e07f44d786e50cba07b41f28157151a067c54087070e1a2a5c1c7856e833f018c14641578df61c4413f40ff83ee07e41f686650bde17b454d8a8d01fe1d1c38583e681ff19741f283f90a0a1eb438540bf83ee07e43c880bd021e02ac019805f02ee07ec0bc8a19069616940fe89af10a601f4372866b0cba07b433783e5017e25d407f8a8107020b4405b86470bde17b42f58a9b151a2a443828a97030a1d9434f86a10e3e2a2c1fc850508161c2c34b8468816f266437281f703da07e43298817016e2a6a07fc1f903fa07dc4d781ed01fe194c28a851b151a1c2454b40ff83ee07e407f40bf81561e44019805f02ee07dc0fd81f902f228641a581fd135e214c03e81ed02ae2a0405f80ff8bde17b454d8711151902fe3c881f903ee00cc02f817903da02ac429817703fa26bc0fd8a190696055c54080bd021e169403e86e50cba0fcc1fb83e5017e2a6c05b87d70e3a1bf4383870d152e0b642b788db01fe080c38f869f14fe0dfc2828a85041619e434c826882af0e041688182817f02ac3c8803300be05dc0fb81fb03f205e450c834b0b4a07f44d7885300fa1b940f68385102e060c4cb82d905a2254454b8a810a2a1c2454640bd81561e44019805f02ee07dc0fd81f902f228641a585a503fa26bc429807d0dca07b43f48619075602f454d85ef070a205c4cb899912a2060c28a851b05a22a3454b8709150102f602f83ab006618643f480ab0f2205dc0fb81fb03f205e450c834b03fa26bc429807d0dca19ac0f6866f017a17b42f58a8d15221c143888a9715020b641c0818503061a7c35089a7151620fc41e840b0e421e5c2348a8f08522a4a05ec07d0f2200cc02f817702f202dc1d586190fd202ac0fb81fb03f228642d2885303da1f1c4cd8c12816f07e40fe81f7135e145428d8a8d0e0a2a5a02fc0ab0f2200cc1e8834b0b4a214c03e81fd03da07e402f861b02ea26cc05e8ae905b2146c05b8aad017e067c2f785ed18d61c4456f40bf83f200cc3c8805f02ea02dc55681fd136602f4574861b01560f442d2885300fa1b9433583f303da19bc1fb8031007200ec5518add017e31ac37e871115be17b446d869f034102fe019879100be05d40fc83d103fa26cc01c8aa3006202dc55680bd15d2146c16c861b01560d2c2d2885300fa1b941f981ed07ee17bc46d865302ae1a7c0c182710712082c55f40b783fa07e4019879100be05d44d983d100fa02dc2f785ed0bd631ac56f8ae30df6071401c80bf1545071603e8791006602dc2f78c6b00be05d40fc85ed15be1bec1f6866507ce17ac57181fd136602f457480ab07a21b940e2808d0126025455b8ae1051e200205fc1f915be07f44d9803b017e4d9456e41c583fa07e44d9851b05b20d2c2d2866b0cca03144408b071c0625cc0af878901c21a842af840b15b902fe0fe81f9136619ac337803100764c5c56e40b783fa07e4019879100be05d44d980bd15d2146c16c861b01560f441a585a510a601f4372866b07e607b41f6866f0cca0fdc0e3856f11b6194c551871f0d3e1a840848add017e31ac1f386d3016e00c40d040b7816e03120abc0ab0f2200cc1e885a503fa) (ReplayFast.packedGroup 6 0x3ac2a4819d02e60bc443188e111be0a0c142898f10c209f44b582a7048a080c24f88550e56372a221c443093210125acc67304be3d225abc585160e344c29c4b558f0241d25a9c0d913212d3e2c28b349693066c57a4afb80462bea5a0c4f509ce0ff259fc58b09ea10e2514c1ff14512ca60148b2901be457a59ac673166a10e2594c0df00462ca2475d3ad124a15164758404888b11142a28406966b2cdc2748e6a965f18d40534b29925a40c258cc4cb08fd1dbe4969076855b0ab43b74b1383f60fb40fc83f31cb51dbe159876e95cb19d43398ae496232b8c44d4ae7804640d240ac6750ce639f4573903c8bbb0a2437845d5902a17742ea881684bf097c26e4b0b9332008c014904f125a4702584c363104a05fa4b7c43b12dd06365da82bd09ee06340564815891e20542464b078af2117421b4ae59c1613b43258ae4960b13b43258d92960713ac2fe848b0cca19bc0fc81fd0ee2132253bc10d0586357427b824d015926369898102852700041498a7713192bc62478af109152c0627b8bb5021a0af405683bb1b052bfe011903895f726648f0892d20c92ba633a867315d12be63dc8af3878634e2578c48119be34449814aed88b62bae2bc843695d317e47334ae79c1613b4572cd91091d2b8e32f8667097e3322570c0d921612b7e06e911895bb036485b4adb81ba43c256bc6cd19ae0bb41758056959f037488b4abf8eb62de255dc7bb1a1e1eca55bc3bb03cd082e33a820a93f3037c4fc4ab581be459a559c0dd22212ac606f80dd21c52ab606e9114954f037406c90869547037c06c90909537037c8b24a9981be037486f4a038efa03745014a958cea2672400c8570fad1d564968dbf052641aa105c7552602082c4004a938ce6346c366429385262632548c0dd01b24232547d2a70e4d2a368a4867b22852a2606f80dd21cd2a1e06e913c950707c40f980ea94df47c433d91ec94971a7c0ff8a4a946b1df451a4a6981b203748424a6781ba299c34190f894cf03748a44a658efa298e06f80dd21d1297e9a3805e94ab1df48d54a4d8efa49a2525c3ff0d0d28ee24d88819102339a51ac0d9219528b642e88c292230bd433988c311ce24444b548e78cea230c473820914de0bc2514c6e507fe30aa512c0dd005643c250fc77d236927de3be91b092bb037488e406b92ba01aa4ccc02b01ba27dc3be80dd0056009c0168998943303747e64a158c72079a504c4910601280e893868521f127de013802d13ed280682a892d239527e68ad892d205927de87f892d203d2716808892d2145270e7ee892d1f5d0e560d98395073e09fa4dfc05500b20ba405f49b780a6135c02c498d8cea19cc4c642e785ce0a924d9d039125a461a4d7c2e70eed2666813892d2215265e42182b711f926567f38993925a3eda4c8d0a9125a40524c6c2b70df209f411b82e30549212e425848e8f6300ac88844b18efa475a10cc675053209f406c84b101be37743d8877105be324433f8001125a0324050848f0bbe0dec1f4839904de08624c3c02b21dd25de015910a90c70bd4104886305e125d6000867b09662ef44b6c2a1110a2f2c67087ac81df1244077496b85ea081a468c02111a1253e49691d689630004258848d0c0a0222149c67305260adc49fc23b069e08da49ec327047524b667489038cea19cc15a8d050ea523ee11e805291db08dc11d834f04e123768c9824322fd236e3bd919c91b3467c3be918c91a300ac7ad48cd8efa427a462c05500a610ec11e8c988fcb1f9437848bf865e08e245bc31b2051208e41180ec914b41943be904e914340e43be90348d77000435d489fa4b219ec92e489b819200041c280c38186015a449c6550cc213ea447c2fd0a9a03b4440cded081120e641c805290fb30a4485485b829a28fa425c0c9109618bc05348598eb62162077c00105fa03ba42cc675091a1244426c4091212242c4c787db0e522644377484b81924a7c05383c5878a079a422c2a100fd20e60b3816b0b6e015a417c081010a183c0db46ff8c562e6a12fc24b04be08dc11c81c50dfd20661c8827e902f136c1fe84e10915205627484da901f000422f8058901707e40fe80809013169c2af48078056409a3fdc959060d0e661cc839119f51bce37987e58fb622fa3f1c0d906151abe33986ae8fc316f429b847f09964c0a12cc3e307e209645e747cb84fe1f2c3d884bf01111f2e13f87b1011214a404042938cea19cc37c82b7052608ec14087c5876e0c3226dc4a709b51f0e274857f11711f0611d890d046d1ea612f823882f319cc3d4417582ea05e45428177168105e60bc87ca82eb2afc62d817516691ec61ca81b68f4f1fc43d347ad8e3202241cb8de88f5315cc70e853c8f4f0e5c1f3479f891e2b446674795864a34d411c47918cea19cc160823b07861d5a3b7c76f06191e2e32a86570abd1e2633086670abd1dce42187f68edf0c9c12d82388ecb3154599812314951d5631781e48e7b1cf459f812114a91d1e1a8816a8e7b04b40938a288e1714f438585408e1b07ec0fc81108dff10a437f870c8e6b0b7c06846c98d92405417a90548e1b10a436785210e7a1c92385c5ff0abd1c262b9845b03d91c1e14193b0878f0f1c1fc46ff85c21b3a37ec60306451be615b8d1c8def4d5c0b546c985ee0bf480846af90861ed2327c2b7046d)) (q (ReplayFast.packedGroup 6 0xe542618b491fa90b86366829105c209f2488c77d0f021e0c0b8849312061a5c34d86930cee038434f86e5013200041ff8029003a3a7c8fc8f7d1b521d6c1ca84c31fd2066c56b8af49207026498f895711f7161493e48eb82e21e0c3c0877d01c21b9404c83ff11ce19dc34d86971e02479c06e913f066e0c646d48395098640240cd849b15a5239e04c8879a63e49b23edc4051212242c3ec87db122920562c289568eab1e0c3c080990a92037424987830f02026440a8755005243f407790fa902b1e0c3c080990d36205498f84cb237a11ec2c2891d12de10da40ac69b26064c7c2c291bc8eab462c07791888a9346bc8d680ef8d2e4c7a075c77d22c502664cc80ef013203ac2a3c0dd22250ab617c91a281df037407742278efa4952077c99901d60264076c77d2261026607680eb154e03b40758ab101ba05c4070822703fe03b407586751c222574185854d05fa03bc88a8ae5203e009400d90ff1eb62bc427484e103ca2ba459e88eb0132023c88f8c2513d61dfc5db8da509a64482077c22701da03ac4ae81c11f9a153411380ed01d61de414385470eaa21e496880ee844f03b40758aa7044e03b40758adb0d062b7a113c0dd01da03ac1138adb0cfe2b3a113c0ed01d62b6c88e854d01da03ac3bd8779044e44542498755050f161488f42278dca03b4075867507fe2c0c40a80eb0a924482076c0ed01d62992076c77d11f61df411380ed02e21e0406e867b01c203ac339800122aa161421c8755092212544b68fd2844f1df406e8227120603ac54680eb1c4203b433a86730f021e0c8a5914d0b0a10dc21c87550876132c24a8fd1053a0a1c120824722123d8c156838e850f0bd44b584031186150c492893b0a71089e48180dd01da124c3aa8673050e03ac2c288c312d60bd448888e70f02089c88649038efa03ac53380dd01da124c3aa80eb0b0a1e048aa48fb81d62a4209ec4f7057a043409e80ac81db1df407680eb01ba38a43c0878322aa2d3c8ab48eb8ce62d5a40ac0dd1c4a454c5a7915081db1df454380eb81d62c2c07580290efa2bea075c02901da03ac40a917f125a2b9a40ac77d005203b40758023136503b601480ed0d0620548f8892d004641da40ac0ed00521df434191c7125a008c82940ed805203b4011881511d6124c3aa85850f0247ec496907e91d71df440ac02901da124c0118a010eaa161440a892d0edd233606c88cc91c31df48b948df81be40b2440c779244d218e3be90c690b316143bc919a90371e048d94819902a472c3c091fa902b1df43f0c77923991eb63be925c8edf1de482b47558ce6255a395c77d20711c1e3bd921c8a9319d42ef848f0996216224cc77d208d0c568f0877d238109168c782198efa468a076c99901da0c5410c868323be478c57280232089086618a80ed0046086422282451029086606c80df1332478482090a523ba47048ae854d04320be451d8fe0888b470c221c77d23c90e663be90a8862b03b407589992302460c5728293804640ca076c293004603b43be892d08860e62076ca01125a03b2149c99905260c4e75489030046413a149c77d13323bac481802320c906360c68b0083830bf42a6849e81d700a4011831506260a4c075844509320bf42a6801d0382127e24a8880838300044e181c1125a3dcc064849f0922124c04282a1238d127e2a682fd0002223c432814b11f507064e186750ce636d481e8f43071e1de43bd90570382416224cc02301b20a4c4e2444580460c54075829307322b94221cdb50ef21dec82b8b4f20b10e6682891c31d5a240a18ac29316150c4e14980eb03fe04744cc86731546038417e854d06160c4c18a822301be0e642c2853322d60cdc18f8c52873310dc21d8403047e09047b584dd15690c56149802313f10c4e06f916285271df407541c38002032470781c30456015c029845d0e8d070e064929f014a13d40f340eb805203ac0118a0081d700a407540eda0da1e043c18dcf20fe2d3c84040eb81da2ca457d802301b205c408e86750ce603ac53790a90d3e0bd48238b01003a292c74c8f7b0f021e0c8fd91fd0b0a2cfc5838b3707fa321c4c0881b0a72150c30385470e0e1c62075c0ed16522bec06c81ff093e008c49680d902e20074075906d125a04a434f8991122219d4339800111d6124424a81c31b9e3edc1c788850542324c6ff87ac838724b433a86731b8e3d1c7da838f0f021e0c83c907b03830a7415640eb81b224b44c8891110d60bd433a811d02e2070c3b781710cea25d44ca839503362a1408f80ea825341dc33d907281db2bec0118b53038203b45148128850f124c47542858f0647a2117c78123cd04a633991e5092600744758e9b1d2e0bd446188e712d6082418a8313050a0a1c11740ed838204745948afb00462d4c17a86e501b205c40ff83ff0cea2444496829310d64eb44928399152604a4222844309321d6c0e1849f01da2d0a24fc6750ce625641828b2b1031126649683ff03fe1b941498911275a24943aa92970fc2150c29c87810b0a41f21ccc01d16b104a683392970fc22d542a1812883832bec01181c1048b2b946d887810f0641245a7904a83832bec01181c0838707dc0f182b3071d070657286e503fe0ffc00e8b590d0d06761cc8959060904a62c2853881db0bd454186750382070c094811f01da) (q (ReplayFast.packedGroup 6 0x37c98f89910efe42ec82c8f8f25361d4c0e18ffa9323036406e80df2172415c7c6929b0ea6070c7fc48df8cf2037406f915b11be4c7c36e86c313211ca654d802301b2021404c87830f020b842a2858525a24c7c8ff90830e520b4c11e896a9537037404c881505c20a1e98f8286902b037404c87830f02205498f91588fcb1f9410248239046081a548d31f228127ae43980dd01c21b941ff91c321fe4714249929b004624042028fdd207a3dcc21d89ea950f1b0c01190508a8b243c49385448d87161459f86c3086d2a0e06c80dd211d299e57c87b29417182c64549f98dbe123a473c37b00650b6e67582da8d871d4c16982b5065a0fe40f38ce505d2013c3d986c311d91f7e012902c8a934c7c914416d8dc20a02079c26308be03cc2a4880e81e7098c0b680f3101d193e22b87248a93068436542db9aca2efc1298bd90472087c16d83bf12b20c321e8c78121990a363c090d0810b0a3404288e707a223ea146c08511ce0a341e8c6930d2e1a34916878124e10a3647380dd010a02644fc83d115b6446c88b864f21fe007c33c828d1eb50f463ef89f911ce021404c85490cf2282c36e86e500020f4400e8f889417026433c922d14161b643bf92328fbf27e447387de93f3239c06e809913f2299c3c087830cf2454436c915894ef1e048a24a6793f2239c06e8099102a19e489d86d914971e0c8a0428d84961ccc1464a3b89ee092a327c2550c9d151624985449417037c9388023005241d453b91ee93f3239c06e8085013200042a4877d0f021e0c33c8a0b1476292c36c8f35009227e2525c6e500020f4400e8fa89477282c40a8db324d9282e932881524e501265058255043e012410e4a35a2da1dec8b448e7810a239c34b868d146a48c43bc922e946b1a3434b877d0f0249ca473c8fb11cd280682c877b20a9239e042854901ba239c34d86970d1a280488b80292389280638f80dd0dca1e0450048e78e3e1b9404c867911ce28d440a86e101ba28ec00e89c39386447a51dc00114761dfc7c783d1246528ee000923107a23e3251ac099145319e4370890291cf026433c871f01ba1e043c188e7102a28a400e86e122b128a698f92751b723eb2500c001140244348a2801f07a23d9a500c001003a00a47be83d123dd27e68ac802923fd239e3c1877d11cd1d563dc87b315e610e22a4c0850a921a5c346881b2325152604c931f0eaa026498f87810f06152440a91bc8eab464440a875492df0ef4282496d8c1a13224abcda90532202a0c6c2b5071d04f609e818c8bab1b7c2ea493b8bf214e22fec6db0bf91f7e04c8679102a1b7491147db8dc247a2170c49312ad02161708085013203643ed87df0cf21a4c34b90b50f02435a3efc6db0dbe42d43c190d88fb70b84042875b11f61a5c06c87db21721dfc42690ba8fb71a5c06c884d0e531e043c190dc85c31ca4042893b0d261a5c3ef869701ba1a6c19b86930cee037c34f86e501321d6c42689950eaa1f6c3bf9121063e3b148b680e105c236a41ca896d1ff521361808491109924ee04288fb813221ba466c7db0ef21dfc92047dba4861dec91f4755a3361dfc8ce4729810a1e0c3c0877d0e521a4c34b875524f61a5c06e869b066e1a4c33b80df01c21a7c37280990eb61f6c248884d23fe45648be8f3506320b846d4839512da403a426c6770bbe123c265842f0a72150c42647db8602382c8ac802321051d5634b8e528e5303743c187810efa026433c86df11f61b7c21c84ed2102008c8ab4085810a1d545708aa701b2426c394869b0052428a394c0d9013219e439486dd21691ca606c875b0e52161485c877915b91d560428a35119a1e0406c80dd0eaa1a6c34b90ab0052423a3aac7550eb6026433c80d90efa1b7486a475581b21e043be87290b0a436a394c493086e10ec3ed40858eaa02144b787290d361a4c49d89c5a39200a457e493b8e521a5c34d86930cee1a7c3ad84930dca02641ff80df01ba0cdc4e28ab11c7a45ac8ad831f1b520b8449d49c581ba037c24986e501320ffc4e28e1101c236a41708a19072a130c5a449c581be124c372809907fe00a44e249eb81ba037c58849c59cfa03846d482e1072a130c5a48fdc850f0a1c4e1c77f224126ce82b877f20b126568e7877f23991f7e91d877924711ca640a80990cf24c7c36e87290fbd26468b589758efe45b23efd23b0efe48f2394c4930eb61f6c21d8435099611ec48f891d131e4a944ad8729252e1bbc2a687df24812056249881492df1d5456d896f0d3600a48bf496f8eaa021404c8679092620548cd877f0dc24672042c7550132464404286770d261a6c34b8a9b0d3e1b9406e8aad2446470c91383370eb60c7c756817101c236a417083951fde25b60cd8ad8810b021448ad22712231de49124903a45223ae3bd9224810b161421b843b1d5a026433c869f00021b74911875b0fb6124424d8fef053230546b6808501120884174804f07360c34137832d01fd1d5647587548fb7026400087da91d71e0c3c0877d01320ffc47589110926240c33b86930d361a5c06f89149277130c64a49158dca1a7c1708e5522ee45846d4875b01ba130c19b90eb06323252481c49312052446473869701be45d2475c7830f021df404c83ff11d6124c48186770d261a5c48880dd0dca1a7c170817101c24544716875b1b52) (ReplayFast.packedGroup 6 0x3522447c3f307ee099c0a6888f1d3223160fc81fb047e251c50d8a3711864eb472f470f83fa07dc672870f1a82006c6d3470f83fa07dc67282778046007469b406980d2351a01ac00103fa07dc0fd805500a6231406e8e09006a33940e8c0231b5900d61f983f7006900de32883ff0cde19946d0865d03fa07dc1f683f703f600dc13b81d100664bd41398b63028602940018005054a1c3c5b2850311f22f5a5b2c42f17ad2d8e0fe81f7014a2d8c6d880291b4d2d8e01280231c192d7e72e80251b59219e483854d10cd074600180370ca2120413b83ff0cde19946d083ed07ee0014152870f106e1b8c1fb83e50cf223e4162819f07da0f945c781d091f30fcc1fb86930d1209a43fa427787fe19bc3328da107da0fdc01b865100060014152870f0dc609dc2a9c1fd03ee339432e866f17ae4c9c34a850284ef1b8c24783ed07ee000c00282a504ee2e3c2a9427782e21b8c24783ed07ca177c1bd828117ae4c9c347822d0fe900de14183ff0cde19946d0865104ee12049de81fd03ee00dc0538d3716b20ffc33788f91c0e009c6a848f98dc62d9201bc6e309222d7c41b8037118623e44a38b6116c62d9634789aa96c7006c6e14b61803636c25afc1fd03ee006c0538dac80d3006c6d6403790ba4eb4202801b006e01a46b5465187fe19bc3328651097d09de9de827696b7357c3be8d4a84ef00cc13b827307fe19bc3328da107da0fdc152870f0e222d6a5aec247048639725adc1f703f2064c01981fd07da0f94052837b25ea197433783e510de1fdc3a285050d2e140a5acc01b004a352204dc1fd03ee026a5abc1fd03f601524efc64b1be1270675e877b1d89220e77787791dd5026e9ac888313be026c4e0488383fa07dc44148c583fa07ec46249618cfe2582171c2e304dd0d666cc81c908a60d6457a4b5586b601d25a9c49525552d3e2c7870a969316a493f4b3d85d2034a595c5a70c120ff2594c6d30db2259a588c3c1028a07921f3c39d07cd2c2e311884f05b21c8499845ed88ee17b43e988290b99137e21284de960f1c842b38bc1107d2c0e4cf88290b951c4e33986770e252bf604e8afc960311dc2e648f38a5213021b7c7e911e60dba57ec331066a1a6411b4291853209e2130c29104c2087257dc69b05b51f161a687c483730b046f941178222045c30581b8827b04f400147658d1a19e239ec73d0ec90aee2ff862d07f90ac615d82b095f3399c2814af5802e4dba56ec5f915b92bce36b8d8c95e3180424085e695db1b8c13e407385ca01cc1524a15814a28540544ae9854a1b5c1404ae78a5e1cb2570c5b507f51dae33d876a85ff1c5c38983a105fd2b7e66692ff25e60d4c33e865a8b8719dc2e1848c95bb169c3cf47738db21dca56cc5ff0b4e18a41fe44218842107a56bcad12716123a569cd110952072c24744218842344429f4aa38c560ff254dc41f083a169c6ac4a91895a10721eac68d0d2e46ca12cc68f04b107d60fa83d4830b21540c2425f8d36097a079c68d01e5171636f85c4857f1a6415f46c38d061b0a543c697160d28a63468aec871b1b541c640f9801603e22bdc68d0af5137634684dc867333a419c4a11856e1a5411b490d8ea60b4c06b8901076e2432158c2b106190636674818c932f0a9c0b6493d8dc2265a480c699056a33a449e890093d713ac9c649918a562842024c67f00911ea634787a884bb1b84347825c92c3098c4abc009043d240616982b5057e340a47dc4ed08711dae3b586c491bf1b844ab425d99d20ad406b82d304fa0ddc12e8cf690f30c94696484d8d324c7a15fc32d057e08ea40ac6cb05d61c92024c68f00911be636e86f9056e1a54140823b076e0dea407c6d50db61c92401c6d7053e0dcc13f47db8cc233223e5c45d08651d5624a8fe481e703cc26e82630266203a394c0010d860a6c1f683f326311b0e36b86c28de31a5c3aa46c380020a6c6be40bd86120a6c1104085810a02f4378872900521a3434b869b0d2647248e286c313291ca637880bd010a1e0c3c080290d1a1a5c34d869323de47e436191fe8de3037405e868d0d2e1a4c04286f115fa2b3c88f875b0efe213489046f18d1a1a5c34987830f0245648a891450d871d6c4264287a21a1e0487f40bd91f6021606e80bd010a0a1c34b86c300522ab2361c781005244fa143c0bd01320a1c51445498efe489a143c77d0f06026405e8878810b02f4042869b0d2e070e11791c2810b02f404c81c323860214913877f0a91021605e8aad013219e406e80df010a07fc2a487dd0dba2a1a0e1c0bd01321e0c3c081c3263e49ba0e1c783013219e405e80dd01be02140ff8a910fb64c7c36e86c3004641c205ec1c3017a0a1c34b802901ba1bbe88f877912b90a1e05e81c301ba02641708029050d02f60e180850f061e0437786930d2e1a34014849301b2037406f800122a22a0c8ac914504821d6c012896b0fca40a4461828305124eb405e8fd5120220bc0648f668ddf070c01488148387124c06c80df010a1b941ff8001038619dc349869b0d2e1a3439491c9132a47143ad88df0de21bbc141828910063f743e58c910caa17444afc5050fed237e06f915b01b2428c4af8961275a27aa394c78103861a6c34b85458efa47ea0e1c08503fe026454d80230e52237c1708545003a161443981c3263e26520e1c0d901ba)))) (q (q (ReplayFast.packedGroup 6 0x1c2a0cec1fd03ee136438781bf128e025c4de41259d02021474840fb89d60b12006c0fb001a1a3421b40fb806e0fcc1f28e1b0486099c006868d01f6199498f867f0cf619f401b81f703f219bc58f819d097e04942988b1306322d745bb8029004a369a18ccb5900d1049632e866b07e61b84006868d08de4c7c33f867b0cca0f9454a8505086a0fcc1fb874b024a09f4367880d267d067632e866507ca177c53692f509d6141207dc68d263e19ec32e866f0cca0f9466f8cd90a02090c28285df1529023e2c281ec801b00340f683e5006e0fcc70d808e816300dc5b8408f801a1a6c98f8cdf04ce00dc32e83f303fa07dc0fc866f07ee07ec66c82390a02179407d831d04e200c402a8007033a02c46778da71c2238146ba8ddb05ea066c4d8808f150902c6133831901610c7634d8ceb0d0a0fcc1fb82710cde199498f868309920c0218cc319004636d218cc31d0046090c6e940fb87e607f40fc83f70ee2279c13840b18cba19bc0068cdf04ce336428085e507ee1cb433583f303fa07e407d877119d6196c18c80b100d301a46da40b1888e07f40df8e491af202c44f889ef0d4227ca223c1fd03ee07ec4de8a2b00762d2a18cc0231a6d03ee34d82390cba19bc66f8cd90a020fcc0fe81f907ee07ec138805513ce001c0ce80231b6a36ac6b58da316ce066c55e400d83fa07ec1c2805b16b600340fe81fb070a016c5ac80fa84871a5c087c585086d03ee4e68267006e0fcc0fe83e503f636c46d383311b6a0c645d689c9007628e2006c1fd03f21dc40fd838500b6099c01b81f70cde19941fb800d0006111c342810f093a2bd410e80fb05361ddc26285e50d76090c6a08d371aaa34cc69d8d45037e066c54b8a7f0d4a2a2a121c1fd03f21dc401b81fb0036369c6e18d6b1b4636ac121814d0336286a35dcb611a91111e1c28447004a3a0404c8085043a0a6c74844479b6e0264042821d0536371a006c1fd03f60e1402d8267006e0fcc1f683f707ca005c2238d411c1a2cb4709800d1b4d111e009866b0cca005c2af81fd03f21dc40fd805b0d7600a46a48e8d1bce35fc6d88e99088e02c42a689fc801b07f42238243001a02c44e546bb83fa07ec6a68db71d9a3a046c38def0162090c0a689a8870b0fcc0fe83f703f627fc137426787e607f40fb83f703f6339450e8837070a099c35d842b14091aee0fe81f719ca109e01b84271c2e00b47064427805200ac7424267870a28740fe81f719ca1b841f981f90cde19941fb931f04ce1fd458a826906021dc45dd86850991099e98f81f7070a287441b81fd19ca19ac1f983f703f603e413384270002002400386ba84cf0fcc0fe81f719ca07ec50e80f9263e0e1441b866b07ee099c08081d30d7709a402d84290e15099e04c8266884f000c04c8ea6870b28741c28b150dc200dc335865d0d76109c34580010b1e347a213c1fd084d1aee50e8385162a1b840fe81fb06024c7c4d586bb13e917961bc85e500650e1650e84dd0b0a07ec50e81fd01f2117c02a80070c960e140fb80a5057a36e467281f9163e2ddc5ba89b496ef3a2474c8e811cba35fc6f381c11c712dd601b802914912dc67088a498efa38a2517c68d0cfa4c7a50ec1fd03ee339450e8e7d0efa3a6250ec01f16b511c62ae8cec863719ac3378471148e11aa118c31d1d3d064601b8e2d1c1a0c6c7084037949200dc6a5819100423aa201bc191143a07f40fb8a2f19ca1b8c01b827d056e197433785030462123a517ca4901ba39f4517802d1d5100de52480371cc22db60048ca6806f287452481ff006e093c0c8823181ba07ec0fb8143028228741f983ed07ca17842ef858906f608c41994b5d83fa07e40028082806f00d401b8ea6943b037452481fd03ee28746da8ce5145e2c5632e81fd03ee19bc41b80a5057a13ea557c68925e127365578b5d1d19110674284411a911f260fe81f70f9227340498b14955f08fc1218e68928f07f40fb8946943b29240c880271d51039e5558a1d01ce2aba118cceb07da0fdc3718003033e33ec002822b04620a9498e87f4946707e40fd855d1465105e20b853e96cf368c17a8dac96cb1a3c495444188823a325b1c3f707ca0b1432e866f09fa10fc5a687c908822d8a05ec3f303fa07e41f6866f0cca005c342810f093a1dc42ae80bd09892d8e1548f08969b0fcc1fb826f1aaa35246ad82a9172e2f3461d4b2788a64ca2524c77d0f023cb406e81f703f616240a14a37804638824f0c585260526b632e866f09fa07dc21f89ad193604845ba49df9d5227763be8eea936b3b043bc8ebc89b30c6418f8ec0899f19ac337847103f63aa46a58eb11bd611041218bc6887f133c76f843f1dcd133e26784d91df5251e61389dd012a2c9a47cc6d1177523162c292ee911f1b4c5dd47c983fa07ec52489e100722e5a387c1bf0ca307dc4da8b4c887f133426a8dba884f07ec02a936500a50c1675382678efa3b520d4c2fd048e2a7a034c77d1b9d00de1f683f70f9100d6248866f0cca0ffc6d08651006e037414186e3006a0ffc33583f30cde0fdc1f2870f04ce0cc40d48d471c1239840348e5d0632192c2358e65087e2eb20d4c3f707e6099c0fe83ed01b20c144478d411c1a06a47088ddb084e231417a803b138d223e1f983ed07ee0f94182888f1a764c442138277087e277a447c88f0052) (q (ReplayFast.packedGroup 6 0x7dc0fd8a3d02422c5a05ec68d1539026e346892a810700d4335809b017a020c0c8853715be1be20c8c083006a4b540c84083817a0fb4332803501061a0433183e500661dcc1bd4191817a00d4041868507da19ac32e866507ca064456f837b0bce067467d4191813602f401a80830cfa0fcc34283f704e219bc34087770cea19cc2c288f50cba19bc1c082b709fa1d3c11a8d15033d054e1f983f704e20fb418381f903f6352c7308eb11d7a06a46f540bd806a020c33e866b07e6196c34086850ce61e4c32e83ed07ca02f43ee837b07f20c7401987b30a6e054c3c1817c82a74b5401a40bd87e600d434283ed060e054c05e92d502a30fdc01a86810cfa0fcc342827102a21df40bec3f307ee09c43378777016207ec6a58e611d623ad475c8deb048e1d6c42d415387ee19bc01a86810cfa1ddc1f686650cc619ac1f9865b0d0a0c1c0fe81fb000204ac02981510efa352c7308eb11d6a3ae4123875b17522f743c68bda82a30fdc33780350d0219f43bb83ed0cca198c33583f30cb61a1405881f903f639c478c8f231e1a357c3ad8247147e2aa45ee8bdb02a2054c124412b933200d433e868507e607f41fb81fb04e203e44ef40bd806a0054386409b810619cc01a867d0cd60fcc32d803707ca0cc43dc8585084d020e041817d084e1a5c437408382fa197433280830bce4c7c34b8426810700d497d817d07e607f40fc83ed07ee0f940fd803306f6099c370931f148e1a5c04d80110ee2202c13480830322107a041c0350022020c01b83f307ca0cc4034812b0a664ef204dc3e507da00cc1bd931f0d2e00d497d866f07ee1b84523872d02fa099c162865d0a0219ac1f9866503a21314103820f081602f45ab865b04d22d7c034843f01362d34220823f0f91083e01a83f70dc2291c98f8697063a0fcc0fe81fb083e14fc18d87291315081e000841683a30f941f6803306f6099c0be931f0d2e00d497d866f07ee1b84523872d058a1974280831d016219ac1f989710cb6074400b800b082609a4034809b08822d8c4ee84ce83a300cc0be83e507da0dec01a92fb04ce4c7c34b8971006e0fcc1f283310162000c299812b005236c20c8c053063505f632e83ed0cca0f9434c886f109a179c473412b887e19743378501016207ec32889ad025a048c530411f9bea37f43df8e00806b1abc12186af058e1ac410784b30daa00d434689aa806b1abc358864b006a10ec08f8b5704ed047e35786b10c9609dc0008035087602c435881fd03f6016c0048007047a0e1466f8023058e1abc24086b10c960c142488da31b5a111c46193ad13c6102201ac30501621aec35782c7041e12cc358864b006a12440fc866f03f607440c88007004610146b58da31216066c44e8cfb06c605f40bd85bd0256047c97a8a23169228820e8c6af0d62192c13b419181621abc10782c709661ac4325830509220fdc0fd89b7047a064401184050052368c4878db125a233ac22381d0832307ec1fb86af058e083c25986b10c9626dc11e8305092202c40148023080a36c44878ceb25a236b40c882068d771abc05886b10c96008c6d5420f8d5e1ac432582c7060a19bc33284c9041e09da358c9df005602c2357c6af016207f40fb8029003a09dc6728d4884ef09dc05846af858e0c14332866f041e1302223cb311b9d07460e880b0858f0b1c182408383fa07e404142c7888e0c04163431986c6265a179c319088d0b1e22381f703f22c7c163844704ce1aba0c8c2f303211abe05880231b7e02c401180291b62007469b802b1b761a6c5ae8d6b19d636b41f68dcf0382368c00387fb032117960038112897f1b4497e40fb87ee0f9432580fa888f27043be8446893b150c95544478f063cc2121c0df048510ae15b8d80841f00141078b5c863b036451942a98cf62f5a121c1f703f229d2107c0351015064606c870c812319ac1f9865b0322024401b83f307ca0cc4092800d04ce1b8433581fd0cde0fdc0fd931f0d5e1a14162847304fa0024107805281230644092800d0cd619bc98f868508e6002400180990121064601b83f307ca0cc4335865b024a003413381fd03ee0fb41fb81fb060e06447068e8d1d32397473e82f70e7a10a498f83191c7206fc59d8b4513761efc04b8e9f164a1abc162419187e60fdc13483ed060e00dc1f283310cd6196c092800d03fa07dc1218b2d1c2238a4704824105ee2c344e38b9f012a06445d284290f71090e1f983f704d20fb4183803707ca0cc400681fd03ee0aa42148319063a13641218b3318a202544f2431d8b0a0aa218cc1f703f22c7a154c3f307ee09a41f68307006e0f94198866b0cb604940fb81fb0e7a1ee4577824389b219ac1f9865b03ee0aa418c82f71d62090c71e431983ee39d471a8e690f7e06fc5a842a983ee3c347388e51048709040df8b0e833b07f40fc83ed07ee1a0435882a4824b003413386e1006e0fcc1f683f707ca19cc34d868d0d261a5c215842d06620b1413e8bc30486000c06c8309024a09bc10f80690552384473e819d1c790aa601b83f307ca0cc40fb81fb0552383474c8e5d05ee1cf2154c03707e60f941988a4909b206744a382a91c9d04965e1803707e60f9419881fd07ee07ec07c805304d20a6c0928319010a38fc6db819d1c250c6601b8a371b8d090e335866f000214f4209847303a6) (ReplayFast.packedGroup 6 0x199c2dc85b70b5a034c5fe8bef17ee012c4298b9307660d245f981cf1b4a0b245f3409397da0ea40b981ef07d20df41f581d503ae0474046816b02ce068403a86670b2216dc5fe8bf717de214c0968beb0126273c02580cf172601741a486a7035a229c455888d268e0f741d987cd05922fcc3c9879717ce2edc600409390a62fb41d4817303de0df4049851917ce1f4c97381ad0166080c1a488af17251c3628887d325ce06b402e80610dff033c4e746f981c603a45f888b11b924b9c0d6805d01a6013455c8bef0a2210042cd8e410f8d038e0718a4101ca2fd2071c0e901c62912361c093059603120c4c1ef0a1e025431281888d770eec0f546b1826a18ec0f340f5825e03d226dc6070eea149426d435f8b720d7c23746af8f3a20f226fc61d09bd1a8e0f985a512a119c642a88f6805f1884096802e8a371e8c499443f8a3610fa337c59b0a8610ec01883ff0016112420f8999000519ae28e935a8ccb048c0ae465d8512125c328c75b0fc9192e2aa812a8c8319d433b89348c234b3c1988a708bfb148c59e45d58b6a174e28f812a8b17162c21c45c58fc2472a2e1c77d23ed15ee3bc8f8c8adf237411f8247238915a682b85658efa41fa2a9c77d22a9136e2bf812a89b32c440f444cf8ef21f3a250c4a105ea0bf491744a1a19e0bdc85944478e3e20fa220c6170a1217b2213c3490d461f321ecc0d1079b0f3404f80a116350f36590809d17d10d0e1668d6e85df164432b866703e6158417780e301ca2fe45f68bf517de2fec30a81770b62215432987d517fa22349d2934710560d2c35081ad01560174213815d0ad2112a177c5910cce0f341a1803105de3064220885501a2034c02e88d50c421874591809f182d0bbe01885910cce07cc30a83d9119e194c02e888d01a6061c17789d087b3052c42a8c09183605dc2d88115269e37821a1c59103e6111c30a83430ca621541ec8c0902ee0c5a1a1c88d274a061c0af834317d9111e2c8865703e6301c5fc8c0d18320d0c42a831702be05c40b98897274a2a0495b83b303d2305c046809f13ae10fe16c80c4879b16440f98853069610fc0af87631c0626143ea8615181a306435080ab0aca0f3221fc8530f7a15842c886570cce00c4213805d11aa233c310861d1646110460b809f01a1109e0f9803101a6109c21f84410be2185422388530fa64b9c25080e317de00ec4e744a180f6047409181ab02e2079c5404447982200ec4ed4441981a00ec4eb443f887e303c28d89d2887f00ec28b89d8884f302c01d89d48843036400a855d0019105e34d9303166e18ac09544158c5617fc2aa82f3025605444a04083828605242d980828827076c0a14407933219e2172c68d186a171c2c381a90af618ac1e78b370ba604aa158c6e10dba0fe202bc125056209f40fe82e500ad0ff6183800287ef03540b0814284b7095c12d812487e718441d181b687db1474230841c87cb18c420e851d07610f3e29e86ff0a81045e1f48355022d003629e800d08410ac600682b08763003454d43af801a2caa1c7c00d15b90e160068ad6870300343cf4351801a170a15dc00d05750cc60068ad8863b00343e2431b801a2b4a186c00d15f101260068048860f00343614305801a36a2179c00d16810b1e00685d4855f003459a4277801a1712133c00d09b509260068816848700342fe40ff801a03fa11ac00d1cd908c60068dcc841f00341574207801a34420fec00d1a0507ee0068cf683f300341d841f7801a0eba0e8c00d071d072e00684a0835300341e7419d801a26e20c8c00d130105f6006876682a700340e54151801a19c2098c00d271504ae00683fc824b00341864121887a101c953847e823f003433984390c562cdc29e81790add03ee339832f04721ee435c835d0b62196a07cc4a3091502c63d4864102620d4407a4091801a1a5c2ff8585166e2a8c21c408386a205ba034c00d01ba002c22a8587086610dc3398035083e171c647851d0aaa2a8a006c2f3001900de34b87b2806b19cc44840338dbe177c247400d816200ac00680831105003601a8037002e00441f2865d07da1994006837b0066179c371819f19f6377c0ce88350aa603ea006c035024a003420a931e806f00d41f683e5023e00cc1bd8a2f07da0f9408f803306f600dc01a86850dc2049433c403787ca0fb4019837b024a07ec01a81fd01f20fcc1fb827107da0f94019837b04ce00dc041833504720244034411f87ca00dc04183f3066a07ec01a81fd01f219ac0fc83ed07ee083c18e81d109fe04ac349867906121a14138823903520484298815302a22a845d98a39173e038c08f415181621364118412182420642095c65d0cca04ac2f38035063a083c0be853102a219cc216841e82a31f740fd803503fa03e433c868502a21e040a9417d87ca020c01b83f3066a07ec01a81fd01f2049401a80b107e607dc1f681fb263e099c3428681040e0c240be873d05f20bd4738412b8bbe083c1f280830cba0fd4095869309d61d3401a866f07ee20d404d877682570f941f6837b0c9600dc04183f3066a0fdc0cf82c50d3608e4001812b10dd083e33b867510de19d433b865d0cca4c7c2f342079a76006c6d141d1806a24dc2988b268243048405841a9939a35546a382411a91064605881f703f62eba090c121025a049c51341218162))) (q (ReplayFast.packedGroup 6 0x55c18b81ab0b32228c5fb8dc902e9055e0b98177163a18bc5fc411b87420e741f5808901a6013c01884d700a204ac0268a41072e0e8c1f483df0abe102c08d845517e2196c5fe88530b4a055c1c6815d0a12144c5f98bfb09f2338a0aecb93068e02343098aab03e21f1c3298dc9274a05d40ae8bf7023a049c0918beb15fa2c720abc61307460e841ce8aab03e20e5c5f683eb06461ddc3ee85d917f62fe42898177141d0226028812b073a0e840268a4100ba0224018804f01922e4c1a38c3707420e741be83a3155622b45fa839717da0f7c0d081ad1146229c4cd8dc9104e380c0ab8b1d0c6a078c5fb811d0b3205720abc61307420e5c1ce8bed075207540eb812317ee18c42868bf28113014402683eb01a202240958e6308d615fc0ab408980a204ac046805d073a0e8452083a315560e5c1be80010112080c5fa80e30b3e06bc45188a71b92211c0ba815707fe153a0abc15708d505d63098bed0c6a18a458e8175099f0ea40eb420389b61dd4205815789ea22e2026c3e907d616dc026930701a605bc06ac0d51bc501461d183a1073a2aac1cb8bed07d20df41f583df0caa197c306881f0c1220843018bf117f205dc0d388a711524b9c70192b702ae0144101804d260e034c0b780d511c5080e5f68aab17f205dc5fa8bf1022a290410180d301a202240008011032e424c2359097092642542768488840700c40278871172501465558bf102ae2fb45fc817717ea07c404389cf00c21454028811514823ee47e38d710b3e1fa43e98c010b820fe47e186db18450146028930702de035408c801508d6161c29d40518062014406382d51725055e07080e302de055c018804d1726273c030851505aa031a0d3c1ad0356018407080e3139e01340b74041829e0e841ce80b301162fcc1cb8bed07520e8c555817303e20df4458887b25ce26940d681ab0406069c5f781e9025618343048bf117ea018402089ce83d316bc2db80e2834f0df40a783a1072e0e745f683a3155605cc45892e7035a017410080b301162fcc42981f107d6168432985190a22145c4e78bf117f6033c30687050e4a13c4262414f87420e74059808b17e60e5c5f683a907462aac0b983eb0bd219142fb85fb0be22fd45f88bf90c560cc40958bf70b6616bc5208bef02460d2c0ea88b31c061994018803b139e034c03892c281670e841cb839d17da0ea41d18aab02e60f7c32c8667016617ec2f88bf117f205f429485270a3a2fbc4e78bfb17e61a8404a81d7116a1c74717871f0e4230043f683f88167141c1d08397073a2fb41d18aab02e6214c0f883e906fa02cc4588dc925ce1f1c0d585a10b2e16940708bef17ee2904292807503d22fc2059c5070cc22fb41d4817310a607c40eb80b325ce1f4c2d0859717de2fdc0a9852d17e602544e740b397da0ea40b981d703aa141c429837d035a06ac070809314820fbc2d2814f0d4602cc4c289cf0a5e14b45fd8bef0d42133c055412d97da05cc42981f106fa2fd42ce87d30ca64b9c10081ab01c2024c071408b87420e5c1ce8bed07520e8c555817310a607c41be83eb034e2fdc045812d11464b9c4cd8dc9104e075c0468095139e0344018850d17ea167443a87d31482142c0268bee8a1b0e841cb839d17da0ea41d18aab02e60cc41d78bf90c6630040c4c7e9107e13542e6408b873a0e840d38bf707462aac2fb808b0b4e2fd2096c39d0742069c5fb839717da0ea41d18aab02e6214c0f883e906fa06ac070812d17ea038c2ce8075012604740208189139d04b61ce83a1034e2fdc42983e906620ebc5fc8633180204b42d28a410b0601d2096c3a1072e0e745f687e907520e8c555817303e20df41f5812d088220fc5f8871f0e422fec0e7c7050e49069e1d08397073a2fb41d483a3155605cc42981f107d20df41f58597034e22c46e4820125ce15c40d683b30f8e01745f7850f0a1a14244e78bfb17e2034c0e787050c1a21a22b8c3eb06fa0fa41ce83a107462aac1cb8bed02e60ea40d388b31092165c1ef85f70be22fd45fc808b0cae16cc2d78a4117de048c21285710f261e5c60087ed07e9022e1d0839d07462aac2f88bf90bd2022c09541a78b2e214c0f881d703aa023404a811d0246273c52080cf01a2012c02e8031009a2e4c5f786a70a161094225891309a24b9c3eb81a70bee03845098bf4825b07c44cf89a525ce21ec4a881ad03ae143c02e808d0dfd022e1d08397073a2fb41d483a3155605cc1be83eb0c5218b45fb8c010b2e1e5c0458841133e2694973887b03ae07540468095023a04b409189cf17d62904067874700ba03840d3408b87420e5c1ce8bed07462aac0b9885303e20df41f5871f0e422fec392872d0e0a1a7c5f885fb0a121f1c3e983c91b924b9c520808b0125080e30986370c5618c46008bf917ee1fa43cb883c83d304741d08397073a2fb41d481d511624b9c1008dc90a0e0e8c55581f106fa17ec0d68061139e14bc296852317f62fbc5f9885507661f1c5fb85a10b462ff4520858906bd06860b98177163a2fe4074c62f03d101061be88b125ce06b402e88b3105608046e483a1073a03a42a180e301c20fa41f581a102d605bc026804117de166c0f7865310aa2fec29793a70df21834382866f099107be1d0839d07d6141c288851717e22fec0e7c60d0e0a29e44a184c88343) (q (ReplayFast.packedGroup 6 0x2fb43c980510256183430486030175014601f803900a20314028868b07d61c9438085be818b1a2c34f865f0f260e841cb839d17da0eac4168bfd0e3e1dac19187dd0f6620ec2d689a114be2902028c3eb0e5a1ddc3808810807f0fa41f58095007e1cb43bb8811081d00fe1f58095009a02d41d0839d00722fbc35686bf1726014460086790dea1c9438f87330db22fcc01f862307420e5c1ce8bed075601341d18aab0f261f44420812b0dfa267c3068bf910522fc40bb87e9160102ee5f88bf517f214441e5403f87420e5c1ce8bed07560e8c55581f107d20df4499846f06be2fdc2c885b11482038c30f8bf5007e0d1c11288ad02be273c02e8e03037607bc3ea40518d5a0fac04a83df0176014205ac39d07420fac1ef8855109e214c5fd8c0117fa014404a80b50d5a02ee3e883f50fd619e205ac3eb012a1cb43bb86d10e6e19e204ac6b301171c043bb405187d20f7c095881f07f2196c34487310d6619e2026c3a1073a00e45f783a315560e5c5f6837d07d6195432b8157009a2fc4045805110aa213c5fd8c010c7604c43168bf317f2065423b8e47101e121a045c65707420e741f485a10b2a2ff45fb858108dd014628881570c2607c43868653011a08042678b1d0c5e18ec31c8bf918022fcc3f485ec809b0e741d0839717da0e8c55581570cae184c32a803917de07c41be83eb009a273c0288b1d0752022c4d38095016a194c285851717e62fec098862b0e0a30045fc87250fd2111a05ac39d07420e5c5f683a31556055c32b865517de0fac42a884f10a62fec6008bfd0e0a04c431686330eee2fcc0ca8bf70d5a10942188e42812b195c30983a1072e0e745f683e90b4216545fe8bf708de18a4319879317f230043f4883c81170df41f5888d040206b4267805d011a033a028c1570c2607c4317863b0c7218d45fc8c0117e62fdc3f4884f0756142c1d98595012901361ce83a1072e2fb41d18aab02ae184c01c8bef03e20fa41be8519009a014452085a301162c74317863b0c7218d45fc8c0117e62fdc3f4884f07560ecc04ac9510301022e32b86130caa0ea4045809517e604c43188c0117ee213c0918be28117075c45a8dc9256e1f1c1ed80c480a30df41d183a1073a2aac1cb8bed02ae00e45f78051035603841f4804d0a32184c0f883eb016a2c74049808b116a010495b8bfd087e03145fd82d50e0a39e45c940b58cae184c317863b0c6a0d945fc8c0117ee2fac3f4884f0756165447886ae8117146432b86130caa07c404a809317e63724098863118022fdc42785950f8d014628c8bed1556055c32b86130caa07c4451888d0236266c413815d163a02545f981310c6230045fb884f0b2a194a026cbed1556055c32b8613006200ec520930502de047407081ab1146046c4cd8dc9104e057458e83a903a900e61d183a1073a2aac1cb8bed07d20df4028804d139e00e40958157017606ac0d680e100c22fc4045803102de038c205878a81170df41ce83a1072e2fb41d18aab03e2014402689cf007204ac0ab80bb035a01845f880b50c260fac0458c010c7604c458e8bf30752075c28788b5256e10fc3618bfb17ce1cec0e7408b86fa0e741d0839717da0e8c55581f100a201344e780390256055c05d81ad00c22fc405a8613109e05d4317862b040e2c745f98bf70aa2022c28788b51b922ff43e392b70b3210fc5208bfb0d7a071a0bac37d073a0e841cb8bed07462aac0f88051009a273c01c812b02ae02ec0d6806117e202d43098bf90fd2172c1d08397073a2fb41d583eb128a222c08489a5087e20fc5fd871f039d02d60958613016a05d458e862f0c762fe460083ab06dd060644a89a506da1e0441e41758256184c1d4809517e6054c098862b17ee30045fc884f0fd2172c4a28827111608043e389a503aa158c41e40bb97da2aac09581570c26228c4cd88270236057458e809517e604c431580ba82bb184c317863b0c722fe46008bf30756062208dc8a3104e37245f68aab02ae184c2678b1d0c5e18ec05dcbf918021fa42e54039873a0e8402689cf00a20e8c555839717da0df41f583df0cae16442da85a90b6e07a45fe8bf714820d2c05c808d00720b3c0af805d00c2225c5f892b7087e2fec382877708ca132205cc07b0356229c701815b030204740f58b1c80f705c40d04039873a0e842db8a410b6a2ff41a588530b522fdc1d18aab03d2164432b81f1072e2fb41f4837d07d60f7c046803900c202e405d8bf1023606ac0c3817102e62fe458e81e7023a01ec30e861f17e630043f68af08237229c45592e71c060f743e98181074e1874044cb1d17ce028c5f940398b6e290401c8b93006216d45fe834b0b522fdc0f48591035e228c45388a90ffa380c95b815b0f36049c5fd8beb0d82389c1378d6917ce088c38f83a705960aaa026c3a307420e7455581f1072e2fb41be83eb07be013452080890cae16442da85a903d22ff45fb88530696046c01880d301a201740d788a7115622347018181163a027404f8be717e60e9c1a1861d07ba2fec32982c90a122e4c5f886c10e0a29e208dc34b10a60c5c167817102e601740d08b1d01a602740f3804f17ce04745c983a705920da2044c39d07420134520805107462aac1cb837d07d604ac04484d701a60234018804f17260d1c0ae80e10236038a0aecbed1556) (ReplayFast.packedGroup 6 0x4ac6008591025a16c4067412d97da0eac34f8bef17f6145c5fe86c50d161a3c1998beb0f320d043e68185130a4d1c4e789510ce2188c3138be7079a0b12067c59103e216ac2dc8bf701c6187c4a8865311aa07d44b9888d00ba273c3b082170356033c39081730799022602883a1073a00e45f7803f17f6145c02680b507462aac0f8839717da0df41ef812d17fa04fc60083ab018a04ac2c885ab0b7216c41918bf701c61f7430f89510ca62694446883f03561c843918173011201ea062c04d016a0e841ce803917de0e8c555839717da0df41f5860d0c12180c5f88bf517f2166c062413f87be0fe4282881f0fa204aa096c0510d3e0e841ce803917de00fc5fd8517009a02d41d18aab03e20e5c5f6837d07be16840918c0102360fe42828bf9103e1fac3c9868b02ee04ac495812d099201740d688a725ce4d1c3e9805f0c2a29042d68bf6825b2fb45fc817707be0fe43ee85050b4207c45f8844117e632dc5148b6882470e841ce803917de168402680b507462aac1cb8bed06fa0fac091812b0c1a180c5f880c517f1048e1d0839d01762fd41cb8bed075600e45f785a1007e2fec28b804d016a0e8c55581f106fa0fac1ef865f01a22fdc2d68a4101c604b4311862717e62c740918beb0f32051c02f82d9059a25f44e78be725ce028403d81aa825b0d2c0f887d507de235470182d900ba057c4e7803101a5034630f879712a2269441e87dd064502ee1d0839d00722fbc01f8bfb0a2e013430483af02562fdc2d9861f0f2e0f2452040518d3e0e841ce803917de00fc5fd8517009a02d405d8603025604b452080d1023601446008bf5075e16c45fb8bfd0c3e1e5c1e440d18b221a2438f869f07420e745f7851707462aac0f883df0dca20743b587610fa216ac4b983f517ee254430f8c0080a30e741d08039009a02d401f80bb0c0604ac0968a410b22014438f8bef17f6145c1d18aab03e20e5c5f6837d07d60f7c08d8c01075603442d5832317ee1f7430f891681a330041d586890e3e1a7c5f78bfb0a2e07c45fe86c5069619d4972874f05b2273c05080d100f600c443a412d8b221a2438f83a1073a2fbc5fd851707462aac0f8839717da16e42d68bfd0ed62fdc08d8c010756187c3cb93788177014426586890e3e1a7c01f804d016a00e41d0839d072e0e8c1be83eb07be2fe4031808b0176025c2dc876a80c71c7c1d0839d00722fbc01f8bfb0a2e013405a83a315560e5c5f683e906fa0fac095860d0c122fc45fa84010b360314600874b17ce018c4b988ab110e061c22680e101c600c40b740bb87420e5c1ce8bed07462aac5fc817700a2132c38f869f00722fbc01f8bfb0a2e013405a81f106fa0fac1ef865f0b22022c04b85ad17ee185419187c70fba0cea04bcbf50b222fb45558bf902ee2fbc5fd851703e2290407182ef030e2fdc45492e70b561c743e98bfd1c5e018c30d8875139e00c41ec408b87420e7401c8bef007e2fec28b804d07462aac1cb837d07d60f7c1d7808a80a31c7c34f83a1073a00e45f7803f17f6145c02680b507462aac1cb8bed06fa0fac1ef8bf30e8201445fc80410c120ebc095808b97ee16cc1778a4080a3180c344811b0e9a1b64191404197ea166c28b81f102ee185c4a8865312e622343348e2f030e06b45c989cf01c601740258b3c807f013405a83a1073a00e45f783a3155607c41cb8bed07d20fac01f8bfd0b420104600808b0e3e1cc439b873b0e722f9c5f9850b00a202ec3bb869f012e2fdc08d8bf90c2e04b43298b1d111a061c07080e300eb04dc03a411b8c061fb419140978a16109430e87d50f8e20ac498844b09be00c4046809702ad01461d0839d00722fbc0208c01009a022c39b8731007e2ff405a83eb0c120ebc0958bf70b6629041a580510eee02ee380867881170fac1ef83f9103a1c92028c3a307420e7455581f1072e2fb41be87310e6e1cec39c8be717e60e9c1d981830cf20b2435a8b9280830e841ce803f17fa01341cb8bed07d60eac05d812b01162fc438287770e4a1a7c38f8041075e16cc5fb8a410c3e1e5c975893900bd01061f583a1073a022c5f887050e4a1c7c3bb869f009a02ec0958051072e2fb41d5803917de00fc5fe85a100822fdc30f879725d626849a387cd06922e4c19186b5155d01061d0839d17ea1c141cb8bed07560e8c55583e906fa0f7c2d68a4101c6046c3cc8beb027e2c740b98627008221d40eb8031007602340abc28b139d04fe09f833482370eac02f897b12fa266c9738841030e06bc5f98bf900ba19aa045c04d017604ac02883a1073a00fc5fe803917de0e8c555837d07d6124408d86270c46187c58e8bf317ee0ebc2d68bf51482038c08a840102462fac3cc90bf083219f404541239a02093404f8171139e00ec43a411b82360e841cb839d0fce2fb208dc3a307420e7455581f1009a02d401c8bef007e2ff42d085110f8e266c24880bb02560e5c5f683ab07d620f441f87970e3e2fdc39283af0b5a20743808bf501c6045420c84012181031628881f102ee1fa422086190e1a2fcc329808d111a080426781ad163a018404f89ce81770e841cb839d17da0eac01c8bef007e2ff42d0804d016a0e8c55581f107d61834410860317e21c945fc85110e3e1fa430c891680a30e841ce803917de00fc5fe85a1009a0e8c55581f1072e))))) (q (q (q (ReplayFast.packedGroup 6 0xbe1d0839d17e20e5c5f683a3155601045fc81770be2215401c850703e20fa41be802f17fa02cc58e804d00be273c0308051035a4d345fb405f873a0e841cb8bed07462aac01c850710aa01045fc81770be207c4296852317de2fcc2d084770f8e209c2e4405190aa07c403081ad18824b9c04687d3154a1694520404d8be207c4070818725ce1f4c2d28a4101ea2262017c3a1073a2fc40268c01072e2fb41d18aab00822fe40bb85f110aa00e4333850703e20fa41be846f0a361e9432d8bf717d60e9402880e1030e00bc9738b1d0fa6166452080f50a81014633386610abe150433e846100021072026c3a1072e0e745f683a3155601045fc81770be200e433383e907561fa430c804d17fa11bc3c98b031079013630c83a1072e0e745f687e907560e8c55585f110aa00e428381f107d20df41ef80b3163a01340708051134a25443518597148201d45fb4051907a20fc3cb87990e421c8c5fb8beb17e62f9c0518d00809b18643f483ab0be2141c0f8818700c64b9c41e87d30f261e642d28beb148204d419a404180720e8c1d0839d15560e5c5f6804117fa01343ee881d0fda30041d5805f17e217ec02880898a622fda031c5fb0a0e07c44cf89a525ce254408185a1139e14b45f7405f8a0e14a4292851d139e2fbc5f982d90d42188c583404d87420e740208bfd00721964283866107be013429485250a3a273c5f78bf305b2168435083230dca1da44b4853113122fdc212861d0ad61e4c3cb83f5180101462cb88550072141c33083a307420e7455581f1072e2fb41d580d0809b0e8c1d0839d15562fc40208bfd10aa1d6401c86590a0e19840f8839717da0fa41be83eb07be0c8c372804d07ea30041d581b11726014455585fb0a0e19ec341868104e21e2400380e101b214c40888bf70096165c30f89cf00c22352026c6e517e217ec5fe87590cb2141c3c9804d05fe19cc33d86830d021e24070853117ee1ee43d9859707f21c7c02f81ab02e201ec6fc8b9a80bf229c45493470e3a109c1818b9325062f9a026c6590cee1b441fc8be0808321543ac80390cce19841d083e908de196c3458041064619ec02680518dae1c5a026c6fb0cf101061f480390cce11bc3c9865b0a0e0e8c1d0839d155607c41cb8bed0fba1fb43f780f118021adc1d58bef0a622fdc2ca861f107a26844d2884912a215ac2fd842517e214745f94039873a0e841d18aab072e2fb41f483eb007217a431e86470bee17ec2f88bf517e22fe40208c01075601345fe85b1025611bc32d862b0f261a7c5f9805117f61c8497589a30e3a1d842b386e505ae1bf45c987ef0d7203c2028c705012a1c9497f86fc809b0e841cb839d17da010460083ab07462aac01c85f117f217dc5fa833117ee17ec5f886490c7a17a41be83eb07be053c3cb8b1d0c5e04ac2d785b3148201445fd870514f2013434f87dd17ca017a028c34b17de2fdc3cb8bed07561a84055814712f60b64166899b139e2f9c975809d0e3e1c841628bf303da3462026c7050df901061d0839d07462aac01c85f117f217ec5f885f717ea0aec2d785b10b662fbc5fe8a4100822fec382811a80830d2c1ef83a1073a0e8c55585f117f218b43f683f907ea1e4c38f86470d4202ac4c1871d0ec200fe37286fc80730e8c1d0839d15560e5c5f683e906fa0f7c01c8bef009a02d401f8bfb00a20224600808b0256207c304860307f2196c5fc871f17fa1a84031804117e5022e1d0839d01123004028803917de00fc5fd8517009a0e8c555839717da0fa41be83eb07be197c2c8808b012e16ac2dc8bf71482038c17787ed07f20fd438f87a10f4a2fac1918127067e23e40ad80b9112e357438e82690cd22e4a04bc3a1073a16440448c0100722fbc01f8bfb0a2e013405a83a3155607c41ef8bfd0d42025c4a887c7130a25cc41380bb07f20fd438f87930ace0f5c3e640bb87460e841ce8aab072e2fb43ee87ed17f205dc2e5409787420e7401c8bef007e2fec5fe86a1011602246008051009a0e8c555839707be025c38f83f90a0a1fb43f58bf90c2a186c5fb8b1d0b5a1eac2be857903ce038c08a8679218a26640cb409787420e7401c8bef007e2fec5fe86a1011602246008051009a02d41d18aab072e2fb41be83eb07be02ec5fb85ad1482038c08a80c50fda2fe430b8096818b0fd4869879300be25f485992e706d606aa05dc3a1073a2fbc5fe86a107462aac0f8837d07be158430a861d0c4216ec5fc8bf3163a1fb41fc874b17ce0b341d68beb0d62063c29e408b87420e740448c0100722fbc01f8bfb0a2e01341ef83af0b62022c2d98bf717fa1fb452086a107f20fd438f8793187a0f24166861d17ce1d2c5f9408987420e7401f8bfb009a00e45f780c5025602242d88bfd0d4202ea044c04d018a04ac2c8805107420e7401c8bef007e2fec28b80b507462aac1cb8bed06fa0fac1ef808917fa1a8409186e5103a033c30f8bf70b5a2904071811521a620c4419805f18721d82067c6e503e225440fa8973139e1d8410b872117ce2fcc4428da4811316440f885ab0b722fdc52080e30c3e1f5432988d51c06223402e81ab02e205cc58e81e7023a0564018803b01a6273a028c3a1073a00e45f7803f17f6145c02680b507462aac0f8839717da0fa41be83eb07be1a7c02880890dca207433d882107f2) (q (ReplayFast.packedGroup 6 0x14c296846881771e042a940b983261aec0cb40b58f061df493e40b38a7a16f424e40799702178c623837900f2065a043c5e1010e1502055c58901f632c204bc7830efa493a04ac58700f9024e3c0877d2019022e045913f0b0e495a045c5850b1244b2044cb9d0225021e33a85e1071e14fa03ec11f0a8101ee2ef853e80eb210c36c874e80c7199c2d581ed0a050186315850080bf0dec1dc827c80970dc41d08d94808315644b885590a7200fc21486610cbe195433a86810cfa14fc06e8999091a163c44984fd0082012c18a40518efa4782025c04b009b00a4889404b805203b2020cd5d05861ebc47e403f8836000429f403d8cfa4b04521835d126624da01dc3b703f500e61cb8124805f0e841ce839707460fa41be8bed155607c401c85070cce00bc5fa85f7007a00ec4e7852f0a5a148c2948bfb17de2fcc5f88855080200fc07080e302d605bc03a803100961f5c5c984d10d4a113201fc3a1073a00e401d89cf0a5a2fbc0178bf50a522fc4200852f17f621541be83e9072e2fb41d18aab007a17dc28381f1267a0e841ce80390076273c2918bf30a5a2fbc2978bfb07462aac0178bf50bee196428381f1072e2fb41f4837d07be188c30e86170c4a30045fb8bf9163a1fb428d8ca907f20fd45fe8beb0e3e1e4c1a086a1074a02ac972897d059a4b9c5f381ab013a01ea01dc02f00720e741d083a315560e5c5f683e906fa0f7c026803b0c8600fc5f785250a3e14ac5f88bf317f6018408186230c3a185c16c88a918022fdc5fc92b70fda146c3cd8ca917fa02345f5834100f60e94469403f87be0df41f483a3073a0e841cb8bed007200bc026803b155600f45fa85f7008201ec0d588a7268e211c01f8bfb00a22fcc28e8bf10802153a028c0390cb20e741d083e907be188c30e86170c4a30045fb8bf9163a1fb428d8d0107ea2ff45f58793068202aa01fc37d07460e841ce8aab005e2fd42fb8397007201341ef8bed008201ec0d588a910ae0fa401d85210a4e2fcc5f886230c2e01846008bf9034a1fb401f404187be0df41f483a3073a0e841cb8bed007200bc026803b0c8619642838661155607c4046804117e6188c30e861718022fdc5fc87ed0a3632a41fc8bfd17d61c7c1a083a500a22fec293873b17e237e45f380610bce0b2c0b888d280a30b6435092e4808314742908bf117f6018461f810280772aac01e8bf50bee196428381f1007604540208bfb10aa194c44681ab02e205cc58e805f03cd01060578aab17ea17dc283852b0a4e2fbc5f880870802018446a89491b1100ee555803d17ea17dc333804102de290402888551a7a2fec01d852b17dd0146333850703e223543298061111a2fc40d5852500f62fbc0468051176101065558bf50bee141c0f8803100c62fec42a87d70ca64adc446843f008206aa031c0af17ea2aac295852717de2ae45f88087080201847df404d815e0f7c1be83e917da2aac01e8bf50bee199c28381f101c2038c0b5816f0062018c5fd852b0a42149c5f78ab917e62fc4043840100ea01846c4804d0ca5018e07183e90cce03840b7803102d604741be8bed007a2fd42fb850703e22154031806117e2149428e8bef17e601d43e38dc91312024c58e813717ee10942b640758c3a18945fb81371639018e16c8bf50bee141c063887f25ce06b40b98b1d00bf04dc097853c807b2fd42fb86670c7e166c2ce859f0b262fbc5fe8a4117ee149428f852d0a56146c5f88bf3139e2fec60083ab0e4200f40d3810302e6038403a8b1c807b228c454899b0e3a4bac71787930d3e13fa017c0390cce0e8c1d0839d155607c41cb8bed07d20df40178bfb0a5614bc2938bef139e2fc401e864d0b4216542d18bfd17ee290423781c500fa071c1e98beb172603841d282d5067a263201ec3a307420e745558039005e2fec2938bf10bf614845f9852f139e14ac5f7850703e20df402f80e1020622a444692b7007a194c1d9861700c500f61d183a1073a2aac01c802f17f6149c5f8852f139e01842958bef0a0e214c1ed8bfd018e01f401e8b9280bf0e8c1d0839d155600e40178bfb0a4e2fc42fd852f139e01842908bf30a562fbc3338507072e2fb41f4837d07be0144026892f00be246c1ff844907061094031c08917f1017e3c48038809b223408481ad01820106046807a805f00e4333850707460e841ce8aab03e20e5c5f683e910aa01045fc85f1005e14a4292851d139e2fbc5f98617009a2fdc1d98595084a22343ea818710560384028844907fe1e22028c031007605bc520404d87420e740208bf9007200bc28e8bf30c2e14945f78529139e0e5c5f683a3155605dc2f888550cb2141c0f883df009a2ff42d086a112a21f1c4b988271c5e1c7c3908c0107f21f742e5404d87420e5c1ce8bed07462aac0208bf9009a061c0708039005e14745f986170a52273c2f888550cce141c0f883e906fa11bc28d8793180214cc2c483ab0e421bdc585937902aa2902026c3a1073a01045fc8039005e14745f986170a4a2fbc1d18aab0be22154333850703e20e5c5f683e911464b9c4cd87d30b422ff4237851b0f26068c600402f87420e5c1ce8bed07462aac0208bf902ee17c401c850706fa0f7c5f8802f0c2a185c30d8bf717e62c74291851f139e2fbc03082d9035a3104454808d256e042c063803b1481) (ReplayFast.packedGroup 6 0x23e039808f0052298a047c241011e0bac33e868502e200a40fd81b30876103422a8451082209ac06e80d90fc642340b482f512d62a7c5d188bd07e61f645d586e70d5107ee4cc81f381ba44c20d9c673086e16143c0818581ba4552047c0730efa0bac34080dd00524522039c0d9030a01cc186892d05d61a04039808f0efa1e0c3c0927905b649da047c08f0076038e175867301c62cdc0f6806101cb104429c40e38852038c31884c6811f01cc1758673086a1154340808f0efa3e92047c2eb0d021df400d907680e701cc4cc8863011e01cc01d82eb0ce6038c227845101ca06cc21c85850efa07ea0d9c2eb0822113c496842900c214e2072c675040e13a416a848c81c70bac00082fe811f01cc175840d13321df43c090c7011e436a039c0dd06060c5c19180df05d6114422a81690822103433986810cfa00ec18e82f50d0a0c2c03981b30eb603946318a530dd61b9c0718c770742198c1b885d1060201046398c6d08ee44dc0a68f9c81cb0bac342830b05ea19cc340867d00760c7420881b30eb6103416c80e5149e0b3c3738acd0cc60dc42e883010a72010452b858514a22b8423b81f314b50b66175868506160bd433986810cfa00ec18e841103661d6c2068ac30dd61b9c0718acd0742198c1b885d1060214e40208ac70b0a2b145708477159607ce3c39264836731d456480e514b101ce17586810d0a02641f982d918ea32046338a590bea214437681f30b3e2fec1cf8073036e06cc6ea89ed00ba010463d8515065a31ba16cc2eb0d021a1404c867310aa1d7c3ae83310dce31146318a4f073e01cc2fa81f30b3e06dc0d98dd513d2017429c804118ca0b646308cd50c2e2dcc59c433190aa0fcc63b8c6914ba1bac2f981f30b3e2ffc1cf81b70366375402e804118fa31c4196c61710020e0a191c67305d600ec1818001086a07b431885730a66106c28e812b095224b470c431d99ae379421a430381be0c5c17a803b05d61a14185867d0d0226643be878324b245cc931892d15261d6c06e820b20ca0c0c898431780761df418b82eb1332497c339801d1f4e1e0415c858524f50c5e06e914e861b0bac34089990f590bfe20d853303d90bb63be878124c106161cc82eb0d0a0c2c34082ed05fe0c3417a82eb0cfa1a0434286730efa47b48fb875b0f0247ec2c282b9087209ac0c28de517510bb64cc82ed00a10c364cc805085ff1df48f842ed8efa000406e910b027a008c82342eb85d60bb417f8099004603748934303837e2d0a176c2ed0efa026406e91270052253a17fc09920be0bae3be82ea85f71df482f42ef8f024182175c09915660bac176c099125a46fc0148ab285d7008c82642e58efa491a16fc0c9032a0eec05242dd835e03fa16dc585055d081e33984350cea19cc21c848f040e122a16cc439165e029a16bc8150d890b562e7812a82770f0409d42cf8dd61b9c0178a5c853b05b414e820e82930cbc0a441938bfe387420b414781be064a073c695028d018e2da806281c7038c07342cd8b5e4cd20d5c4eb03550b2e06e82e483b30ed40ec40b58f0202d2067c0d9019d0b260048afa81b7036c20942c18dae36f215dc69309c90ab60088a9084c3002413042ab801e237a14ac00905b503ce33f80f2835303740d4403b8d2a00ea145c4f714f9021e06f8086812b037404a42818c061e9a137c68f1a2d06e634a81b8849b1a5c59f422586720bea10bc7b90c661ed2099c673086e000c02a813316a90576000868d02b900ee66c82b708561b7411b893f00760a02101c2df19220b12100d0530f0241e20fdc78121b507e680b8779202907d6290875683e31df47a441d98c4e07620f4c7811e9503f60f4921901fa463a0f7c2ed15cd061e0c3908683d71de488e41e983d20bd417b90c683d30ab484e41e38ef2472a0edc1910a81075e7a587811e850756319896e839f197c33384c0838f1804314812a838b1e0480f41bb8d2e161421841b182e6176c09541af865a0c9c09241ad8dbe177c24341098002042421b41ab8d2e1b8c2c28679055e299c0d385cf1275069e2c284e90d2e175421b41a5832214e20d1d10b0efa43fa0d0c683110a07e45e5419786ee04920cac0c91429064e2f0848909d2138429f85410172169c305812a82bb114c0ae40a7814e0f14054407980f2000a0c4c289092e23fa0c3c2f505fa44720c2d1871ef6091c8f6418389ce113c2194181894604aa0bbc001065e1ee40a281051949056e64e858d0d2e04b465880dd012a171c20a815a81f3138407c417587e224cc33b86750c820bac36541738a8214fc0b7c57f0ab204aa0b5c6970b15057e271848a82bb19f421b843507da19f4084415b9c3a367459b8c3501ba0b942e389eb11f61f0c2e7830c82b303742bb81650289055e0ed8161028105560a28ca50f71053e303812a8143148c0504147858223f41e1823a827f350c417413788722534308412f8c5e2e52096c001024f1a5c091c585023f150408dc53d08722cdc31585ff1c3a04aa08ac6d7052904461c8831c821f1a34365864f0d8d042e16e83f107c61b840fe41098c620ec2081c4530d1a043a058c4670016250c058800281f712544aa40758d2201d207ac0850005034629f853d0b9e15d409540cf8aae17aa050c0a10e69031e26a849508f503163c0877d22f10306003816100b2))) (q (ReplayFast.packedGroup 6 0x13a41bc43c9807e19dc33a89790aaa15641e4844f025613a421c43c98cee10da1e2c77920d90f0e91488052441042634b851d0f0a14e402b840b02110ed606e808285d3181c32540d380164d4a038c2e90a5201c402180d2876703740a243b198be19dc47d43ad8336431a0d3c697034e299a1d5c4ed09d21204259836508ba10dc1a88539000216cc4df41818a4a11a201fc3ab0afe15cc0c084e1085205bc16a803e875715fc2b98181075219dc4a6857f0ae6060416a8488875303e416a8486806b00d4731426788ae0b54095848904ce323c06f83828233037c08c414789da051a1d3c86114610e962ac853e87471b841d0c32103aa1fda1cec44f073a10621cfc44f12a62ae4339839d8a3a25321ccc99d03aa25fa16bc68d08a619f416b438d8002015c20f41ad830215640d685d3083906fe889904f037e458a1bec24306f90e0e05380d316fa0f8c56a4181895206021c0c6d5095e12940e3838086fb16140ea4379808204aa0e6c4b508c6002c0e643719c16180462f436f8d0212dc2ac85d112e10db609581910b061502181c92706050dae2c280b30f09064e34d853d032615021adc68d166e0d6c21b435d8d321e142c281930a7904662f08350822704641ae811286d3126c43e840485ab175c16a4365895e1294095435f833601ae035840486bb0d5c25d435b88b604aa1a5c3bf076e0f8c1ef8ae904f10d2634d8347925a2f5a1a1c0950b0e30d498f886f079d0d06893877922510cfe02b8d28863b17e42d7812a86370c74189831b067b3fe43bc8ff6867705842f243318ef23f9a196c28304090c8e12386aa863b0c6c7fb831d06361de47fc431d863a02ac18d8fed00563f3218ec31b1fba0c6c0168fec86371df418e8fe7063600b4802431b8efa0c6a18ec77d063a401418dc31306350c763be802713250c6e3c0900c8627015c189431781be09da189c58500f90c363be812982520c4c44f4129861a04a404a802315190c36186892d14dd0c36016889f00520c32189c02d004e29bc4968128861b02545464303921e11f201cc3b900710aee03b87b6846b0f8c15d413784b608da01ac057000212b496782ad026e122447480351c3a113c27684e9141604aa09bc057046a19dc242813685ff00840168f6c85d7015c96782ad117617e42d784ef0255059e02b816682d70c6c29c4167a59e12b429a824e81c7038c0b3868b0d1e05ac8d2802d231105ae3c08adb0056463a0b3c9f72325038e0b3816b01c60bac36a82ff010a1e048ca42ff8f024632175c68d040f015c33c416b82ce0f5402b86790daa05ac04288d882d7287c8ca41678486015c0ae816707aa46cc40985850cf21bc421c8483090a01040d3416782ba038e3c091928133074402b8001086a05ac0fb812b26c6122202bc0e300ae0bac3428adb01c6015c04c8a0281c7059c071805705d61a143398207003a3dbc42c82b885b711442b98436840f015c17586852331059e17586851332015c8c780e380ae0bac342899901c60862072c20702cd038e071805705d61a14339877d0f06394c8dd81d10b0a2b7a071c0e315ca1df402b82eb0d0a2bfa071c2db00ae0bac34286730efa1e0c72991bb03a227842c280e309ce10dc0c880e485b70bac02b86850ce600a400e8f6d05721e042c2918885b31df48db40738ef2486a017c02f06e1015e02b80731332151c16c805700e6266401491c085b3015c039899906250aee1748a1482671dbc82a4057800204cc09e80dd007601cc02b81fb2079015e0998057007601cc15d877b059f00948e742bb80e60bfa02bc0dd05d604cc000813d0076015c53e84550365015e17581330576015c22884110852069202bc13309e60bac34280dd0576000409e803b0d0219d433984370a6e14cc2c28573007e04ac30684b906421fdc1ba8377176e09f415283f100ae06ca0f2d03d004643fa0d9c1b302d300a40b441b38366407400f8f3e8367009401181b283a31144575413383a201cc4e281d100e60bac33e8133238a00a4567413381ba07940e8867305d61a0433e831d00e61a1406c87e30266471c8e590a321fe1d6c17e801d1ee60ae42c28573239a0fec3df8c7e826701cc17586810266061e01491188267090417586850fc60364572807300021d6c014801f030e44547ad8ba90cba115409980c9143107960e8807303ca40f406e81fb8052407a0f2c1d10ce60bac340867d063a19d416c82db009601cc175867d0d021a1433980df01b203743f181e503f648bc55a922b0942445c167923283f70bac34287e301ba036406f807303f5079666a81e50c7210e216dc1d105b219cc17586810cfa0c74039868501be036406e87e304160b6c0fdc1fb05ff00948e542db85d60374039867d0046445a0fdc07305d61a0401291c72146456c0fd90fe85b301cc01291c8859f06fc4028b46840f0d6c72241d18cea07444968073059e0b6482a877920ae081c07189e085b324b4175867503a201cc16c8779059e19cc06e820701c610d44f08455223e00747c6420785d61a0410381ab0bbe0c045db84a915290b6603982d8859f280416782d980462572167c77b01ba08ee011912083f71d6c0df82fd1685023e11d893f11da0f8c19a4073811e088c03941b380363d620b4c023003a3d02047c77d05d619f404791ed05d619f401480dd2285) (q (ReplayFast.packedGroup 6 0x940fd40ef80ae03ba0fcc02b203d07c68288059071907360f88f42816700b4059400d80161a040e6836f001a075e2aa808e8167007c05940e98b8e161c2ec853d0796020c6cd83e101d102ce01280b31e8a075c0148f3e83af056c0eb40b383a6009405988a500d207ec014877d204d02ce01280b320b6413404882ee816710d4012839d088e02444fa81f90166110417a81710b8e161c2ec853d0796150c0a5849f1f6609041eb40b383f602cc7d741f9804a0e74223809103f1111e80989f51f62070483244418f0200a48144435873a009402c8223114a024405e82cb13ea0cdc18586c9098610d42498029189e22dc80f443580524092216c77d20c907160e29028873b009402c9063004a016404883c520dd06c67cc877d1f01026e34680bd013619f408184530db20e742aa803d03621db44b3894a88571de490541f58db2210c34881f500e910a689181272251109e3be9126884b1e04933441d8efa44f220dc9f51f7902463c28585150e024429e43f78b8e161c0b083f70bb213621fbc58707ed10660399218882f148427e44019ffe27d47c943f39efe27d47f5439f8cfa10621c6c77d20d90db63c083658efa49aa18bcf830f023e82187c78120dd0546370876480b31b7c2ef815104ee317c02c80dd005a00a48794151805a05420a9c5df02a5054602c85df02a10ab6318842f0a0505ae3bc91a082a3009401490370b8e406a02cc31702a2016436f85df04ee317c06e839e82a301640a8827701ba037c1cf813184ee015c12183f30261054e97a824f06ca12a41c681530a71054618b802d04ca016436f822302a2177c13b92f5049e2b4402b88e102d6204a0a8c0590fbd004600881510559083e1b68a6c822b0c3c092820f02290fee3c090fa87e71a5c40940e381c6101a1ded03b0ef240e21d5c0dd13e90ea620382768703036413b43658946181c25585df07090cb63198a6c80b300b402c42eba0c21e0482642cd8efa4012163c4ad02be0baa084c49b021108fe3c08f9a82130a2432840598212016411f830084db347c196857f0ae60d9211fc6970d2604c42ef85c704461b7c62f848f15a205ae217814f8a7217e41c283ab036504c62ef86df058e134c1a2848d0cae0db202cc5df04461b7c098814f04ee134c246800101b2123c25680fd0e8a18dc172869d00b208fa0a7c5df0dbe09dc1808ad1029e09b4254838502d60e320a7c2770602036407e86df0bbe123c00081310446053c34e87490e8a1fdc1ec87111b0108fe3d58538829f177c36f848f06020e3c17280590a721eac2ba87f707020f6202cc4910a8617e4166814f0b66219411e8241047e01647cb42e585ca48021c7c58106ff1e2c29c41318bbe1b7c34586890262134c1a2848d091e18dc1b6c50507be0ef4986426581ba09da098c5df0dbe099413b80010602123c568826d06fe12a40988a6c84cb1a2c2ef82230dbe0db413b8cb701b203741fd87e3091e2b4407e84ef06fa197c264838f0a72054c2d586890d160c3c1d187110e0a09f4367820f04ca2dea1c7c6df091e13bc0b8838f0b6629ac55b873d073303b4889437d829e163c0d2436d8d12177c36f827725ea2b4406c85030cae1e2c31881a4865b01ec68f85df0dbe1e142bf83990c121ffc1be87f68213204c02b827681d70af46c040cb8cee0cb413f40c58212032c08480c50d2e03aa059c4950b8e161c059423582960f5a065c0c50d320fca047c0dd06d9013e3c090ea80870afc16981cb0ea60ad41978235142a23b4021804f0192032c00183a9141a0e32036c2d30ea60ad41a7808f066a0f04036834a87eb0fd4200432b85a624343a982b5064a0cac0fe4405820601020bac1751651072e36b82b50ea62f2c68e834b039504de1ba813682271c9c485892116dd042620280c502260fac084884d125a105c8728023205d105e015802720310fae2c483ea821304241ae4415810a0d72209c92d263d10462e8855a838f125418d4113838e0fca084c057263d01062c282db086e2cdc21c8abb032204240208112881b0a243798204838f071c202ca350f061df48bd43a58f062ac21cfc029005a43920e3c1c701d700b40759172838f03140bcc313263d005600a855d01b20f9415c839f02f215fc0e383a502550f9600582b908aa0f9421a439d873a0672200d17d0ef645e21fdc0dd066d0fd63c0897487df0fbc8b843d387a610da1f6c587023503161f680c522d50fce8ad877d22bd0fbe3bc916e87db1e043bc9168828305046c2814487d71a6406e8cb1065e02ac2a087bb0cf218b43f98b9a8237037408d43d387a610d21eec2f30865046e08d85c686d7124c1b543db8d22210c66685b115750f662468ad112d90f5e17a88228187030c02a4385899213142aa86df070a29b20a7c51d029d0f5603d853b0bc2017a198c3311fd10f3e1e791cc87a715cc17943cf8f0647fa1e6c783221d0f2e26c8142879301842a04379889e13841e441738e3605cc38c42c587d60b12068c0d10bae14fa0b9c67b19c1044e28f8130802b00542ae84710836115400a83790aba03642bf85870836113c214842d02e604ac302811281f30de407c43c9891619dc21a41478bc212242e3814680fb015c03e43a98002015c20e41b18ab205bc0ed81b1079e10c21bcc55508a20e340bc841881f30f2407c83a905aa) (ReplayFast.packedGroup 6 0x13740d94185a07a1e0c82540d5830a1e0c4ca406f88ea0354081803b00dd035634683ed0076035434684750552097c0ce81b120b207ce3c09082836307143bf801d1e95035634684750552097c06a819d8b0a0d744f08b3701b2067206ac1b10476008c06a41b180461dfc00d8f66833b01841c78500830b47fc0c1c77923f905fe3be91fc82971e0c3be9156827b1e0c3be908082371e048de406f8d3601ba08bc7811ece006c81440ef8f0603563c09158819f1e0c3c091fe8197161c346811a812302447a180231eb5024600d801d203d01be49b894b0afe1404290803c808b1a4c09e84f705160af43a880a904fa14ac022806f1865023e273894c81131e048d6407983021f6c234400d801a067402c808900f200b400f802924a63e7489b80dd0122109203cc089033a00a40478171151201e2047c029003e00b4044800d033a023c00180cb000e3d843c080d4819706740068089005a007c0148059018a023c06582f5019e1e0406a89f525aa03bc92d82692496161c113853c81df049c6589001044e491206acf9702b63e8a067c029005a44bc0938a7681974314093828c811f015c06e931f011e44ba059c0df00f102760778126811f1a5c53b4089805a022404e8241001a02cc02c80d501961044067808f003e045c2c382f30a7a060c2198543087611647c885ef1f3d045e0e98f948197022408b809d019503560448117013a00a402c908b003e0e8a065c00d00b2430c09383d0811300b404e8241016601640f980890b8e161c1f685bd0bc6174429e80c501aa033c179808f086614b495a88d7015204140de82a7028a0c4411488cb118e21b443080cb02fd035605981f30112171c2c3809d0a7a075c2a185bd024e007c08b800d0f0206145a990be8113007c04e800d011203540e9823e81ab022408b839d0019022600f81f3022e02740ce80b3044632c40a580d50aba02240d8414b8b1215042de8cb10a863d4c0a592d516a642f20f9c117013a00a4006801f03e6049c166878103a63d9a0f9d08903a63d720c2cf5513ea3f120a5cfc113ea3d4a065c3630195045e04e80290482003402c82f512d61e0445e88c11192239408b814b005a022c0c2831105e20c6411441858a7a05142a182348297003402c841c822f00343c0809d005209040598059005a007c0fd896b1186249443582f5022e000c0a585c70b0e04b42de853d0a86075c6738401080610ec58c8432829706144fa92d50296401c92481c124c1052e4b588c310d64b4417a8cb10b12150c1eb8ce702963ff40a2830306960ca408a9002830b25ac461886d10d60bd40708f9b196216242a183b50a820f5c67381bd0b7a052c79e817f028a0d8c194829c822f000c08b812d1ece27d496a8fd5085207048aa411788823d7496a9123038244c204ec00d0f0200a404e80ef0efa061204ec00d0efa00a401681f2801b00a4016800d0a8e037407786ee801b045c059809d001a081488d810d0b0a055a102c0b307da161c2e386930a7a150c0eb92090d260cf47fa89f5003e3e22006c117013a485c88980b30db20674909805900f20af4062827d05060d0c12082051186217420d90af25324a6c00f8495242a3e040069200867b16f45a9409d80b202740fd415783d6447a04ec117016610d40ab809d1f9a27d4225409d8686161c2e3853d0b7a17442a181d7003e0fcc955849109260cf479d83b51f0e2f2c04e818a867b0fb434b89f506790d0e7f689f514f5055e059811702ae10d41a1842b003e3d6c96a911103824472215c0b3088e0fb42c385c70d2e14f42de854303ae10aa223c2410cba485400f8f81001a111c9004435886a11346f18fcc889b104406780d5011e3fb427388c5067910d621a81d30897007c7ad44358822033c047841b07da161c2e386970a7a060c2de854308572d4c215920c8837074c53d4343a10e42bc2c385c70a7a16f42a181d7215a2d4c20d801f1ea1075e2e385d10b0e060c0eb4157822e06740ab42699f4627d48054157a22e484c2c385c70a7a16f42a1801f08923e140348b532409045e02c8117018a445421a9210822f2ab40b8911524220d0c34b89148217116421940db80ae4c3a060c6970cf1022600381610112042c08b408982c2001c06089290cbe16a42d780db0111045e1348117069e055a224cff113ea3e12220cfcf13ea3d721d1c1d31ebd0676016819d074600a402b86e101e21e043b280dd22650e8e016819d00ae1b843b280290a8d0b9691080852405067603c819c859b1e0484741759476092c22f8174833b01640ce92d5013600b400f84410f023e020cec02d0339089e2a1849e833b067411381a9003e00a47ad877d1ec9089e0ce801f0361067605983a3044d05d6273868d07a616140ce85d10c120e840ba8640844f0b9405983a30dc201640628227089227d40e983950896130c16643ada5a20c0a166c0fd06160b3424a8ac30efa0eb2225c6e10cf603c4176444993ea074c7f690af088f070490c4227888e01641138003025a0db21d1c68d1476092c22f84dd09ce0f4c2c2819d0ba218241d1444780b21b849088765244a0c4c44040b380b202cc06280df0719110633e8daf1f3510d62c38aee871b016405981fb80f20312059c02d01660e340fd439d8f0243221c6c0dd004a00a4811878101de40a20fdc0b301ba)))) (q (q (ReplayFast.packedGroup 6 0x2fc009808b0182090c34983ed03a1022e121801308461e04060808b01b6064a060c2430d260fb48a040bf8182000409680cf017e004c0919050817f0304000810704ee008c067812d020a046405f4105820e033c060800104ee008c09689c300020fb433b8104820f008c06780c1025a00040099227222a4644134869b020e042a08dc087023221ba085c77f245104161a885d70b9e00042c383cb0a7a4d5c08282d504920064270810a819f033c060812d0002046c091c27703c9046e06780c1025a004c18740cf8182033c0008123025a1e0c13b811a8247004c0968088819f033c0608001071a048a067c0c1029e05fc0968001019d05fe0608001029e09dc011812d0349053e01180c1025a004c0a7822e820f03040008106829f030409680130d361e041f6913e819f09dc0674123825a02d2060c17f0246053c0609059209a1dfc82b869702fa015c04286790daa414a060c17f038a048c0a78025035646fc11f8057010a471c36a877f0182473211fc77f02fa47320d5d1cf0052329c890417f838a053c001817f0f0603748258029205505fe0e2814f0f0600940bf417d8d2e16143c281ab0a7a175c6698431170a05f20e2c1230006015c34d886e8247053c0098123038a037411f8259a3860094828423f9496008c0d64223804a47a20e2c14f038a004c48141c58026053c09381c483e307c400981c483e3152491441c58f061e0493741238d36004c001805701ba07145eb8122838b053c009802320a206b63c19070829f07c40e286df0bbe171c10f81ad00ae123c5b5830110260ab40a741ad838a177c36f807b1a3e1e140d6421f8bbe1b7c993831300ae0abc03d81ad8afe0e841d781ad09c2121a083c1270026041a104c02303b507c609881c58006071400981db01ba008c0e841db83e2410a0e8d0f5001a44120e2c0030367015c1b34163a0ba02148344123a24a021489c4107871a070a074c2f9230d033684c82f7215102561558057000500de2c286970206048c02b81d1166e10e433c82091575004e136823f00261a5c1f6829d006e408412f888f04b2409201bc0130d2e0fb414e803704461a141f281b2802700dc136829d044603340b1858701ba01a408385c715de14f42de85d90a860f2c9ab81db002603a422c8433099611fc48e92a504024a5c17540138b0e2bbc06e85c70bb20f2c29e80950352004a0b1c26d047e0712066c26d136609b406640d58db204e406a41078b0e03742e38aef0bb20f2c9ab810700d21c2a083c0dd0b8e17642c38aef079614f434180bd0027004c1fb8163020e087a146c0290175087e10f82e30441060e0c1828c84d3161c13442a9810a1e0c8a6429d806e097c006826d206a00dc12f800d04da1caa06ac58501a90a4e1fd90f0851b49443bd924c82d705ac8cf428ba222096488c425f84be1a5c0c2426d804a00da12fc23f07da052c12f4269966e0f2461a425fa2421dec88e4259810a0daa120c8db233108fe01480368477197c32b857306b5060e3bc877f249d01be8ec877923ad01063bf8182806f11d4020803700de161411d831325fe01820abccd9120a2842037c04100de04cc037869b07da008c0ab406f80de08a63c0856480df1a6c1f680230175018634d9303166e064c280806101b20dfa01bc0410d3601bc23a81850b0a278418981ed166e19e410487bb006e0c9c6b042098c6e1cfc28041f38d360c4c33c835d01b2161459b81ed13c207cc39f8743006e072411b41f38b0a1bc4280806106b20e3a0f2c9b3019b1e0c0f940bf87da270a00ac69b05b60ae41f2800b08aa00542bf805719be030c4fa8501019a02fa0d2c69b07da03ba0c2c0b5119905a625891be81ab4bfc1ed80570a79010603780d510321a5c0b48041024e40fc1148085208905a606a88190d2e0fb42c2802302d2049c1708229221101a62c380dd012a01a4577842101d105e63c0854482d3008c0d982b9220103560c280d50d2e0fb401183cd03c9056e8e7877b2395045e3c1817e821f1e044ca406f80de045c065c049025a032c0874117822e056c23a82cb21fd056e037868d02b6012409683ed021f354c3468255046e0efc33f8259066a0d341a98c9705360adc087415b80de19fc346931f00de045c04880cf02b60f3208bc06f012205a2079c00f26a50246079810080df01bc1048117017a097c0d48090822f05e423a809b0352109c34f868d035202f412f8269082a045a0bcc70908ea026c34681790b0a0d744f0823f166e036470c855f034905e60bc824108ea026c01182ee848302f412f8415004600740f44179817a1a340bc824084d30c3498f42418f021df493b4209841201bc0d481e4841301bc0d48209052643ba104c47500de026c34681a9017a0904104931e84831a3498f87810626008c824420980ae442c880910905ee0c0c96881b3041227d41448fca847f1a349788057023d06b6121826c834f15540d6415d8486069a020c6970081026634b80988137057404d423b8d3610120b7c55502dd018e32b8062846b1a2c15441d18d2e0742114c0572629089e2518378840b1a6445f400d83fe00320bbc69902ed07ee346878323b61e048ff858505520b848fa40458dba011201ec68d007a0b5c4b383f108dd01be34683ed00dd06760bf91ce80df01bc0ce41b1893240f20cec0d50b0a) (q (ReplayFast.packedGroup 6 0x10cc26580a308fe05b44918b0907dd011600980150b0e037409381930a7a075c037800d02d5010600a80dd0b0e14f42a185410b7a049c5a98092806f004c00a80dd0b0e14f40eb8193024e152c385815902ca11740a1843303be027c199834f00b500d600a858701ba064c09381788067285c3aa40158026005434b8585086e0934462810d006e299c2da80350626049c47d8bd70066040c1728097010a293201bc09d002900d600980150d2e161421b824d118a0434189931f14ce16d45eb81270066040c01a828b0f060aa489540358026005446286970b0a0c4c98f824d021a299c21b85b50066040c5eb81c905a604b401a802900c500d60098015118a1a5c2c28313263e09340868a67086e16d4019810303920b4c01481fa80672aec020865a802b004c01b801500c200cc88f8029239900ce00a801300c200dc019805f008a01b487f40338026005401b8061066e00d40348033008b00a422540338066004c0228091001204041fe805705ca130c13086cd00fa44449039209240a0c7c539875b192901a687f91bf00da002407a83fd238d00d600992c5034203cc0078a0700ae00d4031806900fb03d40c34069803e3dfa031d1bf01ea471a00ac03700d2466c00a81052399005603480370026011434d82b506921d4c031893f246a005419a8087241901a601b8069005207aa034c0370026011403490ff0692018c00a807c80d300dc00980690692078a03ec77f011d01a601b8013008a01a400a806303c501a60098069006e1dfc3bc807d2396023e34682b50ea6097449f920f246e0cd4043c0f507be4cac707896304f101f6031806d803a3dca034c037002601f4036806923860094087406d802627d403680df09da1b8c425407d802600dc23a806d00fa01a634d806880fb017c23a8e4d22fe471c8df90a31fba26545398085051202cc062830310e64a62036c0131c9a017c01b89f501be2b8c44d845f00c6471c04291be806f0a3401b403580120a64064813e80671b8c0198034807f00347294035802613b43718b051c16317c1b88034806f1e040098037221a063437080ee806f01b401b801304ba02d201bc013008a01b401b80150f02479c01f81fa80db004c031817880d30ad43a9893f06960cd201ac5d70ce604640538305006a14a4264406380c2018a019c01309da2e3c019406180c20632031c69b00d9018633a8677056a0b4c3a982c9127e0cd499583c1052202b42fe80a480bf4b5402b801308aa4b544a985590aaa14cc1ee403f8d1a004c05e809b23e64764042811f02ea00747be4015802608ec3468014807b033417a80e8802b023c2298937002a252a01bc01304761a3427688fb13f6092c2bf8266806b004c2768227007e01f41d880350bae0e0a019c48b18be2ef425285d705aa0e0c2b987ca804b004c2768032802b0f4c0b7839f096e00f2009c015006e004a00ac025002a04ca012c229002b004c00a8099007e03e425680db030900560098015004a161c06e806100bd00960128013006e018c1fa80130dc600542f081470232037c0438b8f15a20c1427480b90c1e13246d0812b100633ec2b98e1d07a9009600980370049017e2e3810125721f0c2e783cb26ae2f4201bc6e30d2e081c0be4025802a004c121806302e200dc02f829b00d200943c1877f246a0214080801b1f19017e3718aed19f60ee4162805e804b00dc03182cf00c61e0401291fe80d3060c031c013002a04c42ef8277060227e45b58057060e204c264842f0c0e14e201bc0130486087c01b818480c317842e3404187c20fe201bc12d0b0a1a5c0098243002a01244f081ed06261bc459b82c900c611ca009c041002602fc83780370082004c05f906f0d2e161400a8bd502c6047a020c061008200dc00980c100d201060098061002a1a1498f869701160102030c01300c223ac3c180618026005403080cb04460054030867f02a101860128015002602fc0308693019e47448f388f901a1033e00a80cf03e6004c0f840cf80c21a4c05f80150026035436c888f07da479c073815680c302fc0098061019e005400981f30181018605f8015002601848e891e70d2e223c068d1e3010a049a030c01300c2161402040bf8026022e3c08910802b022c00a80bf007e03e404c84ad01b6079205fc0150116004c05f803720dd02fe00a8013078900560458015017e026402c8184817f02fc045801301a2004c98480bf802a022c00680bf0132061203ec0f9007e089c0058455086601f420f84e905d102fe00a808b002600dc05f800d018102fe0098015001a02fa082c00d0309034601b91ac802b022c00a8107007e03e4256810501b60f3c04cc03f01f212b406d84a9044e057404c81bb08160342083c0150026022c01b804186ca489a00ac08b002a00fc07c84ad01b60104082c1ed260613a40fb40db82a6347a067c28523850056009801501b600ec22240158e3e0054034c013017d0056045801300d2033c0348013002a041400d8f82820b008c20e40db8f02488a067c20903a10306937877b24d502fe3bf877924d9022e05f808b0182090c00982588183004c05f82430116480c06780c1244d033e12184150626204491040c184862442045c013017e090c04580c103b606b2060c0bf0486004c045830f0486004c1ae8313097e058a045c7830046) (ReplayFast.packedGroup 6 0xac50c819511a100be19c809900320374038805b0d3200bc0158063014d00be04c805d00b61a6400c80dd01be015c03882bf005e00c41a382d300fe024491040318d3221ba017c05b0d32017415f886f05a6010c03f40198672016c02380710d3200bc056808700320d1c7f989f511a1006603880191bc6074c04e40198116124c00c89f500e2016c02388d08033000c15a80711fea0064089803104de1122045c07100b6011c3d8408780e202b4017809900b61a6404380b1068e074c04540b180ba29cc169823d1462230c968892506062dbc904408780b6011c0388699010e00ac05340878132017423a805b00e21a6437282b500060b4c00c823d04de28c41d68086815b01c402d8699125a21bc48140918d3224b415a886f05a609bc9119203047a042490f402f8132016c0388e63005e024496a809d80423cea048c0470d320274053834725aa0242053c3472231027602386990026125c169823d146210344618925014e20140564063892e446c5b782d3123a08f41d3402f9cc601c4058809d1a5600bc0318fee8163016c34c81ca813b018c910402f80e202c404e809900b6011c34c86e505124b54072830b125a21bc9128f8305fa0f0c0a6802f14b902c603190b0813b016c02380632229026619c8040812300747c3407180b61a64209809101ba01c2023c047194d024602d8063012201c6015814a80b7004c02d80710831020e00982ec80e3004c176805b80b601c406e802b0ddd01c602d80dd005602ea02dc01301061064041807108ea061402d80210af60272041c07108ea061402d801301060bb202dc2b502da0ddc370827d1a3a000c19c80b30026096c119809912c6339450a805b015102660e992d513ea0ad40b68377125a4c7c12e83390166026404b8a150ba21fc40f788f30e25020e3be8781010502b65b79238811700847c3408380423eaa038c08b00e22454045836d00e306142ef830113f213bc36a8071056a067c57683770e22257a031c0630105023e34a92f08117022c047877d1229022e047808b24d5023e0098071011e03740c286df0bbe0c042478ad109de0df432f820e811f09dc0c24071811e01c2053d21d00564482052c1dd09f502760108f8a811f0b0c34a8d5d0dd213c436d80ad031e33f409d407f856a28542fe8b3d00fe23ba038c0710005021e7f592032412481c32e9204810b1e0c9314083856a1b8c001819f06563474347837b07c20f8c1c583bb10bd001606480051071014e064800500a50206010802b1ed101c634a84f1058637e40548071046d01fe32c81e680fb0374042407781ba0202036c013048901a613b86df058e054a031c09d02320d1a030c783234d0106036806300d201dc05986e100820374203802100c21a3c03e843d00563d5c03f8027203501fe37080d7056a0ddc13e8a15050602bc4b282df1f9101f601590f68083010403e802d22fd01f6020808313ea3f6424a8b6f123a4a94393919304ba009c81a4041816611d406284cd0dc20084013802d0056010417f808703a6125484c8b6f0336247c48e8923131e21dc412929900ce0a0c13e827f054e0d8c3c7872f02f610fc5ef81d8808302cc23a8027008201f41de4041816611d4062802b00421b8415a890104fa0a0c03f843d0f0201047b8808f0113066c24a806a80ff1b84480825d103501de0348063014e289406e806101ba01fc37084070d1e029402b884d01ba02cc06b82b506ee09f450a8089050610f406e83010056124403b8a9914d20d7c7e440a780d209dc8c8827714a9029607191a8813f129c0af406380d2236405980a300c6027c0158292813f037496a80830f02027a031c07d0166028c370890100c6037496a82fe814709dc0b3815280d301a4120407d80fe0fac03e406380c6018434c80438162010a04fc0211ee1027637180d7056a0cac5768d1d02321a3c1bd83e107c60e2c1dd8271054a0324672409b8dc60d1415084b31796080c0c5405b83c204d427d851f00b5026637080d7056a0ddc43c811481230fac9d380478b120cbc10280470121025e36985410a7e0e8430488088127162405b8085025e0522023c047028902462c481771961023e4fa8fda810f27d47eb40858b121502041c0211edd020634c832f0b12055203fc0270056406a03ec027005a40ca037c4ab060101b616c919680d31e0c3be91ba80c700840158f5680c300b44c3405f8cb634fc32b83c6808b2ef45e584b3054205ca020cf7121f6152c850403786e609e201ac1990675009600480c90546084403f8081097a0e6c07b81b6802b0ddc15b81368027004c00a80dd024e0612009c01501ba049c0128013006a00dc00f8316806b005406e81270026161c0c980250385004e01a8013002a03742c3853d03ae281c01292c50e16073c08681a907da19dc3c48c87058201142a185410b7a2d4c955804109263fca01ac035001a011400a80dd0b0e14f42a181930352049c01b8e531ede466c8c991990ade1aaa01ac045002a037400985870a7a075c2a185410b7a0fb433b8193004a06a40868035140e4b1438587890b5e073c64384330582132c01992a908f100d600a858701ba064c0d480450a7a150c0938037006a45fc8e691c51ee60c8c8e54045802a037400985870a7a075c2a085bd15de049c0228101258a1c2c04185af037a))) (q (ReplayFast.packedGroup 6 0xd400991e1013600847bd8e4d015e009204dd1cb0d0a0aac04d4035818200d48c380c384ee0c1c0214035a396002c0bc824323c21a4401a809a8183045c8e540bf801601048c0405386ae0d5402940b984a2256410d40078202001a055c255070e0a6c36b827f1aa6044410d4083810602e4055884d017902ae00988a5005602ac813877d203d02ae05580bc80cf00740339022817b15a43c08132817306c4031c01f001a018a05bc25312ad02d615a827c816337dc1b040a38d060a6c66e8af2810b001c480805a8087021402140a1803e016204fc00b00b9024e1188375032d01c619c8006808f01c401fc00d003e010436c806301d60af4049803f0d2201d40fa92f90122101c02386b3032215d4666403f803e00fa049c00d003e010403180eb057a394c045c8110e0601d2038c013001a007c10c406d81ba0b7a022c0132205010e13b80a300ae01b2005c093001607fc009869900320054038892d263e010a00ac1ff0032004c34c8071125a4c7c00a400b802601f48e080b1008a01f48e0800b00060374050404580fa4704058807d237e01f402291c323924704049808b046a47140898491092a009c7ee88452079022e049807d2392470402291c3099a471c2498113238a1a2c8e5808b0dc2027a045c40713ea39347ee90a30a9a2462022c04500fa028c0ad404580fa47040458045016300847b9404580fa01140498fdd237e1b8c0ff8235023647148ad843d005643fc7268cb121460c2c1ca878b0f120c748e582fd03362b02045c07d2382024c045868b239600d404fc77b239d022e03e91bf238e47248e2875b238210f40458fdd0dc607fc013903d013e02c43368f7308da09ac2b78bc481630eac050c02b21fd01f60098051807a110c02881170efa09944bb403d8b86024c08b80a100a202c401e80b1046a133406e8cb100fa00842a185bd0efa02d409091d6816b474c7bb8b5313ea3f8a050c051014202c63be89768143028401ec4cd08ea07fc05980dd196201f406285430aba16f401e847f00421df448e8f7b215222244fa8ce71fcd028626686e101ba32c403e85430b7a11fc010891d0efa4a944ad80a10162048494b91ea816347547ba91d313ea1d6c50b85dd1fbd028634f80f102524a5c8eb409b8f0647f2049c09303fe016c2e2409383fe016c0bc4045979601142598345177a180c0c5809b0192028203cc00d003e023c02e4025801e02c49a980c9004a2b8c03c80c280db1b8c18085df263e4bd456883d9064201b429c87f70e8a1eac0ea401f8126004c016801f00523e645b6913081271df4009802d0052007c2a38092815f02bc007826312c2355c0298357061102c606e8a06815f015c5034025804a27d2043c6dd15ed01ee0098b4e80df01bc0a9808700f502b60008276814f00c404ec01300850266009921b25f6485a04ac7150e5a336c33083e715e50136016804c812704047c0409180ea07d44d7408f8db20af413e86d925fe291c03a81f50d0226ba019c3ff006502160078094810704f4500401d80560072022c6d50089006600c800680b7016c003407183fe001a036c6070709018e450802700d90176020824480ab004c87940479086021429f4007800e011c5008063000f0154023800700ba01c400380b307d607e202ec055008e04ca02ac03b0166001c02a804700ba0fac3be880680bb011c1144055800e0174041804705f61b7c2ef842304ee0e04132803525ea093c00080550d321a3c56884cb0922140c15686570a7206042a180c308120aec4848aed131e0a9c3c0820120fa4d7c83a408b85120da202ac6d50846177c01a805525e9020e02e8083008e001c06981f901ba024c09940878ab2177c06d832d034d020e023805d0106034c003877d08ea08a41f5880681070174023800700161df483680a300061b8c043818480bb0174041804701662802043c699080d020e023808300b902163b986091529020e059813c80bb011c02e800700423d0a038c6990069019634c881280bb1e0c023805d000e00840158f3f07d607a202ec05d000e0e04032406780423cfa032c02700423d32031c0470279017602380070056008479f807703d101565688503055a0dfa023c027000d00d637083a8800f004c01a8007008748743bd9218806b001c018c013002900460088e62802b1df404240078062001c02b8013109a1062003c03100260154827918f2402011c00d8f8113ea3fb413b92110dc248640e090af000e485c34a82b7011e00d400a8cd9142209bc021827b04ae1a1c14f81ae800f001c011911280ab00c400986e116ca484c90c8277008e02cc827805d1f0227d402a921500e621341f5893d041606fc6e88065242e2a4c55f405d8dc22d94909804704ee02cc8c782471cc648448c7904f1fda015490a8a31145a062202acfed209e0dbc3408421011e03f418590af036a3744032819b1589004602b88bb095a00442464031806206cc02b884d05d900d615b8237044a1e5437081b903f9001e0b08007092a135406380fb123a10ec43b92a500aa10240578543006a019a023c0b304ee0312018c0310105010e00987c1051e010c3c840318166024c0184043867e105a018c031002603b2018c013004610b200ec023003a3d12017c7832269006602d86990826006406f802f00b6037403882bf056a) (q (ReplayFast.packedGroup 6 0xe000802d0002007c009918f008e0182000c003004e001c0158387001200040088005004a004c0c280770035001600583df0056001c000801100760954007822d0456001401f8184801f00ac003800b07be000400880130012003c0138037030a01dc03f801a8017002c000800700560e1c09282b304fa09e433b83b701fd002e000800700560e1c01e40018056006410a80010056001c128867704ea24fa000c02b002e001c01d83e9005e09441f080130012003c013801d000208cc192801b00160e2467280a9014a2852005c6590cce0132000c0150056005c00380010076002c00c821500260fa4017825107c2002401382b504e6006c1928dd9004200d42c185050ff201d2010c0b10765006600380130056000412880090172353c10d8677069a02d413e801b009202cc03a4015800e00ec01580170002009c1c380150dae0a6c00c827d04fe00e41cb8251005e086c140804b00560a6c36b8007002a00041c3809480171a3c00580b88003004c003802b0006084c3398239125a0004020801100520c9c05e8021004600ca020c0070056000c109892d00020614102801a806b00d4020403f842e0fe49444027a58a00aa010c02700420732019c0bb222500ae003801300e2027a012c2b505a60e2c33b8d1d0249002e33f802b1b822644168400780260c54010800b000e01140b440078042001c726800b804a1df47b94007800e009c0d8800b00420094075828300260074222877d0e82021c019867f00da219c8bf400b804e06c400380eb0506007402984cb001600847bb803f00a1002e010801d088a009c0d88007057a03ac141843d00ae0154393890f25a2010c14c800b1e9e013c7b6404381d60a0c79c803f0085015e67c896480873eec0218fd680ab03ac00e8445092a00cc150831b00a9014e01381b1000e03ac00e84450042015c7bb843d00a603ec01982a11e71015e01080270362001c0758283003a111401f800b00a210f407d80530066071c02ac8110661014e547847a80a3002c2228fe3214e461424a804f90ce0092003c007004900ce249803300163de2003c013017e1df4010803f1ee500060008006809b000403d404b8002025a024c0010281011600092d480830004385403f8002040201ac00126ad000e0008002803b007401f8035033900fe0008276803b1b8c00e8084807b083414b838b024900ae128868f00f100a61f4832501fd006636b80a2802b1a0c055400b800227d2002c05f081d000600280290016005400980192382463c00980010831006601e80130076017400082ec8017006401d800a8033036401e80192145000634c80010092015c01d8387109a00ac10e82211ae600bc1ef839104f209fc1158d3f00be085c158402f870e1a6416e402b8d32014a00cc019002a004c02b9215243200ac90b881100e500ae009802b2431006600981ff01c2005407e9219003200ae38f800b001a1c1a00cc01324321b940ff87e3000a047402b921700764704006921d01321b744028793063e012c19b8c56802b00ac002c0dd000900461c386e10125001600a8059003e0014880804d00ae1e0c3c0912b109a44a2002c04d14ca005400f81a3002a0064027804d00ae0004024878300220084017829517b21a641418a83228a036421e8027011240a40028fd4805f015c7b3884d1ed100460268011083900663c0804c802b0064026801300aa00bc022801500b500be006802e8033006402b80410dba00fc97c8286807f0104026803f009a015c97d80ee808300640208423009a0144023814a809b01a400980630032013487f406380b24444008911500d2000400f83fd21fe446401d80490926446c089911680b3013c211805700b225743bc877b223e4484426806321fd016602b877d029602ec023884d0049013e0098398806f0a5c01b4011809e015c008814b22421dec4ae4053852e0b7200dc01b00cd013e02980571562019406f90ed0142204c02c8699009d019602983a480b3037c870405380a6019403480450026007c02c802e80cb014c03280698026444a032c0570f061e04009913300ca44d2029c057005a068c00c8053052a1a641a0801900ae014c14a8699004e036403480050179014e46887830f0201ba002c0b704a6014c002406980020064024805700d22a9c56788d1143210f414a8bd903361a6414189c3141201aa034c0010032012401680570f061e04034843d00de0a545ec8699050603bc5418fd50602066c248806a80df008402b808100ca3d9a034c057220e451c03291448087241c012401d8186010a00dc08d004e007400d8f5c80871b8c03a8069125a010c013808280871a0c02180a680d3007c01286830ef61df402191ce802301a405686df002201ba03ccdc10d8d01d66fd818480db428c00c90ae80c701e4031403d8efa009201ac77b004b00940d8802700264782012c035057a03ac8e580250536045c0bc8db30121009601a8bb501d60e4c15e80252396045c0bc807501160b9a01ac0251fce00d4222803d23ae125400991e1239647dc5b7891d254a1c9c8f6811702f21b8409c807d230d00f601a84450026472c036910b011e00f48c38017194d023e8e58117011e05e2036c01300564782012c025230e004c8f091cb013601f45da82bd00423dec03689f48137472c0598116804b) (ReplayFast.packedGroup 0 0x40168003000a00040068030800b0004001800d0139)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43074 : (runProg 6 (evenMask 217) (s43074,get4 s43074 0) p43074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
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
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h67 h69 h85 h89 h105 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s43074 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3157 u121 121),Z7003,(R u65 Z21 65)⟩,⟨Z894,Z4863,(R Z7688 u89 89),Z894⟩,⟨Z1723,Z5442,Z1723,Z1723⟩,⟨(R u112 Z2376 112),Z6226,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3394,(R Z7171 u122 122),(R Z294 u69 69)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5058,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1899,Z5648,Z1899,Z1899⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z498,Z3618,Z7322,Z498⟩,⟨Z1330,Z5183,Z1330,Z1330⟩,⟨Z2027,Z5836,Z2027,Z2027⟩,⟨Z2771,Z6622,Z2771,Z2771⟩⟩,⟨⟨Z645,Z3861,Z7492,Z645⟩,⟨(R u32 Z1521 32),Z5297,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2227 105),Z6052,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z6830 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3204,Z7058,(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z934 u81 81),Z4911,(R Z7707 u89 89),(R Z934 u81 81)⟩,⟨(R Z1763 u97 97),Z5511,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2408 48),Z6274,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z336,Z3447,Z7213,Z336⟩,⟨(R u85 Z1131 85),Z5076,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1950,Z5692,Z1950,Z1950⟩,⟨Z2645,Z6444,Z2645,Z2645⟩⟩,⟨⟨Z518,Z3665,(R Z7352 u89 89),Z518⟩,⟨Z1383,Z5214,Z1383,Z1383⟩,⟨(R u112 Z2064 112),Z5874,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2795,Z6688,Z2795,Z2795⟩⟩,⟨⟨Z679,Z3883,Z7529,Z679⟩,⟨(R u96 Z1560 96),Z5342,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6100,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3030,Z6861,Z3030,Z3030⟩⟩⟩,⟨⟨⟨Z178,Z3236,Z7098,Z178⟩,⟨Z993,Z4953,(R (R Z7731 u89 89) u122 122),Z993⟩,⟨Z1828,Z5565,Z1828,Z1828⟩,⟨(R u48 Z2458 48),Z6311,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z375,Z3493,Z7256,Z375⟩,⟨Z1192,Z5117,Z1192,Z1192⟩,⟨Z1972,Z5738,Z1972,Z1972⟩,⟨Z2673,(R Z6526 u89 89),Z2673,Z2673⟩⟩,⟨⟨(R Z559 u67 67),Z3735,Z7376,(R Z559 u67 67)⟩,⟨(R u32 Z1420 32),Z5242,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z5966,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z2828,Z6735,Z2828,Z2828⟩⟩,⟨⟨Z736,Z4774,(R Z7579 u89 89),Z736⟩,⟨(R u96 Z1604 96),Z5376,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2309,Z6140,Z2309,Z2309⟩,⟨Z3055,Z6908,Z3055,Z3055⟩⟩⟩,⟨⟨⟨Z262,Z3322,Z7135,Z262⟩,⟨Z1027,Z4994,(R Z7794 u122 122),Z1027⟩,⟨Z1856,Z5617,Z1856,Z1856⟩,⟨(R u112 Z2478 112),(R Z6358 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z459,Z3555,Z7294,Z459⟩,⟨(R u96 Z1236 96),Z5140,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z5785,Z2004,Z2004⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6572,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z593,Z3817,Z7421,Z593⟩,⟨Z1463,Z5264,Z1463,Z1463⟩,⟨Z2189,(R Z6020 u122 122),Z2189,Z2189⟩,⟨Z2861,Z6773,Z2861,Z2861⟩⟩,⟨⟨Z768,Z4818,(R Z7602 u122 122),Z768⟩,⟨(R u96 Z1644 96),Z5415,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u105 Z2339 105),Z6175,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3108,Z6962,Z3108,Z3108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3165,Z7014,(R u65 Z64 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4879,(R Z7693 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5460,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6238,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3412,Z7179,(R Z298 u69 69)⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨(R (R Z1919 u69 69) u97 97),Z5658,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2602 113),Z6418,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3633,Z7327,Z502⟩,⟨(R (R Z1356 u89 89) u122 122),Z5189,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u48 Z2032 48),Z5851,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2776,Z6658,Z2776,Z2776⟩⟩,⟨⟨Z651,Z3866,Z7499,Z651⟩,⟨(R u32 Z1532 32),Z5304,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2231 105),Z6063,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R u57 Z2952 57),(R Z6835 u89 89),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3208,Z7066,(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z958 u17 17) u51 51),Z4924,(R Z7711 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,Z5526,Z1796,Z1796⟩,⟨(R u112 Z2428 112),(R Z6282 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3455,(R Z7224 u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨Z1167,Z5084,Z1167,Z1167⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6498 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u3 Z529 3),Z3672,Z7360,(R u3 Z529 3)⟩,⟨Z1396,Z5224,Z1396,Z1396⟩,⟨(R u112 Z2071 112),Z5930,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6698,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z693,Z4735,Z7540,Z693⟩,⟨(R u32 Z1575 32),Z5348,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z6108,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3035,Z6879,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z183,Z3261,Z7105,Z183⟩,⟨Z1010,Z4971,Z7739,Z1010⟩,⟨Z1840,Z5583,Z1840,Z1840⟩,⟨(R u48 Z2463 48),Z6326,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z380,Z3500,Z7263,Z380⟩,⟨(R u32 Z1206 32),Z5123,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1976,Z5746,Z1976,Z1976⟩,⟨Z2677,Z6534,Z2677,Z2677⟩⟩,⟨⟨(R Z564 u67 67),Z3758,(R Z7389 u122 122),(R Z564 u67 67)⟩,⟨(R u32 Z1431 32),Z5247,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨Z2832,(R Z6745 u122 122),Z2832,Z2832⟩⟩,⟨⟨Z740,Z4787,(R Z7584 u89 89),Z740⟩,⟨(R u96 Z1608 96),Z5389,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2317 u41 41),Z6152,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3074,Z6918,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3331,Z7147,(R (R Z270 u2 2) u5 5)⟩,⟨Z1037,Z5014,(R Z7809 u122 122),Z1037⟩,⟨Z1865,Z5623,Z1865,Z1865⟩,⟨(R u112 Z2482 112),Z6378,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z478,Z3564,(R Z7304 u122 122),Z478⟩,⟨(R u96 Z1244 96),Z5144,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2014,Z5794,Z2014,Z2014⟩,⟨Z2749,Z6588,Z2749,Z2749⟩⟩,⟨⟨Z613,Z3826,(R (R Z7441 u89 89) u122 122),Z613⟩,⟨Z1482,Z5269,Z1482,Z1482⟩,⟨Z2209,Z6028,Z2209,Z2209⟩,⟨Z2866,Z6778,Z2866,Z2866⟩⟩,⟨⟨Z774,Z4829,Z7611,Z774⟩,⟨(R u96 Z1648 96),Z5423,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3121,Z6969,Z3121,Z3121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3176,(R Z7042 u89 89),(R u65 Z68 65)⟩,⟨Z923,Z4891,(R Z7697 u89 89),Z923⟩,⟨Z1752,Z5470,Z1752,Z1752⟩,⟨(R u112 Z2390 112),(R Z6250 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3432,(R Z7191 u89 89),(R u3 Z306 3)⟩,⟨(R u85 Z1122 85),Z5066,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z5669,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z506,Z3644,(R Z7343 u89 89),Z506⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u48 Z2041 48),Z5861,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨(R Z665 u69 69),Z3875,(R Z7514 u89 89),(R Z665 u69 69)⟩,⟨(R u96 Z1546 96),Z5312,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨Z2965,Z6840,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z141,Z3223,(R Z7079 u122 122),Z141⟩,⟨Z980,Z4929,(R Z7721 u89 89),Z980⟩,⟨(R Z1812 u97 97),Z5547,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2432 112),Z6290,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z354,Z3462,(R Z7240 u89 89),Z354⟩,⟨(R u85 Z1178 85),Z5097,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨Z2664,(R Z6510 u89 89),Z2664,Z2664⟩⟩,⟨⟨Z541,Z3680,(R Z7367 u122 122),Z541⟩,⟨(R Z1407 u89 89),Z5231,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2110 105),Z5951,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2815,(R Z6706 u122 122),Z2815,Z2815⟩⟩,⟨⟨Z702,Z4755,(R Z7554 u122 122),Z702⟩,⟨(R u32 Z1580 32),Z5359,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z6118,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3045,Z6892,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z187,(R u48 (R u32 Z3280 32) 48),(R Z7120 u89 89),Z187⟩,⟨Z1017,Z4983,Z7768,Z1017⟩,⟨Z1846,Z5590,Z1846,Z1846⟩,⟨(R u48 Z2469 48),(R Z6338 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z404,Z3514,Z7281,Z404⟩,⟨(R u32 Z1215 32),Z5128,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1991,Z5760,Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z573,Z3762,Z7393,Z573⟩,⟨(R u96 Z1445 96),Z5255,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2159 u41 41),Z5994,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z2836,(R Z6753 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z745,Z4802,Z7589,Z745⟩,⟨(R u32 Z1631 32),Z5396,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u105 Z2327 105),(R Z6160 u122 122),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3086,Z6927,Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z286,Z3339,Z7151,Z286⟩,⟨Z1041,Z5020,Z7838,Z1041⟩,⟨Z1869,Z5630,Z1869,Z1869⟩,⟨(R u112 Z2487 112),(R Z6390 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z486,Z3589,(R Z7309 u89 89),Z486⟩,⟨(R (R Z1275 u9 9) u17 17),Z5152,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2019,Z5815,Z2019,Z2019⟩,⟨(R (R Z2757 u50 50) u53 53),Z6596,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z618,Z3830,Z7451,Z618⟩,⟨(R Z1491 u21 21),Z5280,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2214,Z6035,Z2214,Z2214⟩,⟨Z2888,Z6804,Z2888,Z2888⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4845,(R Z7624 u122 122),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5434,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z6198,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3141,(R Z6986 u89 89),Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3184,Z7053,Z87⟩,⟨(R Z930 u81 81),Z4904,(R (R Z7702 u89 89) u122 122),(R Z930 u81 81)⟩,⟨(R Z1759 u97 97),Z5499,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2404 48),Z6260,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u3 Z317 3),Z3437,Z7202,(R u3 Z317 3)⟩,⟨(R u85 Z1127 85),Z5070,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1936,Z5679,Z1936,Z1936⟩,⟨(R u113 Z2616 113),(R Z6438 u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z510,Z3658,(R Z7348 u89 89),Z510⟩,⟨Z1374,Z5203,Z1374,Z1374⟩,⟨(R u48 Z2048 48),Z5869,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2784,(R Z6678 u122 122),Z2784,Z2784⟩⟩,⟨⟨Z671,Z3879,(R (R Z7519 u89 89) u122 122),Z671⟩,⟨(R u96 Z1556 96),Z5336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),(R Z6092 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3006,(R Z6853 u122 122),Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z158,Z3232,(R Z7092 u122 122),Z158⟩,⟨(R (R Z986 u67 67) u81 81),Z4940,(R (R Z7727 u89 89) u122 122),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5560,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),Z6298,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z365,Z3467,(R Z7246 u89 89),Z365⟩,⟨(R u85 Z1188 85),Z5105,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨Z2669,(R Z6518 u89 89),Z2669,Z2669⟩⟩,⟨⟨Z548,Z3716,Z7372,Z548⟩,⟨Z1411,Z5238,Z1411,Z1411⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5960,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z2821,Z6718,Z2821,Z2821⟩⟩,⟨⟨Z721,Z4768,(R Z7564 u122 122),Z721⟩,⟨(R u96 Z1600 96),Z5368,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z6132,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3049 u121 121),Z6902,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),(R u112 (R u96 Z3306 96) 112),(R Z7127 u89 89),(R Z191 u67 67)⟩,⟨Z1022,Z4987,(R Z7784 u122 122),Z1022⟩,⟨Z1851,Z5597,Z1851,Z1851⟩,⟨(R u112 Z2474 112),Z6346,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z3533,Z7289,(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1221 32),Z5134,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,Z5773,Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z6562,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z587,Z3799,Z7397,Z587⟩,⟨(R u96 Z1452 96),Z5260,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2167 105),Z6012,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z2840,Z6766,Z2840,Z2840⟩⟩,⟨⟨Z749,Z4809,Z7595,Z749⟩,⟨(R u32 Z1638 32),Z5409,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u105 Z2333 105),Z6168,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3103,(R Z6948 u89 89),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z290,Z3378,Z7165,Z290⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5053,(R Z7847 u122 122),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5637,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6398,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨Z492,Z3614,(R Z7317 u122 122),Z492⟩,⟨Z1317,Z5167,Z1317,Z1317⟩,⟨Z2023,Z5827,Z2023,Z2023⟩,⟨Z2764,Z6612,Z2764,Z2764⟩⟩,⟨⟨Z634,Z3854,(R Z7486 u122 122),Z634⟩,⟨(R u85 Z1512 85),Z5288,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6813,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4854,Z7628,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5438,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z6216,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3153 u121 121),(R Z6990 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3158,Z7004,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R (R Z904 u2 2) u17 17),Z4865,(R Z7689 u89 89),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5453,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6228,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3395,Z7172,(R Z295 u69 69)⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨Z1900,Z5649,Z1900,Z1900⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,Z3619,Z7323,Z499⟩,⟨Z1333,Z5184,Z1333,Z1333⟩,⟨Z2028,Z5837,Z2028,Z2028⟩,⟨Z2773,Z6624,Z2773,Z2773⟩⟩,⟨⟨Z647,Z3862,Z7493,Z647⟩,⟨(R u32 Z1522 32),Z5298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2228 105),(R Z6058 u89 89),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z6831 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z3205 u122 122),Z7059,(R u3 (R u1 Z99 1) 3)⟩,⟨Z936,Z4915,(R Z7708 u89 89),Z936⟩,⟨Z1765,Z5513,Z1765,Z1765⟩,⟨(R u48 Z2409 48),Z6276,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z346,Z3451,(R Z7216 u89 89),Z346⟩,⟨Z1140,Z5077,Z1140,Z1140⟩,⟨Z1951,Z5694,Z1951,Z1951⟩,⟨Z2646,Z6446,Z2646,Z2646⟩⟩,⟨⟨Z519,Z3666,Z7353,Z519⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨(R u112 Z2065 112),Z5875,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2796,(R Z6690 u122 122),Z2796,Z2796⟩⟩,⟨⟨Z680,Z3884,(R Z7536 u122 122),Z680⟩,⟨(R u96 Z1561 96),Z5343,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),Z6102,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3031,Z6872,Z3031,Z3031⟩⟩⟩,⟨⟨⟨Z179,Z3248,Z7099,Z179⟩,⟨Z999,Z4956,(R Z7732 u89 89),Z999⟩,⟨Z1830,Z5574,Z1830,Z1830⟩,⟨(R u48 Z2459 48),Z6315,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z377,Z3495,Z7257,Z377⟩,⟨Z1193,Z5118,Z1193,Z1193⟩,⟨Z1973,Z5743,Z1973,Z1973⟩,⟨Z2674,(R Z6528 u89 89),Z2674,Z2674⟩⟩,⟨⟨(R Z560 u67 67),Z3739,(R Z7385 u122 122),(R Z560 u67 67)⟩,⟨(R u32 Z1425 32),Z5243,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨Z2829,(R Z6737 u89 89),Z2829,Z2829⟩⟩,⟨⟨Z737,Z4779,(R Z7580 u89 89),Z737⟩,⟨(R u96 Z1605 96),Z5377,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,Z6146,Z2310,Z2310⟩,⟨Z3056,Z6909,Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z263,Z3324,Z7137,Z263⟩,⟨Z1031,Z5001,(R Z7795 u122 122),Z1031⟩,⟨Z1857,Z5618,Z1857,Z1857⟩,⟨(R u112 Z2479 112),(R Z6360 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z471,Z3557,(R Z7296 u89 89),Z471⟩,⟨(R u96 Z1238 96),Z5141,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z5787,Z2007,Z2007⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6580,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z594,Z3820,(R Z7435 u89 89),Z594⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨Z2199,Z6022,Z2199,Z2199⟩,⟨Z2862,Z6774,Z2862,Z2862⟩⟩,⟨⟨Z771,Z4822,Z7607,Z771⟩,⟨(R u96 Z1645 96),Z5416,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2340 105),Z6176,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3109,Z6965,Z3109,Z3109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3166,Z7025,(R u65 Z65 65)⟩,⟨Z920,Z4880,(R (R Z7694 u89 89) u122 122),Z920⟩,⟨Z1749,Z5467,Z1749,Z1749⟩,⟨(R u112 Z2387 112),Z6240,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z299,Z3417,Z7180,Z299⟩,⟨(R Z1116 u21 21),Z5063,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5661,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z503,Z3635,(R Z7329 u122 122),Z503⟩,⟨(R (R Z1357 u89 89) u122 122),Z5192,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u48 Z2035 48),Z5852,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2777,Z6660,Z2777,Z2777⟩⟩,⟨⟨Z654,Z3868,Z7500,Z654⟩,⟨(R u32 Z1533 32),Z5305,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,Z6066,Z2232,Z2232⟩,⟨Z2958,(R (R Z6836 u89 89) u122 122),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z3210 u122 122),Z7067,(R u3 (R u1 Z103 1) 3)⟩,⟨Z967,Z4925,(R Z7718 u89 89),Z967⟩,⟨Z1797,Z5529,Z1797,Z1797⟩,⟨(R u112 Z2429 112),(R Z6284 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3456,Z7225,(R Z351 u67 67)⟩,⟨Z1173,Z5089,Z1173,Z1173⟩,⟨Z1956,Z5702,Z1956,Z1956⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6500 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u3 Z530 3),Z3675,Z7361,(R u3 Z530 3)⟩,⟨Z1403,Z5225,Z1403,Z1403⟩,⟨(R u112 Z2073 112),Z5934,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6700,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z694,Z4741,(R Z7543 u122 122),Z694⟩,⟨(R u32 Z1576 32),Z5350,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z6110,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3042,(R Z6881 u122 122),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z184,Z3262,Z7106,Z184⟩,⟨Z1014,Z4979,Z7757,Z1014⟩,⟨Z1843,Z5585,Z1843,Z1843⟩,⟨(R u48 Z2465 48),Z6328,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z386,Z3505,(R Z7269 u122 122),Z386⟩,⟨(R u32 Z1209 32),Z5124,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,⟨Z2678,Z6536,Z2678,Z2678⟩⟩,⟨⟨Z565,Z3759,Z7390,Z565⟩,⟨(R u32 Z1432 32),Z5248,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2155,(R Z5986 u89 89),Z2155,Z2155⟩,⟨Z2833,Z6746,Z2833,Z2833⟩⟩,⟨⟨Z741,Z4789,(R (R Z7585 u89 89) u122 122),Z741⟩,⟨(R u32 Z1627 32),Z5391,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2318 u41 41),Z6155,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3075,Z6919,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3333,Z7148,(R (R Z272 u2 2) u5 5)⟩,⟨Z1038,Z5015,(R Z7815 u122 122),Z1038⟩,⟨Z1866,Z5624,Z1866,Z1866⟩,⟨(R u112 Z2483 112),Z6380,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3566,Z7305,(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1245 96),Z5145,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2015,Z5801,Z2015,Z2015⟩,⟨Z2750,(R Z6590 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z614,Z3827,(R Z7442 u89 89),Z614⟩,⟨Z1485,Z5270,Z1485,Z1485⟩,⟨(R Z2210 u41 41),Z6030,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z2867,(R Z6782 u89 89),Z2867,Z2867⟩⟩,⟨⟨Z775,Z4831,Z7618,Z775⟩,⟨(R u96 Z1649 96),Z5431,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),(R Z6190 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3133,(R Z6982 u89 89),Z3133,Z3133⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3180,Z7044,(R u65 Z69 65)⟩,⟨Z925,Z4900,(R Z7699 u89 89),Z925⟩,⟨Z1753,Z5473,Z1753,Z1753⟩,⟨Z2401,Z6254,Z2401,Z2401⟩⟩,⟨⟨Z308,Z3433,Z7192,Z308⟩,⟨(R u85 Z1124 85),Z5067,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1930,Z5671,Z1930,Z1930⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z507,Z3653,(R Z7344 u89 89),Z507⟩,⟨Z1363,Z5198,Z1363,Z1363⟩,⟨(R u48 Z2044 48),Z5862,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2781,Z6670,Z2781,Z2781⟩⟩,⟨⟨(R Z666 u69 69),Z3876,(R Z7516 u89 89),(R Z666 u69 69)⟩,⟨(R u96 Z1547 96),Z5314,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z6084,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2999,Z6846,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3225,Z7082,(R u3 Z146 3)⟩,⟨(R (R Z983 u67 67) u81 81),Z4931,(R Z7722 u89 89),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5548,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2433 112),Z6292,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z356,Z3463,(R Z7242 u89 89),Z356⟩,⟨(R u85 Z1185 85),Z5100,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1960,Z5707,Z1960,Z1960⟩,⟨Z2665,(R Z6512 u89 89),Z2665,Z2665⟩⟩,⟨⟨Z542,Z3684,Z7368,Z542⟩,⟨(R Z1408 u89 89),Z5235,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2113 105),Z5954,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z2816,(R Z6708 u122 122),Z2816,Z2816⟩⟩,⟨⟨Z718,Z4757,Z7555,Z718⟩,⟨(R u32 Z1581 32),Z5360,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z6120,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3046 u121 121),Z6895,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u48 (R u32 Z3283 32) 48),(R Z7123 u89 89),(R Z188 u67 67)⟩,⟨Z1018,Z4984,Z7770,Z1018⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u48 Z2471 48),(R Z6340 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z405,Z3515,Z7282,Z405⟩,⟨(R u32 Z1216 32),Z5129,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1992,Z5764,Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6556,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z574,Z3763,Z7394,Z574⟩,⟨(R u96 Z1446 96),Z5257,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2162,Z5996,Z2162,Z2162⟩,⟨Z2837,Z6755,Z2837,Z2837⟩⟩,⟨⟨Z746,Z4803,Z7591,Z746⟩,⟨(R u32 Z1632 32),Z5404,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u105 Z2328 105),Z6162,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R Z3099 u122 122),(R Z6929 u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨Z287,Z3340,(R Z7160 u122 122),Z287⟩,⟨(R u85 Z1070 85),Z5028,(R Z7840 u122 122),(R u85 Z1070 85)⟩,⟨Z1870,Z5633,Z1870,Z1870⟩,⟨(R u113 Z2506 113),(R Z6392 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z488,Z3595,Z7311,Z488⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨Z2020,Z5816,Z2020,Z2020⟩,⟨(R (R Z2759 u50 50) u53 53),Z6598,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z621,Z3831,(R Z7458 u122 122),Z621⟩,⟨(R u85 Z1500 85),Z5284,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u105 Z2217 105),Z6036,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z2890,(R Z6807 u89 89),Z2890,Z2890⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4846,Z7625,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5435,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z6200,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3145,(R Z6987 u89 89),Z3145,Z3145⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3192,Z7054,(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z931 u81 81),Z4905,(R Z7703 u89 89),(R Z931 u81 81)⟩,⟨(R Z1760 u97 97),Z5503,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2405 48),Z6264,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z320,Z3439,(R Z7204 u89 89),Z320⟩,⟨(R u85 Z1128 85),Z5071,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6439 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z511,Z3660,(R Z7349 u89 89),Z511⟩,⟨Z1375,Z5208,Z1375,Z1375⟩,⟨(R u48 Z2050 48),Z5870,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2785,(R Z6680 u122 122),Z2785,Z2785⟩⟩,⟨⟨Z676,Z3880,(R Z7520 u89 89),Z676⟩,⟨(R u96 Z1557 96),Z5337,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z6094,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3009,Z6854,Z3009,Z3009⟩⟩⟩,⟨⟨⟨Z159,Z3233,Z7093,Z159⟩,⟨(R (R Z988 u67 67) u81 81),Z4942,(R Z7728 u89 89),(R (R Z988 u67 67) u81 81)⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨(R u112 Z2437 112),Z6300,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z366,Z3488,(R Z7247 u89 89),Z366⟩,⟨(R u85 Z1189 85),Z5110,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1969,Z5724,Z1969,Z1969⟩,⟨Z2670,(R Z6520 u89 89),Z2670,Z2670⟩⟩,⟨⟨Z550,Z3719,Z7373,Z550⟩,⟨(R Z1412 u89 89),Z5239,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z5962,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z2822,(R Z6720 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z723,Z4771,(R Z7565 u122 122),Z723⟩,⟨(R u96 Z1601 96),Z5369,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2292,Z6134,Z2292,Z2292⟩,⟨(R Z3051 u121 121),Z6904,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u112 (R u96 Z3309 96) 112),Z7128,(R Z192 u67 67)⟩,⟨Z1023,Z4988,Z7785,Z1023⟩,⟨Z1852,Z5603,Z1852,Z1852⟩,⟨(R u112 Z2475 112),Z6348,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3534,(R Z7290 u122 122),(R u65 Z443 65)⟩,⟨(R u96 Z1229 96),Z5137,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,Z5775,Z1997,Z1997⟩,⟨(R u113 Z2719 113),Z6564,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z588,Z3810,(R Z7412 u89 89),Z588⟩,⟨(R u96 Z1456 96),Z5261,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2169 105),Z6014,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z2841,(R Z6768 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z761,Z4810,Z7596,Z761⟩,⟨(R u32 Z1640 32),Z5412,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u105 Z2334 105),Z6170,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R Z3104 u122 122),Z6957,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨Z291,Z3380,Z7166,Z291⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5055,(R Z7849 u122 122),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5643,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2549 113),Z6400,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3615,Z7318,Z495⟩,⟨Z1324,Z5173,Z1324,Z1324⟩,⟨Z2024,Z5832,Z2024,Z2024⟩,⟨Z2768,Z6614,Z2768,Z2768⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3858,(R Z7487 u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z5289,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z6815 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4860,(R Z7630 u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5439,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z6220,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3154 u121 121),(R Z6991 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3163,(R Z7006 u122 122),(R u65 Z62 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4867,(R Z7691 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5454,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6234,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3397,Z7174,(R Z296 u69 69)⟩,⟨Z1108,Z5060,Z1108,Z1108⟩,⟨Z1911,Z5651,Z1911,Z1911⟩,⟨(R u113 Z2558 113),Z6414,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,Z3620,Z7324,Z500⟩,⟨(R Z1354 u89 89),Z5185,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2029,Z5842,Z2029,Z2029⟩,⟨Z2774,Z6628,Z2774,Z2774⟩⟩,⟨⟨Z648,Z3863,Z7495,Z648⟩,⟨(R u32 Z1523 32),Z5300,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2229 105),(R Z6060 u89 89),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R u57 Z2947 57),(R Z6833 u89 89),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z3206 u122 122),Z7063,(R u3 (R u1 Z100 1) 3)⟩,⟨Z941,Z4916,(R (R Z7709 u89 89) u122 122),Z941⟩,⟨Z1770,Z5514,Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z6278,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3452,Z7218,(R (R Z347 u67 67) u69 69)⟩,⟨Z1147,Z5078,Z1147,Z1147⟩,⟨Z1953,Z5695,Z1953,Z1953⟩,⟨Z2647,Z6448,Z2647,Z2647⟩⟩,⟨⟨(R u3 Z520 3),Z3668,Z7354,(R u3 Z520 3)⟩,⟨Z1394,Z5222,Z1394,Z1394⟩,⟨(R u112 Z2067 112),Z5879,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2797,(R Z6692 u122 122),Z2797,Z2797⟩⟩,⟨⟨Z690,Z3885,Z7537,Z690⟩,⟨(R u32 Z1573 32),Z5344,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),Z6104,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3032,(R Z6875 u122 122),Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z180,Z3252,Z7102,Z180⟩,⟨Z1004,Z4959,Z7735,Z1004⟩,⟨Z1832,Z5576,Z1832,Z1832⟩,⟨(R u48 Z2461 48),Z6316,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z378,Z3496,Z7259,Z378⟩,⟨Z1199,Z5119,Z1199,Z1199⟩,⟨Z1974,Z5744,Z1974,Z1974⟩,⟨Z2675,(R Z6530 u89 89),Z2675,Z2675⟩⟩,⟨⟨(R Z562 u67 67),Z3741,Z7386,(R Z562 u67 67)⟩,⟨(R u32 Z1426 32),Z5244,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨Z2830,Z6739,Z2830,Z2830⟩⟩,⟨⟨Z738,Z4780,(R Z7582 u89 89),Z738⟩,⟨(R u96 Z1606 96),Z5378,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2311,Z6148,Z2311,Z2311⟩,⟨Z3067,Z6915,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z267,Z3326,(R Z7142 u122 122),Z267⟩,⟨Z1035,Z5002,(R Z7805 u122 122),Z1035⟩,⟨Z1858,Z5620,Z1858,Z1858⟩,⟨(R u112 Z2480 112),Z6366,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z472,Z3559,Z7298,Z472⟩,⟨(R u96 Z1241 96),Z5142,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2009,Z5788,Z2009,Z2009⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨Z600,Z3823,(R Z7436 u89 89),Z600⟩,⟨Z1476,Z5266,Z1476,Z1476⟩,⟨Z2206,Z6024,Z2206,Z2206⟩,⟨Z2864,(R Z6776 u122 122),Z2864,Z2864⟩⟩,⟨⟨Z772,Z4826,(R Z7609 u122 122),Z772⟩,⟨(R u96 Z1646 96),Z5417,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,Z6180,Z2341,Z2341⟩,⟨Z3115,Z6966,Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3167,(R Z7034 u122 122),(R u65 Z66 65)⟩,⟨Z921,Z4882,(R Z7695 u89 89),Z921⟩,⟨Z1750,Z5468,Z1750,Z1750⟩,⟨(R u112 Z2388 112),Z6242,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z300,Z3418,(R Z7185 u122 122),Z300⟩,⟨(R Z1119 u21 21),Z5064,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5662,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z3639,Z7330,Z504⟩,⟨(R (R Z1358 u89 89) u122 122),Z5195,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u48 Z2038 48),Z5857,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2778,(R Z6662 u122 122),Z2778,Z2778⟩⟩,⟨⟨Z656,Z3873,(R Z7512 u89 89),Z656⟩,⟨(R u32 Z1534 32),Z5306,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,Z6068,Z2235,Z2235⟩,⟨Z2959,(R Z6837 u89 89),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3211,(R Z7071 u89 89),(R u3 (R u1 Z104 1) 3)⟩,⟨Z969,Z4926,(R Z7719 u89 89),Z969⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R u112 Z2430 112),Z6286,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3458,(R Z7238 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u85 Z1175 85),Z5091,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1957,Z5704,Z1957,Z1957⟩,⟨Z2659,(R Z6502 u89 89),Z2659,Z2659⟩⟩,⟨⟨Z531,Z3677,Z7362,Z531⟩,⟨Z1404,Z5227,Z1404,Z1404⟩,⟨(R u112 Z2074 112),(R Z5942 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6702 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z695,Z4745,Z7544,Z695⟩,⟨(R u32 Z1577 32),Z5353,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z6114,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3043,Z6883,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z185,Z3264,(R Z7118 u89 89),Z185⟩,⟨Z1015,Z4981,(R Z7766 u122 122),Z1015⟩,⟨Z1844,Z5586,Z1844,Z1844⟩,⟨(R u48 Z2466 48),Z6332,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z398,Z3510,Z7270,Z398⟩,⟨(R u32 Z1210 32),Z5125,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5749,Z1989,Z1989⟩,⟨Z2679,Z6546,Z2679,Z2679⟩⟩,⟨⟨Z567,Z3760,Z7391,Z567⟩,⟨(R u96 Z1440 96),Z5250,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2156,Z5990,Z2156,Z2156⟩,⟨Z2834,Z6747,Z2834,Z2834⟩⟩,⟨⟨Z742,Z4791,(R Z7586 u89 89),Z742⟩,⟨(R u32 Z1628 32),Z5393,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2319,Z6156,Z2319,Z2319⟩,⟨Z3077,(R Z6921 u89 89),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z284,Z3335,(R Z7149 u122 122),Z284⟩,⟨Z1039,Z5016,(R Z7816 u122 122),Z1039⟩,⟨Z1867,Z5625,Z1867,Z1867⟩,⟨(R u112 Z2484 112),Z6384,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3572,Z7306,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1247 96),Z5146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2016,Z5810,Z2016,Z2016⟩,⟨Z2754,(R Z6592 u122 122),Z2754,Z2754⟩⟩,⟨⟨Z616,Z3828,(R Z7443 u89 89),Z616⟩,⟨Z1489,Z5272,Z1489,Z1489⟩,⟨(R Z2211 u41 41),Z6032,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z2885,Z6793,Z2885,Z2885⟩⟩,⟨⟨Z777,Z4834,(R Z7620 u122 122),Z777⟩,⟨(R u96 Z1650 96),Z5432,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),(R Z6192 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3134,(R Z6983 u89 89),Z3134,Z3134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3181,(R Z7050 u122 122),(R u65 Z70 65)⟩,⟨Z926,Z4902,(R Z7700 u89 89),Z926⟩,⟨Z1754,Z5480,Z1754,Z1754⟩,⟨(R u48 Z2402 48),Z6256,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z309,Z3434,Z7194,Z309⟩,⟨(R u85 Z1125 85),Z5068,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1931,Z5676,Z1931,Z1931⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z508,Z3654,(R Z7345 u89 89),Z508⟩,⟨Z1372,Z5200,Z1372,Z1372⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2782,Z6672,Z2782,Z2782⟩⟩,⟨⟨(R Z668 u69 69),Z3877,(R Z7517 u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z5330,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z6088,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 Z3000 57),Z6848,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3226,(R Z7084 u89 89),(R u3 Z147 3)⟩,⟨(R Z984 u81 81),Z4932,(R Z7725 u89 89),(R Z984 u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5554,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),Z6294,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z357,Z3464,(R Z7244 u89 89),Z357⟩,⟨(R u85 Z1186 85),Z5103,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1962,Z5712,Z1962,Z1962⟩,⟨Z2667,(R Z6514 u89 89),Z2667,Z2667⟩⟩,⟨⟨Z544,Z3708,Z7369,Z544⟩,⟨(R Z1409 u89 89),Z5236,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2116 105),Z5956,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z2817,Z6710,Z2817,Z2817⟩⟩,⟨⟨Z719,Z4758,(R Z7558 u122 122),Z719⟩,⟨(R u32 Z1582 32),Z5362,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),(R Z6126 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3047 u121 121),Z6896,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u48 (R u32 Z3284 32) 48),(R (R Z7125 u89 89) u122 122),(R Z189 u67 67)⟩,⟨Z1019,Z4985,(R Z7773 u122 122),Z1019⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨(R u112 Z2472 112),Z6342,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3528,(R Z7287 u122 122),(R u65 Z434 65)⟩,⟨(R u32 Z1218 32),Z5132,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1993,Z5765,Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z6558 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z581,Z3764,(R Z7395 u122 122),Z581⟩,⟨(R u96 Z1450 96),Z5258,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2164 105),Z6006,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z2838,Z6762,Z2838,Z2838⟩⟩,⟨⟨Z747,Z4807,Z7592,Z747⟩,⟨(R u32 Z1633 32),Z5405,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2329,Z6164,Z2329,Z2329⟩,⟨(R Z3100 u122 122),Z6930,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨Z288,Z3341,Z7161,Z288⟩,⟨(R u85 Z1072 85),Z5030,Z7842,(R u85 Z1072 85)⟩,⟨Z1871,Z5634,Z1871,Z1871⟩,⟨(R u113 Z2507 113),Z6394,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z489,Z3596,Z7312,Z489⟩,⟨Z1315,Z5161,Z1315,Z1315⟩,⟨Z2021,Z5824,Z2021,Z2021⟩,⟨Z2762,Z6600,Z2762,Z2762⟩⟩,⟨⟨Z622,Z3832,Z7466,Z622⟩,⟨(R u85 Z1501 85),Z5286,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u105 Z2218 105),Z6038,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z2891,Z6808,Z2891,Z2891⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4848,Z7626,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5436,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z6210,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3147,(R Z6988 u89 89),Z3147,Z3147⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3193,Z7055,(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z932 u81 81),Z4906,(R Z7704 u89 89),(R Z932 u81 81)⟩,⟨(R Z1761 u97 97),Z5505,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2406 48),Z6270,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z334,Z3445,Z7206,Z334⟩,⟨(R u85 Z1129 85),Z5072,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1946,Z5684,Z1946,Z1946⟩,⟨Z2626,(R Z6440 u122 122),Z2626,Z2626⟩⟩,⟨⟨Z512,Z3661,(R (R Z7350 u89 89) u122 122),Z512⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨(R u112 Z2058 112),Z5871,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2786,Z6684,Z2786,Z2786⟩⟩,⟨⟨Z677,Z3881,(R Z7521 u89 89),Z677⟩,⟨(R u96 Z1558 96),Z5339,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6096,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z160,Z3234,(R Z7096 u89 89),Z160⟩,⟨Z989,Z4946,(R Z7729 u89 89),Z989⟩,⟨Z1821,Z5563,Z1821,Z1821⟩,⟨(R u48 Z2456 48),(R Z6306 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z372,Z3489,Z7248,Z372⟩,⟨(R u85 Z1190 85),Z5115,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1970,Z5727,Z1970,Z1970⟩,⟨Z2671,(R (R Z6522 u89 89) u122 122),Z2671,Z2671⟩⟩,⟨⟨Z551,Z3724,(R Z7374 u122 122),Z551⟩,⟨(R u32 Z1418 32),Z5240,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z5963,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z2823,Z6722,Z2823,Z2823⟩⟩,⟨⟨Z724,Z4772,Z7566,Z724⟩,⟨(R u96 Z1602 96),Z5370,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨Z3052,(R Z6906 u89 89),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z247,(R u112 (R u96 Z3310 96) 112),Z7129,Z247⟩,⟨Z1024,Z4989,(R Z7788 u122 122),Z1024⟩,⟨Z1853,Z5608,Z1853,Z1853⟩,⟨(R u112 Z2476 112),Z6350,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3536,Z7292,(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1232 96),Z5138,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1999,Z5776,Z1999,Z1999⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6568,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z590,Z3813,Z7414,Z590⟩,⟨(R u96 Z1457 96),Z5262,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2171 105),Z6016,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z2843,Z6770,Z2843,Z2843⟩⟩,⟨⟨Z765,Z4814,Z7597,Z765⟩,⟨(R u32 Z1642 32),Z5413,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,Z6172,Z2335,Z2335⟩,⟨Z3105,(R Z6960 u89 89),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z292,Z3392,Z7168,Z292⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5056,(R Z7852 u122 122),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5645,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2551 113),(R Z6406 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z3616,Z7319,Z496⟩,⟨Z1327,Z5177,Z1327,Z1327⟩,⟨Z2025,Z5833,Z2025,Z2025⟩,⟨Z2769,Z6616,Z2769,Z2769⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3859,Z7488,(R (R Z643 u5 5) u9 9)⟩,⟨Z1519,Z5291,Z1519,Z1519⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨(R u57 (R u49 Z2902 49) 57),Z6816,(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4861,(R Z7631 u122 122),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5440,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),(R Z6222 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3155,Z6992,Z3155,Z3155⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3164,Z7007,(R u65 Z63 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4875,(R Z7692 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5459,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6236,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3399,(R Z7177 u89 89),(R Z297 u69 69)⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨(R Z1918 u97 97),Z5652,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2574 u122 122),Z6416,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z501,Z3632,Z7326,Z501⟩,⟨(R (R Z1355 u89 89) u122 122),Z5186,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨Z2775,Z6656,Z2775,Z2775⟩⟩,⟨⟨Z650,Z3864,(R Z7498 u122 122),Z650⟩,⟨(R u32 Z1531 32),Z5303,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2230 105),Z6062,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u57 Z2949 57),(R Z6834 u89 89),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z3207 u122 122),(R Z7065 u122 122),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u3 Z944 3),Z4921,(R Z7710 u89 89),(R u3 Z944 3)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5524,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z6280,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3454,Z7221,(R (R Z348 u67 67) u69 69)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨Z1954,Z5697,Z1954,Z1954⟩,⟨Z2648,(R Z6494 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z522,Z3670,(R Z7359 u122 122),Z522⟩,⟨Z1395,Z5223,Z1395,Z1395⟩,⟨(R u112 Z2070 112),Z5883,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2807,Z6696,Z2807,Z2807⟩⟩,⟨⟨Z692,Z3886,Z7538,Z692⟩,⟨(R u32 Z1574 32),Z5345,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),Z6106,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3034,(R Z6878 u122 122),Z3034,Z3034⟩⟩⟩,⟨⟨⟨Z181,Z3260,(R Z7104 u122 122),Z181⟩,⟨Z1005,Z4969,(R Z7738 u122 122),Z1005⟩,⟨Z1834,Z5581,Z1834,Z1834⟩,⟨(R u48 Z2462 48),Z6319,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z379,Z3498,(R Z7262 u122 122),Z379⟩,⟨(R u32 Z1203 32),Z5122,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨Z2676,(R Z6532 u89 89),Z2676,Z2676⟩⟩,⟨⟨(R Z563 u67 67),Z3756,Z7387,(R Z563 u67 67)⟩,⟨(R u32 Z1430 32),Z5245,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2153,Z5974,Z2153,Z2153⟩,⟨Z2831,Z6743,Z2831,Z2831⟩⟩,⟨⟨Z739,Z4786,(R Z7583 u89 89),Z739⟩,⟨(R u96 Z1607 96),Z5381,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2315,Z6150,Z2315,Z2315⟩,⟨Z3068,Z6916,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3328,Z7146,(R (R Z269 u2 2) u5 5)⟩,⟨Z1036,Z5007,Z7806,Z1036⟩,⟨Z1860,Z5621,Z1860,Z1860⟩,⟨(R u112 Z2481 112),Z6368,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z475,Z3560,Z7301,Z475⟩,⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,Z5792,Z2010,Z2010⟩,⟨Z2748,Z6586,Z2748,Z2748⟩⟩,⟨⟨Z612,Z3824,(R Z7438 u89 89),Z612⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨Z2208,Z6026,Z2208,Z2208⟩,⟨Z2865,Z6777,Z2865,Z2865⟩⟩,⟨⟨Z773,Z4828,Z7610,Z773⟩,⟨(R u96 Z1647 96),Z5418,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨(R u57 Z3118 57),(R Z6968 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3175,Z7036,(R u65 Z67 65)⟩,⟨Z922,Z4888,(R Z7696 u89 89),Z922⟩,⟨Z1751,Z5469,Z1751,Z1751⟩,⟨(R u112 Z2389 112),Z6244,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3420,Z7186,(R u3 Z305 3)⟩,⟨Z1121,Z5065,Z1121,Z1121⟩,⟨(R (R Z1923 u69 69) u97 97),Z5668,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z505,Z3641,Z7331,Z505⟩,⟨(R Z1359 u122 122),Z5196,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2039 48),Z5859,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2779,(R Z6664 u122 122),Z2779,Z2779⟩⟩,⟨⟨Z657,Z3874,(R Z7513 u89 89),Z657⟩,⟨(R u32 Z1535 32),Z5309,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2240,Z6070,Z2240,Z2240⟩,⟨Z2962,(R Z6838 u89 89),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3222,Z7073,(R u3 Z113 3)⟩,⟨Z971,Z4927,(R (R Z7720 u89 89) u122 122),Z971⟩,⟨Z1808,Z5543,Z1808,Z1808⟩,⟨(R u112 Z2431 112),Z6288,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z353,Z3460,(R Z7239 u89 89),Z353⟩,⟨(R u85 Z1177 85),Z5095,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1958,Z5705,Z1958,Z1958⟩,⟨Z2661,(R Z6504 u89 89),Z2661,Z2661⟩⟩,⟨⟨Z539,Z3679,Z7364,Z539⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨(R u112 Z2076 112),(R Z5943 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6704 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z697,Z4751,Z7545,Z697⟩,⟨(R u32 Z1578 32),Z5357,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z6116,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3044,(R Z6890 u89 89),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z186,(R u48 (R u32 Z3274 32) 48),(R Z7119 u89 89),Z186⟩,⟨Z1016,Z4982,(R Z7767 u122 122),Z1016⟩,⟨Z1845,Z5589,Z1845,Z1845⟩,⟨(R u48 Z2468 48),Z6334,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z403,Z3512,(R Z7280 u122 122),Z403⟩,⟨(R u32 Z1212 32),Z5127,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨Z2680,Z6548,Z2680,Z2680⟩⟩,⟨⟨Z568,Z3761,(R Z7392 u122 122),Z568⟩,⟨(R u96 Z1444 96),Z5253,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2158 u41 41),Z5992,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z2835,Z6751,Z2835,Z2835⟩⟩,⟨⟨Z743,Z4800,(R Z7587 u89 89),Z743⟩,⟨(R u32 Z1629 32),Z5394,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u105 Z2326 105),(R Z6158 u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3078,Z6923,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z285,Z3337,Z7150,Z285⟩,⟨Z1040,Z5019,Z7817,Z1040⟩,⟨Z1868,Z5628,Z1868,Z1868⟩,⟨(R u112 Z2485 112),Z6388,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3579,Z7307,(R (R Z484 u2 2) u9 9)⟩,⟨Z1255,Z5147,Z1255,Z1255⟩,⟨Z2018,Z5813,Z2018,Z2018⟩,⟨(R (R Z2755 u50 50) u53 53),Z6594,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z617,Z3829,(R Z7450 u122 122),Z617⟩,⟨(R Z1490 u21 21),Z5274,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2212 u41 41),Z6034,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z2887,(R Z6795 u89 89),Z2887,Z2887⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4839,Z7621,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5433,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),Z6194,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3139,(R Z6984 u89 89),Z3139,Z3139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3182,Z7051,(R u65 Z71 65)⟩,⟨Z927,Z4903,(R Z7701 u89 89),Z927⟩,⟨Z1756,Z5483,Z1756,Z1756⟩,⟨(R u48 Z2403 48),Z6258,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z310,Z3436,Z7197,Z310⟩,⟨(R u85 Z1126 85),Z5069,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,Z5677,Z1934,Z1934⟩,⟨(R u113 Z2615 113),(R Z6437 u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z509,Z3656,(R Z7347 u89 89),Z509⟩,⟨Z1373,Z5202,Z1373,Z1373⟩,⟨(R u48 Z2047 48),Z5868,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2783,Z6676,Z2783,Z2783⟩⟩,⟨⟨(R Z669 u69 69),Z3878,(R Z7518 u89 89),(R Z669 u69 69)⟩,⟨(R u96 Z1549 96),Z5332,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),(R Z6090 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3005,Z6850,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3229,Z7086,(R u3 Z148 3)⟩,⟨(R (R Z985 u67 67) u81 81),Z4939,(R Z7726 u89 89),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5558,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),Z6296,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z359,Z3465,(R (R Z7245 u89 89) u122 122),Z359⟩,⟨(R u85 Z1187 85),Z5104,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1967,Z5713,Z1967,Z1967⟩,⟨Z2668,(R Z6516 u89 89),Z2668,Z2668⟩⟩,⟨⟨Z545,Z3710,Z7371,Z545⟩,⟨(R Z1410 u89 89),Z5237,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 Z2122 105),Z5958,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z2818,Z6712,Z2818,Z2818⟩⟩,⟨⟨Z720,Z4763,(R Z7561 u122 122),Z720⟩,⟨(R u96 Z1599 96),Z5363,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z6130,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3048 u121 121),(R Z6898 u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u112 (R u96 Z3300 96) 112),(R Z7126 u89 89),(R Z190 u67 67)⟩,⟨Z1021,Z4986,Z7774,Z1021⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨(R u112 Z2473 112),Z6344,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3531,Z7288,(R u65 Z437 65)⟩,⟨(R u32 Z1219 32),Z5133,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1995,Z5767,Z1995,Z1995⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z6560 u122 122),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z586,Z3794,(R Z7396 u122 122),Z586⟩,⟨(R u96 Z1451 96),Z5259,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2166 105),Z6008,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z2839,Z6765,Z2839,Z2839⟩⟩,⟨⟨Z748,Z4808,(R Z7594 u122 122),Z748⟩,⟨(R u32 Z1636 32),Z5407,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2332 105),Z6166,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R Z3101 u122 122),Z6946,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨Z289,Z3372,(R Z7164 u122 122),Z289⟩,⟨(R u85 Z1077 85),Z5041,(R Z7846 u122 122),(R u85 Z1077 85)⟩,⟨Z1873,Z5636,Z1873,Z1873⟩,⟨(R u113 Z2511 113),Z6396,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z491,Z3613,Z7314,Z491⟩,⟨Z1316,Z5164,Z1316,Z1316⟩,⟨Z2022,Z5825,Z2022,Z2022⟩,⟨Z2763,Z6606,Z2763,Z2763⟩⟩,⟨⟨Z628,Z3852,Z7484,Z628⟩,⟨(R u85 Z1507 85),Z5287,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 Z2219 105),Z6040,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z2892,Z6812,Z2892,Z2892⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4849,(R Z7627 u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5437,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z6212,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3152 u121 121),(R (R Z6989 u89 89) u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3194,(R Z7057 u89 89),(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z933 u81 81),Z4910,(R Z7706 u89 89),(R Z933 u81 81)⟩,⟨(R Z1762 u97 97),Z5508,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2407 48),Z6272,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z335,Z3446,(R Z7212 u122 122),Z335⟩,⟨(R u85 Z1130 85),Z5075,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1948,Z5686,Z1948,Z1948⟩,⟨Z2628,Z6442,Z2628,Z2628⟩⟩,⟨⟨(R u3 Z517 3),Z3663,(R Z7351 u89 89),(R u3 Z517 3)⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨(R u112 Z2061 112),Z5872,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2787,Z6686,Z2787,Z2787⟩⟩,⟨⟨Z678,Z3882,(R Z7528 u122 122),Z678⟩,⟨(R u96 Z1559 96),Z5340,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6098,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3024 u51 51),(R Z6860 u122 122),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩⟩,⟨⟨⟨Z161,Z3235,Z7097,Z161⟩,⟨Z992,Z4948,(R (R Z7730 u89 89) u122 122),Z992⟩,⟨Z1822,Z5564,Z1822,Z1822⟩,⟨(R u48 Z2457 48),Z6310,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z374,Z3491,Z7255,Z374⟩,⟨Z1191,Z5116,Z1191,Z1191⟩,⟨Z1971,Z5733,Z1971,Z1971⟩,⟨Z2672,(R (R Z6524 u89 89) u122 122),Z2672,Z2672⟩⟩,⟨⟨Z557,Z3733,Z7375,Z557⟩,⟨(R u32 Z1419 32),Z5241,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z5964,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z2827,Z6732,Z2827,Z2827⟩⟩,⟨⟨Z735,Z4773,(R Z7578 u89 89),Z735⟩,⟨(R u96 Z1603 96),Z5374,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,Z6138,Z2305,Z2305⟩,⟨Z3054,Z6907,Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z261,Z3318,(R Z7134 u122 122),Z261⟩,⟨Z1025,Z4992,(R Z7791 u122 122),Z1025⟩,⟨Z1854,Z5616,Z1854,Z1854⟩,⟨(R u112 Z2477 112),Z6352,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3553,Z7293,(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1235 96),Z5139,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2002,Z5784,Z2002,Z2002⟩,⟨(R u113 Z2724 113),Z6570,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z591,Z3816,(R Z7420 u122 122),Z591⟩,⟨(R u96 Z1458 96),Z5263,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2188 u122 122),(R Z6018 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2844,Z6771,Z2844,Z2844⟩⟩,⟨⟨Z767,Z4816,Z7600,Z767⟩,⟨(R u96 Z1643 96),Z5414,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u105 Z2338 105),Z6174,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u57 Z3106 57),Z6961,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z293,Z3393,(R Z7170 u122 122),Z293⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5057,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5647,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2552 113),(R Z6408 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,Z3617,(R Z7321 u89 89),Z497⟩,⟨Z1329,Z5178,Z1329,Z1329⟩,⟨Z2026,Z5834,Z2026,Z2026⟩,⟨Z2770,(R Z6620 u122 122),Z2770,Z2770⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3860,(R Z7490 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5293,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2226 105),Z6050,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z6829 u89 89),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z883,Z4862,Z7632,Z883⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u112 Z2375 112),(R Z6224 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3156 u121 121),Z6999,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43074 ok43074)
