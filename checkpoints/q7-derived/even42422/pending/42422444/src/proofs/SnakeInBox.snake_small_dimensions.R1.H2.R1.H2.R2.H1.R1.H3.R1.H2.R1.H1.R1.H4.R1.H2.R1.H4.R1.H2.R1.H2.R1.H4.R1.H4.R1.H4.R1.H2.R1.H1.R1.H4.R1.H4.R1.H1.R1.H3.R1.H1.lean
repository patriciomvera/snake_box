import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s34065 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3424567) (lf 7247937550) (lf 1138821)) (node (lf 3154452519) (lf 1135007172595253302) (lf 8781596025174830497828) (lf 3154452519)) (node (lf 1564833) (lf 9371864816135868874792) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 801732001794506790) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3408241) (lf 738671705165316116) (lf 42334217707533)) (node (lf 103915460059301) (lf 1144052856904466556) (lf 8560172053591711318066) (lf 103915460059301)) (node (lf 119310502109321) (lf 9372026955618059157562) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355549880520) (lf 1157555961688080488) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 117108525670547) (lf 900809545872900120) (lf 765702099425329174) (lf 117108525670547)) (node (lf 819754100241744018) (lf 7600842268271616311320) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8781650092566125297862) (lf 801715509120090120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16913170612) (lf 6272640657369000624136) (lf 16913170612) (lf 16913170612))) (node (node (lf 51129237069837) (lf 954870334661230632) (lf 747682207786909722) (lf 51129237069837)) (node (lf 11584834534455803985946) (lf 8043537107742221467678) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12617996333166656798742) (lf 130852689133582) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3416479) (lf 6272586616372495335436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 909817289648668686) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 927851487487967304) (lf 801732000385220646) (lf 89464347826477860678565896)) (node (lf 1728707) (lf 8855337969871575646252) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 1157533967294447658) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479093893) (lf 3187075) (lf 6567779561946705330196) (lf 112710479093893)) (node (lf 61026049810471) (lf 7822122127965194256400) (lf 8781541999571487998020) (lf 61026049810471)) (node (lf 129206509478091) (lf 8855365009061525962828) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441600868396) (lf 765686706262360072) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 2080579607) (lf 819744752848519196) (lf 91266713174038) (lf 2080579607)) (node (lf 101716973625493) (lf 7895918118056491204636) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965201) (lf 1157555955245629448) (lf 7583965201) (lf 7583965201)) (node (lf 2040025) (lf 7453286321284087955464) (lf 2040025) (lf 2040025))) (node (node (lf 8117414157133615890572) (lf 927836092177694764) (lf 7748524308352129875994) (lf 8117414157133615890572)) (node (lf 4094124085) (lf 8043591150937750011934) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 141298384551958) (lf 8120901705) (lf 8120901705)) (node (lf 3277077) (lf 8781397853597086302220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677860873) (lf 3457359) (lf 891806189405683726) (lf 1677860873)) (node (lf 8560118009301034123428) (lf 981896882039767116) (lf 945847188461338662) (lf 8560118009301034123428)) (node (lf 47834058006599) (lf 9372026947921477763116) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 1071954578654478386) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1187857) (lf 734172510832263184) (lf 7305676346494193844244) (lf 1187857)) (node (lf 1450033) (lf 8043555114444149587984) (lf 8781596046065551425610) (lf 1450033)) (node (lf 59929625468997) (lf 9298239990318203011150) (lf 59929625468997) (lf 59929625468997)) (node (lf 131407411798191) (lf 8559955857719852957704) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 972878685320454280) (lf 783715955963707422) (lf 891820483057057814) (lf 972878685320454280)) (node (lf 105015642841255) (lf 6862999529118679597084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1522266157846528083) (lf 1157552656979132428) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654889947322) (lf 8560199052099731406856) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 122058542678175) (lf 927837191689322542) (lf 7748380198661611896868) (lf 122058542678175)) (node (lf 16980091061) (lf 9371864810638310735902) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 17247862806) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 107759387836430) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 981902377450422358) (lf 7453376411968333201450) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 9298239972726016966702) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 1071965570347876385) (lf 1925315) (lf 1925315))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 8781541973183208931348) (lf 12013756563)) (node (lf 11879686289) (lf 9371927853336512643088) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 9372081032898448162936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111225898279994892218925104) (lf 7231817306008113594376) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120407060603019) (lf 1080953531370700830) (lf 115455969345558) (lf 120407060603019)) (node (lf 12416639157) (lf 9371846795140289593372) (lf 12416639157) (lf 12416639157)) (node (lf 14564368595) (lf 141299189956622) (lf 14564368595) (lf 14564368595)) (node (lf 2089199) (lf 76973061816332) (lf 2089199) (lf 2089199))) (node (node (lf 1315079681447624741) (lf 927848737702264884) (lf 8781451909986754379812) (lf 1315079681447624741)) (node (lf 12819325111) (lf 7379472340983537303592) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 1157540563290570778) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457321) (lf 765693303332175886) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 765696601867108366) (lf 1204363)) (node (lf 95668787273890) (lf 918836589504331834) (lf 7231889380094826070054) (lf 95668787273890)) (node (lf 1548449) (lf 9150566937645734903848) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 1157533967026012198) (lf 14832738461) (lf 14832738461))) (node (node (lf 1207006484530167821) (lf 3506545) (lf 891794094777614356) (lf 1207006484530167821)) (node (lf 103915460010125) (lf 6420151563962208682000) (lf 8560181060790966075442) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 9298077857433082495048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621220008) (lf 6051162634893771505672) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 117108257235077) (lf 963859940656201752) (lf 909817289648668694) (lf 117108257235077)) (node (lf 31339638579237) (lf 9371927857734559154200) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065200838) (lf 891801246032773128) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 17114521783) (lf 7453232278088559411208) (lf 17114521783) (lf 17114521783))) (node (node (lf 85837127663781805736280084) (lf 1116985077504344104) (lf 7305676349792728727578) (lf 85837127663781805736280084)) (node (lf 12685107371) (lf 8043555122140730982430) (lf 12685107371) (lf 12685107371)) (node (lf 14967038163) (lf 765700457271476244) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 7231862344203410636812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 1071946878649925646) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 963880284506996808) (lf 7748515307749944885286) (lf 128104447402149)) (node (lf 178125984563269) (lf 7600977387255553949740) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 1044928582843695146) (lf 17114587355) (lf 17114587355))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 8560027921910960783380) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 9371648630159615164432) (lf 945863681135755332) (lf 61026049777679)) (node (lf 8634058124478226456770) (lf 8855392030659290234956) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574799) (lf 945830694041534472) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447000599) (lf 918823944650850332) (lf 891806189405683734) (lf 47832447000599)) (node (lf 12685058197) (lf 9297870667660967264284) (lf 12685058197) (lf 12685058197)) (node (lf 14027448465) (lf 1157506477490077708) (lf 14027448465) (lf 14027448465)) (node (lf 17114833131) (lf 8781451894593591590920) (lf 17114833131) (lf 17114833131))) (node (node (lf 52228882915351) (lf 981879287706239020) (lf 7748542322750639390746) (lf 52228882915351)) (node (lf 4094074925) (lf 7527109338470707314718) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 141299189956630) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 7453250294686092181516) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 93465736462350) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 1144026466477916236) (lf 7231925411090868355114) (lf 8560118009301034107016)) (node (lf 1468220762757857351) (lf 8855274920576303972398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 891820487016497220) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072136) (lf 774708755769425936) (lf 8781415872393642328084) (lf 82209907429036952849072136)) (node (lf 7583703087) (lf 6862999522521609830416) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 9372026969911710318676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317913600174) (lf 738665108095549448) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 50029859676187) (lf 819744752982736926) (lf 107759387836438) (lf 50029859676187)) (node (lf 855785096552530086) (lf 7822239228152575868956) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 120410953375891) (lf 10804707342) (lf 120410953375891) (lf 120410953375891)) (node (lf 1711438235534458972) (lf 8781596009781667708936) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 270361) (lf 981880387217866798) (lf 7231889378995314442276) (lf 270361)) (node (lf 9298010295745849426076) (lf 8043735266125826129950) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12765570287955625000986) (lf 747686059164614682) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3473695) (lf 7748524300655548481548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 900812294652502148) (lf 3309929) (lf 108858899480590) (lf 900812294652502148)) (node (lf 59926672416811) (lf 1135024764781297750) (lf 7748542331546732412970) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1157540566511796298) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 1144003925214478352) (lf 738675003700232214) (lf 1220629)) (node (lf 16174686353) (lf 5829873772398985314328) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 88521021857818) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464106941382832) (lf 8559982879317617229832) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073901723) (lf 1144003926154002462) (lf 7231862351899992031258) (lf 120409073901723)) (node (lf 12416622745) (lf 9298077833243826683932) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 141300532297742) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105473) (lf 6272559594774731063308) (lf 2105473) (lf 2105473))) (node (node (lf 160532187676709) (lf 981883685752750132) (lf 8560172045895129923620) (lf 160532187676709)) (node (lf 12819292335) (lf 9150359772062875484200) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 141297579819034) (lf 8389369947) (lf 8389369947)) (node (lf 3244331) (lf 81371108376590) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 909811792090447886) (lf 1597587)) (node (lf 26940786663461) (lf 981886984287633466) (lf 8560054953404329705510) (lf 26940786663461)) (node (lf 2105529) (lf 7527055302971760164908) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 1044926379994693665) (lf 6376087639) (lf 6376087639))) (node (node (lf 112710479093899) (lf 3252619) (lf 81371108392980) (lf 112710479093899)) (node (lf 846773498580123788) (lf 9371630615761105649680) (lf 909824988512075826) (lf 846773498580123788)) (node (lf 8560262142083443753096) (lf 9371873840927309676616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925323) (lf 7305541231908302716936) (lf 1925323) (lf 1925323))) (node (node (lf 117110136348821) (lf 1134996726496591896) (lf 1071946878649925654) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 9372062965723380514840) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436465225) (lf 945844441561317384) (lf 5436465225) (lf 5436465225)) (node (lf 17047404726) (lf 6567806576947399835656) (lf 17047404726) (lf 17047404726))) (node (node (lf 121506572230805) (lf 783720904101576748) (lf 7231925402294775332890) (lf 121506572230805)) (node (lf 12819325099) (lf 6862972508620426952734) (lf 12819325099) (lf 12819325099)) (node (lf 1777753) (lf 945844442366623764) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 738667311950757900) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581641) (lf 3195211) (lf 891803990382395406) (lf 581641)) (node (lf 128105521160359) (lf 1117002669690388552) (lf 7453376409769309945894) (lf 128105521160359)) (node (lf 117111478853765) (lf 9150503889449974857772) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 1071950180607967274) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582788) (lf 3539325) (lf 6567788569145960087572) (lf 7527046286980976582788)) (node (lf 105015105904807) (lf 8043492064049366286352) (lf 8560235114981610897478) (lf 105015105904807)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 1648386740367253582) (lf 5682263782215928414216) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 48929945346069) (lf 981874339434151964) (lf 1071950177184858134) (lf 48929945346069)) (node (lf 31339772796967) (lf 6862963500321660567580) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 1157509776025010188) (lf 16174948553) (lf 16174948553)) (node (lf 16980467899) (lf 882780301003620360) (lf 16980467899) (lf 16980467899))) (node (node (lf 34636696838159) (lf 1144008874291871788) (lf 945840591391571994) (lf 34636696838159)) (node (lf 8389107757) (lf 8043618172535514284062) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 141300532297750) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 7231925394598193938444) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 909824986230177806) (lf 92918464454789)) (node (lf 163831125213227) (lf 1080977171206242382) (lf 8560090984400371990570) (lf 163831125213227)) (node (lf 117661570228418) (lf 8855355985369596788782) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105565) (lf 1157552660737228868) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559497) (lf 837759150552727568) (lf 7748434233061047418900) (lf 114910844559497)) (node (lf 3288670225) (lf 7600959357463881646096) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 9372081014206750490710) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 891787497707847688) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1270064576834273307) (lf 918823944785068062) (lf 1044943972181000214) (lf 1270064576834273307)) (node (lf 3825655833) (lf 7822257242551085383708) (lf 3825655833) (lf 3825655833)) (node (lf 981902380672499858) (lf 90170758299662) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025498287898684) (lf 76967290454028) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319065) (lf 1144009973803499566) (lf 8560054952304818077732) (lf 1319065)) (node (lf 4228341791) (lf 9150566932148176764958) (lf 4228341791) (lf 4228341791)) (node (lf 14832853147) (lf 801729254693158938) (lf 14832853147) (lf 14832853147)) (node (lf 3195173) (lf 7748542315054057996300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624254603) (lf 3309933) (lf 1071967769371164686) (lf 13624254603)) (node (lf 59926403964941) (lf 1135026963804553306) (lf 8560235099588448108586) (lf 59926403964941)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098120) (lf 1157555959674814538) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 46732801187861) (lf 774708756306296856) (lf 882790193923571734) (lf 46732801187861)) (node (lf 3959857203) (lf 9371648634557661675544) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 1157502079175065608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582613) (lf 6272631650169745866760) (lf 16980582613) (lf 16980582613))) (node (node (lf 8043618172539944263818) (lf 878300894658461736) (lf 738675008532152346) (lf 8043618172539944263818)) (node (lf 16711622809) (lf 9371900838335818137628) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 115459526115342) (lf 14832804037) (lf 14832804037)) (node (lf 1056881) (lf 666609717912698892) (lf 1056881) (lf 1056881))) (node (node (lf 99517413499013) (lf 1144013272338382900) (lf 8560181053094384680996) (lf 99517413499013)) (node (lf 17114325167) (lf 8043618178033072422952) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1157518573728776228) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 91262015422478) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11074084997) (lf 3178821) (lf 765702099425329166) (lf 11074084997)) (node (lf 57727112241161) (lf 1144016570873266234) (lf 7305712385186817523750) (lf 57727112241161)) (node (lf 9445588753034933305504) (lf 9371729710346070769708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 1157555957258895398) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293082253) (lf 3449251) (lf 7305604288900155785236) (lf 95118293082253)) (node (lf 26941189349415) (lf 6715317483540607893520) (lf 8781596032871411892274) (lf 26941189349415)) (node (lf 181424653697099) (lf 9372026963314640552008) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930605) (lf 8781280757807751200776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957885309074) (lf 756694358065217564) (lf 891803990382395414) (lf 7822230220957885309074)) (node (lf 12685058227) (lf 6641539521041959993372) (lf 12685058227) (lf 12685058227)) (node (lf 7583965261) (lf 1157552656710696968) (lf 7583965261) (lf 7583965261)) (node (lf 1693423836756377656) (lf 8560054936911655288840) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 121506572181645) (lf 900814494413422636) (lf 7305793443383040573466) (lf 121506572181645)) (node (lf 12550824091) (lf 9150368773764572102686) (lf 12550824091) (lf 12550824091)) (node (lf 5973401625) (lf 1071945231933227028) (lf 5973401625) (lf 5973401625)) (node (lf 3440913) (lf 7231871351402665394188) (lf 3440913) (lf 3440913)))) (node (node (node (lf 319511) (lf 3342667) (lf 91266713174030) (lf 319511)) (node (lf 101716168319113) (lf 927853684363739212) (lf 8781541983078813581350) (lf 101716168319113)) (node (lf 918844288368394372) (lf 9371900847131911159852) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778321) (lf 1044932980890206258) (lf 778321) (lf 778321))) (node (node (lf 25840603766799) (lf 3473791) (lf 8560036929110215540756) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 6641602564839673528336) (lf 8781695123058330501190) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 6567707497755597504520) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107194376) (lf 1134996726765027356) (lf 945853783786012694) (lf 84628054252200188107194376)) (node (lf 11437260579666835947542) (lf 9371720694350722990108) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1728595) (lf 882794047046451212) (lf 1728595) (lf 1728595)) (node (lf 17114554555) (lf 8560181037701221892104) (lf 17114554555) (lf 17114554555))) (node (node (lf 86441664369572614550765582) (lf 837765199141748782) (lf 6567788577942053109796) (lf 86441664369572614550765582)) (node (lf 12685107357) (lf 9371783745845017919518) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 141301337702422) (lf 16711884953) (lf 16711884953)) (node (lf 3391773) (lf 8560090967907697573900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261111941) (lf 3408225) (lf 1071954575231434766) (lf 110512261111941)) (node (lf 129204361732267) (lf 1080980469741125716) (lf 7748515309948968140842) (lf 129204361732267)) (node (lf 57729259987013) (lf 9150512897748741242926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 1044943976006484038) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252833928) (lf 918841536031588368) (lf 8560172037099036901396) (lf 7674638256168252833928)) (node (lf 11879702697) (lf 9371864802941729341456) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989769924) (lf 9372081016405773746266) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 111225898279995991999184976) (lf 74774038626312) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 120407194837147) (lf 954852741804097566) (lf 1044946171204288534) (lf 120407194837147)) (node (lf 8120639541) (lf 9297996768450533867548) (lf 8120639541) (lf 8120639541)) (node (lf 48933972254741) (lf 141298384551950) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720445434923434078) (lf 801717702841450508) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 1400995) (lf 900827139937992756) (lf 7453286336677250744356) (lf 1400995)) (node (lf 8523341879) (lf 9298239963929923944478) (lf 8523341879) (lf 8523341879)) (node (lf 14698569931) (lf 1157533966220705818) (lf 14698569931) (lf 14698569931)) (node (lf 3326245) (lf 1071933684510982156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 909820593553113227) (lf 3285391) (lf 127550597431310) (lf 909820593553113227)) (node (lf 59927477723149) (lf 1144046259834699888) (lf 1071950177185398826) (lf 59927477723149)) (node (lf 119310502125705) (lf 8855419042361449857082) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 141301337915474) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 1044919782924828694) (lf 86321931657363)) (node (lf 100617462112403) (lf 8043492068447412797464) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967751) (lf 725164211529007112) (lf 131405666967751) (lf 131405666967751)) (node (lf 16913465556) (lf 7453223270889304653832) (lf 16913465556) (lf 16913465556))) (node (node (lf 15944730714125) (lf 900827139132686376) (lf 7231871359099246788634) (lf 15944730714125)) (node (lf 33539064422427) (lf 9371927859933582409756) (lf 33539064422427) (lf 33539064422427)) (node (lf 1761367) (lf 141302814277646) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 891789696731103244) (lf 2105585) (lf 2105585))) (node (node (lf 810740302977712260) (lf 927841589735833654) (lf 909817291930681380) (lf 810740302977712260)) (node (lf 96718788214909369626001440) (lf 7600959370658021179432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1157555957124677668) (lf 14832853205) (lf 14832853205)) (node (lf 3277107) (lf 108856348950542) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 1204357) (lf 3359035) (lf 130849265860622) (lf 1204357)) (node (lf 3691323431) (lf 1144014371850010678) (lf 8781695104366632828964) (lf 3691323431)) (node (lf 2105535) (lf 8855364989270316662824) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 1157532867514368038) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3441009) (lf 747678904554274836) (lf 42334217805837)) (node (lf 95119232770189) (lf 5756068777307456864272) (lf 882803390747803698) (lf 95119232770189)) (node (lf 128106595131529) (lf 9372080998813587701818) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355549880488) (lf 130852689133676) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 117110136283283) (lf 918823944382414872) (lf 801730896981164054) (lf 117110136283283)) (node (lf 837768498751226002) (lf 8043618169236979400728) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 999913480378728646) (lf 1157522969896304648) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 17114800343) (lf 6567788562548890320904) (lf 17114800343) (lf 17114800343))) (node (node (lf 51129237020685) (lf 963862690173468712) (lf 8781397861293667696666) (lf 51129237020685)) (node (lf 103916399648939) (lf 6420241643651337650206) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441748167) (lf 141303216979982) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 693631315676971020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 945846087204503566) (lf 11074183301)) (node (lf 97318121824421) (lf 954873083104755784) (lf 8781451911086266007590) (lf 97318121824421)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 909820594022334506) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835717) (lf 3219847) (lf 7305649324896429572116) (lf 112711552835717)) (node (lf 34637770743823) (lf 7895909104260166680592) (lf 7748542345840383574084) (lf 34637770743823)) (node (lf 113813212455051) (lf 9150512914241415659596) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639371844329504812) (lf 801715503818194952) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 30238650343447) (lf 837759151358033948) (lf 1071947978161569814) (lf 30238650343447)) (node (lf 12416622757) (lf 8043492070646436053020) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 88520081391628) (lf 14027448525) (lf 14027448525)) (node (lf 2039993) (lf 7748434226463977652232) (lf 2039993) (lf 2039993))) (node (node (lf 1302559) (lf 954857689941966892) (lf 8560181047596826542106) (lf 1302559)) (node (lf 4094124077) (lf 6863008537417445982238) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 93461307203606) (lf 5973286937) (lf 5973286937)) (node (lf 3293461) (lf 6567806579146423091212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4899086345) (lf 3539279) (lf 909820588183601166) (lf 4899086345)) (node (lf 8560081976655523119240) (lf 1080976071694614604) (lf 8781596026274342125606) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 9298276000423524368428) (lf 5302198343) (lf 5302198343)) (node (lf 1827037) (lf 1157555958064201778) (lf 1827037) (lf 1827037))) (node (node (lf 9346855575561) (lf 734173610343907344) (lf 7453250299084138692628) (lf 9346855575561)) (node (lf 3288719405) (lf 9371720687753653223440) (lf 8781695125257353756746) (lf 3288719405)) (node (lf 51132458639373) (lf 9372026966613175435342) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203773255855) (lf 666607518889443336) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7969822190145161560200) (lf 878297595452440606) (lf 909834881834975254) (lf 7969822190145161560200)) (node (lf 12819292339) (lf 7527082315773431414812) (lf 12819292339) (lf 12819292339)) (node (lf 120410953392339) (lf 141296640294924) (lf 120410953392339) (lf 120410953392339)) (node (lf 138554170359994) (lf 8781559980984648679432) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1318945) (lf 927848737299611694) (lf 8560036937906308562980) (lf 1318945)) (node (lf 12684992669) (lf 8043708244528061857822) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 130852689133590) (lf 52232909905947) (lf 52232909905947)) (node (lf 3359007) (lf 8560172032700990390284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 756688309946753156) (lf 3539297) (lf 1071964470836232206) (lf 756688309946753156)) (node (lf 8633913990596238000266) (lf 981902379597906006) (lf 7748524317148222898218) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 9372026949020989390894) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1071965573770756166) (lf 1925283) (lf 1925283))) (node (node (lf 14161240211) (lf 1080953530431176720) (lf 7748542319452104507412) (lf 14161240211)) (node (lf 16174686381) (lf 9372026932528314974224) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989720716) (lf 141296371245064) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507192074449) (lf 7305604282303086018568) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120409073885339) (lf 1080971123556745246) (lf 1071972167417741334) (lf 120409073885339)) (node (lf 12416639145) (lf 7600977378459460927516) (lf 12416639145) (lf 12416639145)) (node (lf 14832804051) (lf 107762944606222) (lf 14832804051) (lf 14832804051)) (node (lf 2089183) (lf 1071933684510212108) (lf 2089183) (lf 2089183))) (node (node (lf 1315079681447624741) (lf 954862087988478004) (lf 7305793448880598712356) (lf 1315079681447624741)) (node (lf 12819325103) (lf 7527046293573482151976) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 1044923634571608090) (lf 1810525) (lf 1810525)) (node (lf 3522857) (lf 891794094777597966) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 801725399422943246) (lf 1335435)) (node (lf 100066833784994) (lf 918841538850160698) (lf 7305676356389798494246) (lf 100066833784994)) (node (lf 2105533) (lf 9298239969427482083368) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 1157536166049300518) (lf 16980353181) (lf 16980353181))) (node (node (lf 95117487743115) (lf 3539313) (lf 909808493555531796) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 6862873421732043227152) (lf 891810590002561074) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 9371864833728054919240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1958123) (lf 6124949611188743929864) (lf 1958123) (lf 1958123))) (node (node (lf 117110136316053) (lf 981874339165716504) (lf 945846087204503574) (lf 117110136316053)) (node (lf 33538661834789) (lf 9150666008041444212760) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978770998051014) (lf 1157533965012746248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17047683286) (lf 7748380183268449107976) (lf 17047683286) (lf 17047683286))) (node (node (lf 85837127663781805736280076) (lf 1134999476013858856) (lf 7453250302382673575962) (lf 85837127663781805736280076)) (node (lf 12685107355) (lf 9297933719155262193694) (lf 12685107355) (lf 12685107355)) (node (lf 14430134471) (lf 1157518572655034388) (lf 14430134471) (lf 14430134471)) (node (lf 3383707) (lf 7305649320498383061004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122889) (lf 3490121) (lf 765703198936973326) (lf 122889)) (node (lf 97318121824393) (lf 981894680869027912) (lf 8560172046994641551398) (lf 97318121824393)) (node (lf 178126521434181) (lf 7822338316140471222316) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 1157552658992398378) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 738671709997269012) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 6346391609265000529936) (lf 8781596042767016542276) (lf 91276186993368266130636814)) (node (lf 8634004080183119200394) (lf 9298113888429124780108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 1044909887320080392) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447049751) (lf 927831143905607708) (lf 909820588183601174) (lf 47832447049751)) (node (lf 12148056213) (lf 9371657643955939688476) (lf 12148056213) (lf 12148056213)) (node (lf 14027432137) (lf 88520081457164) (lf 14027432137) (lf 14027432137)) (node (lf 17114833115) (lf 7453367386077380771848) (lf 17114833115) (lf 17114833115))) (node (node (lf 34636696870927) (lf 1080958479508570156) (lf 8560199061995336056858) (lf 34636696870927)) (node (lf 4094074909) (lf 7600896314765679738910) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 107762944606230) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 7748398199865981878284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 1071950177184858126) (lf 40133852274697)) (node (lf 1400875) (lf 1144026468625399884) (lf 7305712387385840779306) (lf 1400875)) (node (lf 118211393167559) (lf 7600959373956556062766) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 1157533969039278148) (lf 1826977) (lf 1826977))) (node (node (lf 82209907429036952849055752) (lf 783715955024183312) (lf 7231925398996240449556) (lf 82209907429036952849055752)) (node (lf 3288703017) (lf 7527109330774125920272) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 9372081013107238862932) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696787118) (lf 747672307484508168) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 50031738724379) (lf 837759151492251678) (lf 1071964470836232214) (lf 50031738724379)) (node (lf 1515577) (lf 8043600157037493141532) (lf 1515577) (lf 1515577)) (node (lf 981902380739748034) (lf 17247158286) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1711438235534458940) (lf 1044909887589253128) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 270353) (lf 1080959579020197934) (lf 7305676355290286866468) (lf 270353)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 12765570287955624935450) (lf 1157516374034399258) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490079) (lf 8560181039900245147660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900812294652559497) (lf 3178861) (lf 1071965570347876366) (lf 900812294652559497)) (node (lf 24741897609229) (lf 1144031964036055126) (lf 8560199070791429079082) (lf 24741897609229)) (node (lf 114912455614661) (lf 8043618184630142189620) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 1044946175029739594) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29139004497941) (lf 734172511369134104) (lf 747682203089190934) (lf 29139004497941)) (node (lf 1466419) (lf 6862891440528599253016) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 141302814277665) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011328954544) (lf 693629116653715464) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 6862900449933387776138) (lf 774711505823563816) (lf 7305649328194964455450) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 9371864809538799108124) (lf 16711622837) (lf 16711622837)) (node (lf 14295916693) (lf 111061479538702) (lf 14295916693) (lf 14295916693)) (node (lf 1056895) (lf 6567707499954620760076) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 882795694166409252) (lf 99517413531813)) (node (lf 12819292319) (lf 7600842277067709333544) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1071945232335880218) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 1071938082556772366) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 873787397950750852) (lf 3506497) (lf 945840589646282766) (lf 873787397950750852)) (node (lf 31338833174565) (lf 981891933633462330) (lf 765703203366191142) (lf 31338833174565)) (node (lf 1450145) (lf 7600842279266732589100) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1157552658723962918) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552835723) (lf 3375481) (lf 1071938082556788756) (lf 112711552835723)) (node (lf 846771849111306380) (lf 5829873768000938803216) (lf 8781560004074392862770) (lf 846771849111306380)) (node (lf 1663051) (lf 8855419050058031251528) (lf 1663051) (lf 1663051)) (node (lf 1925291) (lf 7748263089678137262088) (lf 1925291) (lf 1925291))) (node (node (lf 117110136283269) (lf 1144003925751349272) (lf 765703198936973334) (lf 117110136283269)) (node (lf 101716973740197) (lf 9372080980121890029592) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 1157540562082611208) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 7231889363602151653384) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 810742501865848876) (lf 7305712378589747757082) (lf 121506572230797)) (node (lf 12819325083) (lf 7379481342685233922078) (lf 12819325083) (lf 12819325083)) (node (lf 5973401685) (lf 1157540562887917588) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 8781388846397831544844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188431) (lf 3244363) (lf 909818389160312846) (lf 188431)) (node (lf 128104447402121) (lf 1135017068199903304) (lf 7748524314949199642662) (lf 128104447402121)) (node (lf 117111747289221) (lf 9371864818334892130348) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587343) (lf 1157555957527330858) (lf 17114587343) (lf 17114587343))) (node (node (lf 2080514063) (lf 3359103) (lf 7305658332095684329492) (lf 2080514063)) (node (lf 131403384971431) (lf 8855148803294062952464) (lf 945864780647383110) (lf 131403384971431)) (node (lf 59928820162635) (lf 9150666036628746534988) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648379043718479918) (lf 6051198663690790535176) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 48929945346057) (lf 981891931620196380) (lf 882803388063301654) (lf 48929945346057)) (node (lf 31339772796951) (lf 7527046286976412385308) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 1157515273583230988) (lf 14027399313) (lf 14027399313)) (node (lf 16980336827) (lf 8781532959386884407304) (lf 16980336827) (lf 16980336827))) (node (node (lf 52228882882575) (lf 1144021519279570988) (lf 8781596019677272358938) (lf 52228882882575)) (node (lf 8389107741) (lf 8855274911780210950174) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 111061479538710) (lf 14564368537) (lf 14564368537)) (node (lf 3277083) (lf 7305712370893166362636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110510650499205) (lf 3539291) (lf 945853783786012686) (lf 110510650499205)) (node (lf 163831125229611) (lf 1135020366734786638) (lf 801734199408476202) (lf 163831125229611)) (node (lf 1646665) (lf 9150503890549486485550) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 141300398391364) (lf 1810593) (lf 1810593))) (node (node (lf 936836693155217544) (lf 900809545336029200) (lf 8781451901190661357588) (lf 936836693155217544)) (node (lf 7583703081) (lf 7822320286348798918672) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 9150666044325327929434) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946225) (lf 909801896485765128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1270064576834289691) (lf 918841536971112478) (lf 108858899480598) (lf 1270064576834289691)) (node (lf 8120639543) (lf 8043618171436002656284) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 91262015512590) (lf 1744981) (lf 1744981)) (node (lf 2072797) (lf 738667307118739468) (lf 2072797) (lf 2072797))) (node (node (lf 1319057) (lf 819754099167117364) (lf 8781415881189735350308) (lf 1319057)) (node (lf 8523341883) (lf 9298140884738121613342) (lf 8523341883) (lf 8523341883)) (node (lf 14967070931) (lf 1157522971104264218) (lf 14967070931) (lf 14967070931)) (node (lf 3227941) (lf 8560235083095773691916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476885643) (lf 3342701) (lf 1044950569250865166) (lf 11476885643)) (node (lf 59926672416805) (lf 1117024659922944112) (lf 945849387484594218) (lf 59926672416805)) (node (lf 128107132035271) (lf 8043618185729653817398) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 1044950573076250706) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1243039678521868309) (lf 878296495538143256) (lf 891797393312530454) (lf 1243039678521868309)) (node (lf 3959873587) (lf 6420178589958019465240) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929432590) (lf 88519812956168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582581) (lf 6567779555349635563528) (lf 16980582581) (lf 16980582581))) (node (node (lf 8043618171440365453450) (lf 819747502097350696) (lf 8781388854094412939290) (lf 8043618171440365453450)) (node (lf 9150418326558640242840) (lf 8855419025868775440412) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832803989) (lf 115457378631694) (lf 14832803989) (lf 14832803989)) (node (lf 2105599) (lf 747674506507763724) (lf 2105599) (lf 2105599))) (node (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 891802893421166628) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 8855274917277769089064) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1157536165915082788) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 93461307113486) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13221568645) (lf 3195205) (lf 801730896981164046) (lf 13221568645)) (node (lf 57727112224777) (lf 918844286085726280) (lf 7453286337776762372134) (lf 57727112224777)) (node (lf 1614019) (lf 9371756731943835041836) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 801734202965245994) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479126669) (lf 3473785) (lf 7453178241490100633620) (lf 112710479126669)) (node (lf 26941189349391) (lf 6862891436130552741904) (lf 7453376426261984362564) (lf 26941189349391)) (node (lf 181425459003467) (lf 9298276015816687157320) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129722466349) (lf 74768267198472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230218758660702340) (lf 774708756574732316) (lf 909818389160312854) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 6862900449926877265948) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 88519813726216) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070709319761976) (lf 8781415865796572561416) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8117288054694580748428) (lf 900827139401121836) (lf 7453367395972985421850) (lf 8117288054694580748428)) (node (lf 12550758555) (lf 9297942726354516951070) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 1157555956050935828) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 7305658327697637818380) (lf 3457297) (lf 3457297)))) (node (node (node (lf 581655) (lf 3391821) (lf 1071947978161569806) (lf 581655)) (node (lf 128105521160357) (lf 954875282128011340) (lf 7748542329347709157414) (lf 128105521160357)) (node (lf 954873085387358340) (lf 8855419034664868462636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 761945) (lf 1157552659529269298) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3506559) (lf 8781397857995132813332) (lf 43432789811215)) (node (lf 1071953480082866342) (lf 6862963493724590800912) (lf 1071965570348187718) (lf 1071953480082866342)) (node (lf 59929625469003) (lf 9372081008709192351820) (lf 59929625469003) (lf 59929625469003)) (node (lf 140203907735727) (lf 7305577260705321746440) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715094446217) (lf 1144003926019784732) (lf 1044932977064558614) (lf 101715094446217)) (node (lf 101717107957927) (lf 7822203199355556839452) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 1157532865769537548) (lf 50033618231379) (lf 50033618231379)) (node (lf 15772377275) (lf 891787500258377736) (lf 15772377275) (lf 15772377275))) (node (node (lf 122056529404058) (lf 900815593925050414) (lf 7231871364596804927524) (lf 122056529404058)) (node (lf 16980091067) (lf 7600959365160463040542) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 127554154201110) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 801717706734059532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 891820483057057806) (lf 92919001391241)) (node (lf 129205167038635) (lf 1117009266760155220) (lf 8560172049193664806954) (lf 129205167038635)) (node (lf 40136939708425) (lf 9298086850338686091310) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105553) (lf 1157552660871446598) (lf 2105553) (lf 2105553))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 882786898073387028) (lf 10403094675)) (node (lf 11879702673) (lf 8043708236831480463376) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 9298276037806919712880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991999184944) (lf 1071931485487022088) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 102814874558611) (lf 963859941058854942) (lf 111057922768918) (lf 102814874558611)) (node (lf 3825541145) (lf 9371783744745506291740) (lf 3825541145) (lf 3825541145)) (node (lf 51132995510293) (lf 141298653020174) (lf 51132995510293) (lf 51132995510293)) (node (lf 1720445434923434046) (lf 891789696731037708) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 1466531) (lf 918833290969448500) (lf 7748434241857140441124) (lf 1466531)) (node (lf 4228243487) (lf 9372026940224896368670) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 909815645750247450) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 81365337014286) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155085) (lf 3309935) (lf 1071984262045827086) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 1135043456478969976) (lf 7305793456577180106802) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 9150566947541339553850) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 1071972170840522834) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516071190675) (lf 819744752580083736) (lf 84669643309078) (lf 99516071190675)) (node (lf 102816485367955) (lf 7822176175558769311768) (lf 102816485367955) (lf 102816485367955)) (node (lf 122609439695047) (lf 747672307484598280) (lf 122609439695047) (lf 122609439695047)) (node (lf 16913465524) (lf 7748371176069194350600) (lf 16913465524) (lf 16913465524))) (node (node (lf 33537051025429) (lf 918826693899681832) (lf 7305658335394219212826) (lf 33537051025429)) (node (lf 34638576050203) (lf 9372026939125384740892) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106587159) (lf 10805411854) (lf 48934106587159) (lf 48934106587159)) (node (lf 3219847) (lf 909804095509020684) (lf 3219847) (lf 3219847))) (node (node (lf 810742502000967812) (lf 963870386754863158) (lf 8781559996377811468324) (lf 810742502000967812)) (node (lf 1564861) (lf 8043681228427855724584) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 765703206922960934) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 111055640641550) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1335429) (lf 3391803) (lf 738675003700232206) (lf 1335429)) (node (lf 1324087980348211239) (lf 900822190994817082) (lf 1071946878650515492) (lf 1324087980348211239)) (node (lf 1548473) (lf 9150512894450206359592) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 891803990382395425) (lf 14832803997) (lf 14832803997))) (node (node (lf 1207006483456327693) (lf 3457393) (lf 765693303332192276) (lf 1207006483456327693)) (node (lf 103915460059277) (lf 5829855753602429288464) (lf 8781532982476628590642) (lf 103915460059277)) (node (lf 128107132035209) (lf 8855355999663247949896) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033337000) (lf 141303216980076) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 99516339658901) (lf 927831143637172248) (lf 882795691481792534) (lf 99516339658901)) (node (lf 837769598262853778) (lf 9371864807339775852568) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1071971074416656582) (lf 882794046778015752) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114800311) (lf 7231871349203642138632) (lf 17114800311) (lf 17114800311))) (node (node (lf 85835946946058649289785356) (lf 981877088682983464) (lf 6567806586843004485658) (lf 85835946946058649289785356)) (node (lf 12685107379) (lf 6862963501421172195358) (lf 12685107379) (lf 12685107379)) (node (lf 14564384979) (lf 725164212334313492) (lf 14564384979) (lf 14564384979)) (node (lf 3482023) (lf 8781343810401557757964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 1044925280483049486) (lf 13221666949)) (node (lf 101716168335525) (lf 954873085252239432) (lf 7305793449980110340134) (lf 101716168335525)) (node (lf 46734412161093) (lf 9298059827641410191404) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 1157536166317735978) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552966797) (lf 3375485) (lf 7453223277486374420500) (lf 112711552966797)) (node (lf 61027123585067) (lf 8043483056850111528976) (lf 909834884116725828) (lf 61027123585067)) (node (lf 120410282221707) (lf 9298086866831360507980) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441399271468) (lf 882780298318823432) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 47830836387863) (lf 878304192388087836) (lf 801734195516096534) (lf 47830836387863)) (node (lf 12416622741) (lf 8855148809891132719132) (lf 12416622741) (lf 12416622741)) (node (lf 14027448521) (lf 141296639524876) (lf 14027448521) (lf 14027448521)) (node (lf 16712016089) (lf 8560090965708674318344) (lf 16712016089) (lf 16712016089))) (node (node (lf 17044242358287) (lf 954870334929666092) (lf 891797395863027738) (lf 17044242358287)) (node (lf 4094124061) (lf 8043600158137004769310) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 93469293232150) (lf 8120901657) (lf 8120901657)) (node (lf 3326229) (lf 7231889365801174908940) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4899151881) (lf 3227987) (lf 945849385739436046) (lf 4899151881)) (node (lf 8560118005452542083208) (lf 1117004868713644108) (lf 8781695105466144456742) (lf 8560118005452542083208)) (node (lf 5839069255) (lf 9372062976718496792620) (lf 5839069255) (lf 5839069255)) (node (lf 1827033) (lf 891820483057057825) (lf 1827033) (lf 1827033))) (node (node (lf 82208726765350394861289480) (lf 878288798419763216) (lf 7748398204264028389396) (lf 82208726765350394861289480)) (node (lf 3288719401) (lf 7379481334988652527632) (lf 1071967769371443274) (lf 3288719401)) (node (lf 59928551661581) (lf 9372062995410194464846) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788374734) (lf 8781316786604770230280) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269787) (lf 810737553727979550) (lf 945863679390810134) (lf 1269787)) (node (lf 12282388647) (lf 8043591149838238384156) (lf 12282388647) (lf 12282388647)) (node (lf 118211795902611) (lf 1157555955514064908) (lf 118211795902611) (lf 118211795902611)) (node (lf 139653681987770) (lf 8560235080896750436360) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 270367) (lf 954858789453594670) (lf 8781397866791225835556) (lf 270367)) (node (lf 16980091053) (lf 8855364983772758523934) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 141303216979990) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408159) (lf 882782500026875916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900803498022609028) (lf 3211625) (lf 909835981346619406) (lf 900803498022609028)) (node (lf 8633913991695749628042) (lf 1080981569252753494) (lf 891806191956049962) (lf 8633913991695749628042)) (node (lf 99135164195684672269221896) (lf 9298276001523035996206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15705063586) (lf 1157555959406379078) (lf 15705063586) (lf 15705063586))) (node (node (lf 14161436819) (lf 1116982327450206224) (lf 909808495837659156) (lf 14161436819)) (node (lf 11879653521) (lf 9298275985030361579536) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 10805583886) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 7453178234893030866952) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 102815008776339) (lf 1116982328389730334) (lf 127550597431318) (lf 102815008776339)) (node (lf 12416639129) (lf 7822338307344378200092) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785941) (lf 141300398063630) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089151) (lf 6051198665889813790732) (lf 2089151) (lf 2089151))) (node (node (lf 160531650773029) (lf 954870335466537012) (lf 7453367401470543560740) (lf 160531650773029)) (node (lf 12819325087) (lf 7822194198753371848744) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 1157552657918656538) (lf 6241869909) (lf 6241869909)) (node (lf 3162411) (lf 909808493555515406) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 882790193923571726) (lf 1597579)) (node (lf 100067236438178) (lf 927843788759089210) (lf 7453250308979743342630) (lf 100067236438178)) (node (lf 1515697) (lf 9372026945722454507560) (lf 1515697) (lf 1515697)) (node (lf 9298154428528259072156) (lf 945847186716147745) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 112709673787531) (lf 3424627) (lf 945837291111366676) (lf 112709673787531)) (node (lf 846773498580123812) (lf 7600743184681767469072) (lf 8781541989675883348018) (lf 846773498580123812)) (node (lf 8560262138234951729288) (lf 8855365006862502707272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 6567671468958578475016) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 1080953530968047640) (lf 1044925280483049494) (lf 99516339626117)) (node (lf 29140480991253) (lf 9372026936926361485336) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 909815644542287880) (lf 1712209) (lf 1712209)) (node (lf 17047683254) (lf 8560036922513145774088) (lf 17047683254) (lf 17047683254))) (node (node (lf 85837127663781805736230924) (lf 1144006675268616232) (lf 7748398207562563272730) (lf 85837127663781805736230924)) (node (lf 12819325107) (lf 9371720695450234617886) (lf 12819325107) (lf 12819325107)) (node (lf 14967038151) (lf 1157522970701611028) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 7453223273088327909388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188425) (lf 3539273) (lf 801731996492808206) (lf 188425)) (node (lf 128104984289447) (lf 1080973872671359048) (lf 882796793678037030) (lf 128104984289447)) (node (lf 178126521466949) (lf 8043699245025388494892) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 93469293772842) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 8781388850795878055956) (lf 7527046286980976582794)) (node (lf 97318524510375) (lf 6862900443329807499280) (lf 7748542346939895201862) (lf 97318524510375)) (node (lf 8634058123378647646346) (lf 8855419052257054507084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856700463) (lf 74774038560776) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 954852741669879836) (lf 945849385739436054) (lf 1253401)) (node (lf 6936804533563976614036) (lf 8043537106642709839900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 141296639590412) (lf 16174948557) (lf 16174948557)) (node (lf 17114833083) (lf 7748515291257270468616) (lf 17114833083) (lf 17114833083))) (node (node (lf 52228882915343) (lf 1116987276527599660) (lf 909811794372542490) (lf 52228882915343)) (node (lf 8389107765) (lf 7822257243650597011486) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 141300398063638) (lf 14564384921) (lf 14564384921)) (node (lf 3473689) (lf 765688909715030028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 882803388063301646) (lf 40134926016521)) (node (lf 32438747504683) (lf 954876381639639118) (lf 7453286339975785627690) (lf 32438747504683)) (node (lf 113263121064130) (lf 8855337970971087274030) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810649) (lf 1157536168062566468) (lf 1810649) (lf 1810649))) (node (node (lf 97316510998665) (lf 810737552788455440) (lf 7305712375291212873748) (lf 97316510998665)) (node (lf 3288702993) (lf 7600896307069098344464) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 801715503818260488) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 878304192522305566) (lf 909835981346619414) (lf 50031738740763)) (node (lf 3825655861) (lf 7379535384781250838556) (lf 3825655861) (lf 3825655861)) (node (lf 963886882651390098) (lf 88521021014030) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1711438235534327868) (lf 8781695088973470040072) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1319071) (lf 1116988376039227438) (lf 7453250307880231714852) (lf 1319071)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 14832853203) (lf 765700457674129434) (lf 14832853203) (lf 14832853203)) (node (lf 3522847) (lf 891789699281633292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3195245) (lf 945866977925742606) (lf 10403029131)) (node (lf 59926403964965) (lf 1080983768276009050) (lf 909820590465564714) (lf 59926403964965)) (node (lf 119310502125765) (lf 9371864822732938641460) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 1157552661139882058) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190542357) (lf 734173610880778264) (lf 765696601867108374) (lf 46731190542357)) (node (lf 32439284441139) (lf 7822122132363240767512) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197523471) (lf 17247862817) (lf 61028197523471) (lf 61028197523471)) (node (lf 679987) (lf 8781343808202534502408) (lf 679987) (lf 679987))) (node (node (lf 8043492070650799079562) (lf 783718705078321192) (lf 7453223280784909303834) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 8043735265026314502172) (lf 12416524441) (lf 12416524441)) (node (lf 14564368581) (lf 141300800765966) (lf 14564368581) (lf 14564368581)) (node (lf 1056893) (lf 7231790286609372577804) (lf 1056893) (lf 1056893))) (node (node (lf 95119098552453) (lf 1116991674574110772) (lf 7453376408669798318116) (lf 95119098552453)) (node (lf 17114325175) (lf 8855220874082240544808) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1157555956453589018) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 84664140349454) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 9463472261) (lf 3522881) (lf 84669643309070) (lf 9463472261)) (node (lf 22542605918217) (lf 1080966176089964602) (lf 8781415882289246978086) (lf 22542605918217)) (node (lf 2105521) (lf 8855220876281263800364) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 141298385125414) (lf 8523604059) (lf 8523604059))) (node (node (lf 86321394720901) (lf 3408249) (lf 6051225691885624573972) (lf 86321394720901)) (node (lf 846773498580074636) (lf 6346382602065745772560) (lf 8560235103986494619698) (lf 846773498580074636)) (node (lf 50033081294923) (lf 9150666034429723279432) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 8559919828922833928200) (lf 15772246187) (lf 15772246187))) (node (node (lf 6641530511650192507012) (lf 734173611149213724) (lf 801731996492808214) (lf 6641530511650192507012)) (node (lf 12416622771) (lf 6346391615862070296604) (lf 12416622771) (lf 12416622771)) (node (lf 5436465169) (lf 1044909887320236040) (lf 5436465169) (lf 5436465169)) (node (lf 1693423836756508760) (lf 7305676339897124077576) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 121508719730843) (lf 819749701120606252) (lf 7453286331179692605466) (lf 121508719730843)) (node (lf 102816351084699) (lf 8043564129339985739806) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 1157552657516003348) (lf 5973401673) (lf 5973401673)) (node (lf 3375377) (lf 6272640659568023879692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 319503) (lf 3260747) (lf 945847186716147726) (lf 319503)) (node (lf 97318121808009) (lf 1144024267454660680) (lf 8560181054193896308774) (lf 97318121808009)) (node (lf 954875284611965122) (lf 8855364991469339918380) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14966972575) (lf 1157536166854606898) (lf 14966972575) (lf 14966972575))) (node (node (lf 3154255887) (lf 3383707) (lf 7453232284685629177876) (lf 3154255887)) (node (lf 131404458746023) (lf 9297870661063897497616) (lf 8781596043866528170054) (lf 131404458746023)) (node (lf 51132458688581) (lf 9372026965513663807564) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735787) (lf 6124985639985762959368) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84628054252200188107210772) (lf 1080953531236483100) (lf 891810587452260374) (lf 84628054252200188107210772)) (node (lf 34638307680295) (lf 8043555121041219354652) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 765700456734605324) (lf 16174948497) (lf 16174948497)) (node (lf 17114685659) (lf 7453376393276635529224) (lf 17114685659) (lf 17114685659))) (node (node (lf 86441664369572614550798358) (lf 810743601377476654) (lf 1071941381092376602) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 9150422816960100646942) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 141300800765974) (lf 16711885001) (lf 16711885001)) (node (lf 3293467) (lf 7453286323483111211020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 1044932977064558606) (lf 92919001325701)) (node (lf 102816082665643) (lf 1144027565989544014) (lf 8781451913285289263146) (lf 102816082665643)) (node (lf 44535120453701) (lf 9371864819434403758126) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 1157555959272161348) (lf 1777873) (lf 1777873))) (node (node (lf 936845490254913676) (lf 900827137522073616) (lf 7305793440084505690132) (lf 936845490254913676)) (node (lf 7583703057) (lf 9150485859658302554128) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 9298239996915272777818) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 945830694041600008) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421711769747) (lf 927831144039825438) (lf 1071965570347876374) (lf 87421711769747)) (node (lf 3825639465) (lf 8855274910680699322396) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 91270269943822) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072765) (lf 747674506507698188) (lf 2072765) (lf 2072765))) (node (node (lf 1351843) (lf 837768497676632116) (lf 7231925407792333471780) (lf 1351843)) (node (lf 4228309039) (lf 9371927861033094037534) (lf 4228309039) (lf 4228309039)) (node (lf 14967070923) (lf 882794047985975322) (lf 14967070923) (lf 14967070923)) (node (lf 3260709) (lf 945832894810177548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624369291) (lf 3162479) (lf 115455969345550) (lf 13624369291)) (node (lf 59927477723173) (lf 1135039058432458864) (lf 8781596028473365381162) (lf 59927477723173)) (node (lf 114912455614601) (lf 9371864826031473524794) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 1157552661676752978) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1243039680132481045) (lf 783715955561054232) (lf 909811792090447894) (lf 1243039680132481045)) (node (lf 1378133375436881971) (lf 6862900447727854010392) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 114912858300615) (lf 666607520298729480) (lf 114912858300615) (lf 114912858300615)) (node (lf 16711852213) (lf 7231862342004387381256) (lf 16711852213) (lf 16711852213))) (node (node (lf 8043618172539877081226) (lf 837761900606865448) (lf 6272640667264605274138) (lf 8043618172539877081226)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 14295802005) (lf 141301337702414) (lf 14295802005) (lf 14295802005)) (node (lf 2105597) (lf 801717702841516044) (lf 2105597) (lf 2105597))) (node (node (lf 810742502202319010) (lf 900819991971561526) (lf 8781541981979301953572) (lf 810742502202319010)) (node (lf 516153) (lf 9150422822457658785832) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 1157552658589745188) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 97859890495502) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 10000375941) (lf 3227973) (lf 882795691481792526) (lf 10000375941)) (node (lf 89462576903014139050622984) (lf 918844288233209928) (lf 7748434242956652068902) (lf 89462576903014139050622984)) (node (lf 1630403) (lf 8043618180232095678508) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1157522972178006058) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552868493) (lf 3506553) (lf 6125057704176870785044) (lf 112711552868493)) (node (lf 34637770743847) (lf 7526974222785304559632) (lf 7748524331441874059332) (lf 34637770743847)) (node (lf 181425459019851) (lf 9372062992111659581512) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 738665108095483912) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 945847186716147734) (lf 7822230220957683957892)) (node (lf 12148170917) (lf 7600770212876601507868) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 141296371859464) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070709319761976) (lf 7231925392399170682888) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8117414157133615939732) (lf 918828892922937388) (lf 882790196608270362) (lf 8117414157133615939732)) (node (lf 7010609527555859234970) (lf 9371729702649489375262) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901717) (lf 90170758299670) (lf 8120901717) (lf 8120901717)) (node (lf 3490065) (lf 7748380185467472363532) (lf 3490065) (lf 3490065)))) (node (node (node (lf 581671) (lf 3490125) (lf 801734195516096526) (lf 581671)) (node (lf 128104447385737) (lf 963882481382768716) (lf 8781559997477323096102) (lf 128104447385737)) (node (lf 954875284410613892) (lf 9298140892434703007788) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1056857) (lf 97867340283954) (lf 1056857) (lf 1056857))) (node (node (lf 43433863553039) (lf 3539327) (lf 6567806583544469602324) (lf 43433863553039)) (node (lf 1071961176731410602) (lf 7527046280379342618640) (lf 8560235117180634153034) (lf 1071961176731410602)) (node (lf 59928551710733) (lf 8855419053356566134862) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191861423) (lf 7453151213295266594824) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 828750302635262088) (lf 756694358199435294) (lf 97863783038998) (lf 828750302635262088)) (node (lf 12416639155) (lf 8043564128240474112028) (lf 12416639155) (lf 12416639155)) (node (lf 5839167571) (lf 945844441829752844) (lf 5839167571) (lf 5839167571)) (node (lf 139654890078426) (lf 8781541966586139164680) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 999903581619609754) (lf 900827139535339566) (lf 7305658340891777351716) (lf 999903581619609754)) (node (lf 12685058221) (lf 8043681222930297585694) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278219) (lf 141302814277654) (lf 51133398278219) (lf 51133398278219)) (node (lf 3473693) (lf 8781451896792614846476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 909834881834975246) (lf 110511187435657)) (node (lf 6862972516324592599178) (lf 1135023665269669972) (lf 882798992701292586) (lf 6862972516324592599178)) (node (lf 57729259986953) (lf 8855419035764380090414) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 108862456561734) (lf 1712289) (lf 1712289))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 7748524305053594992660) (lf 12013707411)) (node (lf 16174686383) (lf 8855364976076177129488) (lf 16174686383) (lf 16174686383)) (node (lf 936861435992506508) (lf 9372063014101892137072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111225898279995991998988336) (lf 6051225685288554807304) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120407060603027) (lf 981874339568369694) (lf 1071967769371164694) (lf 120407060603027)) (node (lf 8120639529) (lf 8043681221830785957916) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429731860) (lf 97867339808782) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1720445434923302974) (lf 909804095508955148) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1351717) (lf 918841538447507508) (lf 8560090981101837107236) (lf 1351717)) (node (lf 8523341871) (lf 9298275992726942973982) (lf 8523341871) (lf 8523341871)) (node (lf 14698569883) (lf 1157536165243994138) (lf 14698569883) (lf 14698569883)) (node (lf 3408169) (lf 738671705165299726) (lf 3408169) (lf 3408169)))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 130849266565134) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 1144050655733727352) (lf 7453367409167124955186) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 9298140900131284402234) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 1157555960211685458) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235091) (lf 837759151089598488) (lf 1071941381091704854) (lf 117108257235091)) (node (lf 102816619585683) (lf 7527046284777389129752) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717255) (lf 1157516372826439688) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555109834932) (lf 8560027915313891016712) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 51129237069845) (lf 918841537642201128) (lf 7453232287984164061210) (lf 51129237069845)) (node (lf 32439015923739) (lf 9372062967922403770396) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641470487) (lf 17247862798) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 76973061881868) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 8560235096289913225252) (lf 1368103)) (node (lf 1564857) (lf 9298059825442386935848) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 1157518573862993958) (lf 16980353243) (lf 16980353243)) (node (lf 3424565) (lf 115454224023566) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1597573) (lf 3506491) (lf 747682203089190926) (lf 1597573)) (node (lf 100617059377319) (lf 900827140340645946) (lf 6567806593440074252326) (lf 100617059377319)) (node (lf 1548465) (lf 8855419032465845207080) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 891803994342080550) (lf 16980353229) (lf 16980353229))) (node (node (lf 1207006484530069517) (lf 3482023) (lf 801722100888027156) (lf 1207006484530069517)) (node (lf 97318390243469) (lf 6346364587667236257808) (lf 7453376416366379712562) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 9150503904843137646664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355079848104) (lf 5460866824533992112136) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 117108525703317) (lf 954852741401444376) (lf 891802890870751254) (lf 117108525703317)) (node (lf 1482805) (lf 8855419023669752184856) (lf 1482805) (lf 1482805)) (node (lf 1071978771065200842) (lf 1157532865501102088) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16711868599) (lf 7305658325498614562824) (lf 16711868599) (lf 16711868599))) (node (node (lf 85837127537679366701088780) (lf 1080956280485314600) (lf 7231889373497756303386) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 7527046288075924013086) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384967) (lf 1157509776561881108) (lf 14564384967) (lf 14564384967)) (node (lf 3514795) (lf 6567779557548658819084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 90167201529870) (lf 13221798021)) (node (lf 92919941079177) (lf 963880282359513160) (lf 7453367402570055188518) (lf 92919941079177)) (node (lf 1459212463857270853) (lf 9371846803936382615596) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 1157540564364312618) (lf 14967070927) (lf 14967070927))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 7748371182666264117268) (lf 6346382602072256233604)) (node (lf 61026049810447) (lf 9297861653864642740240) (lf 8560235113882099269700) (lf 61026049810447)) (node (lf 129206375243915) (lf 9371873843126332932172) (lf 129206375243915) (lf 129206375243915)) (node (lf 1957999) (lf 891787497707782152) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 900809546141335580) (lf 882798990016725014) (lf 3691192343)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 666609719321985036) (lf 16174948559) (lf 16174948559)) (node (lf 16711884985) (lf 801715507710803976) (lf 16711884985) (lf 16711884985))) (node (node (lf 34636696870935) (lf 963864889196724268) (lf 8781541976481743814682) (lf 34636696870935)) (node (lf 8389107771) (lf 7379535385880762466334) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 141298653020182) (lf 14564384981) (lf 14564384981)) (node (lf 3375385) (lf 7305676342096147333132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4899282953) (lf 3277139) (lf 1044928579017981966) (lf 4899282953)) (node (lf 8560118009301034123400) (lf 1135019267223158860) (lf 1071947978162143270) (lf 8560118009301034123400)) (node (lf 5839118407) (lf 9372080991117006307372) (lf 5839118407) (lf 5839118407)) (node (lf 1827025) (lf 891820489163980868) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072140) (lf 756694357259911184) (lf 765693307761541140) (lf 82209907429036952849072140)) (node (lf 3288719377) (lf 9371729694952907980816) (lf 8781695129655400267858) (lf 3288719377)) (node (lf 100344237589254090412032012) (lf 9372081009808703979598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374702) (lf 693629111150755848) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 32437673631771) (lf 878300893987373086) (lf 1044942872669356054) (lf 32437673631771)) (node (lf 12819292327) (lf 6863008536317934354460) (lf 12819292327) (lf 12819292327)) (node (lf 120410819158163) (lf 88520618311694) (lf 120410819158163) (lf 120410819158163)) (node (lf 2072701) (lf 945830695786921992) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 963865988708352046) (lf 6567806592340562624548) (lf 270365)) (node (lf 16980091037) (lf 9298086841542593069086) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 738678859909857306) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440927) (lf 7453376395475658784780) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900812294115631236) (lf 3228009) (lf 945864778902454286) (lf 900812294115631236)) (node (lf 1417261) (lf 1117010366271782998) (lf 8781541985277836836906) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9372062977818008420398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 945866983227408458) (lf 1908841) (lf 1908841))) (node (node (lf 945853788618653843) (lf 1134996725959720976) (lf 8781596016378737475604) (lf 945853788618653843)) (node (lf 16174686377) (lf 9372080975723843518480) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556295) (lf 88520619204628) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731607728) (lf 7748326140072920563720) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407194820755) (lf 1134996726899245086) (lf 6567779565245240213530) (lf 120407194820755)) (node (lf 12416622761) (lf 8043699236229295472668) (lf 12416622761) (lf 12416622761)) (node (lf 14295916741) (lf 108862456250382) (lf 14295916741) (lf 14295916741)) (node (lf 17114718399) (lf 6124985642184786214924) (lf 17114718399) (lf 17114718399))) (node (node (lf 160532187643941) (lf 963869287243235380) (lf 7748515306650433257508) (lf 160532187643941)) (node (lf 17114325179) (lf 8855211866882985787432) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 88521021685786) (lf 6241869901) (lf 6241869901)) (node (lf 3195179) (lf 945837291111350286) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 891797393312530446) (lf 1335443)) (node (lf 1384489) (lf 963872585778118714) (lf 7748398214159633039398) (lf 1384489)) (node (lf 1515681) (lf 9372080988917983051816) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157540564095877158) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3539315) (lf 1044916484389912596) (lf 95118293049483)) (node (lf 792728653582860428) (lf 8043465042451602014224) (lf 7748542335944778924082) (lf 792728653582860428)) (node (lf 8560262142083443769480) (lf 9150512912042392404040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 1116982327987077144) (lf 90167201529878) (lf 117108525670533)) (node (lf 33538661720085) (lf 9298275989428408090648) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465229) (lf 1157536164036034568) (lf 5436465229) (lf 5436465229)) (node (lf 16644751542) (lf 8781397851398063046664) (lf 16644751542) (lf 16644751542))) (node (node (lf 86322065875085) (lf 1144021519011135528) (lf 765696606296424474) (lf 86322065875085)) (node (lf 105015911211163) (lf 6641611579735509680158) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917878962176198) (lf 909815645347594260) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244301) (lf 7748371178268217606156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319497) (lf 3162443) (lf 882796790993436686) (lf 319497)) (node (lf 101716168335497) (lf 1080973874818842696) (lf 8781532975879558823974) (lf 101716168335497)) (node (lf 117111747322053) (lf 8855355984270085161004) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 141298653560874) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 6272640663966070390804) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 7379409277394614468624) (lf 909835983628353606) (lf 131403519221927)) (node (lf 8634058124478159274122) (lf 9298140910026889052236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438094895) (lf 666607513118081032) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13745439023113) (lf 963859940924637212) (lf 93465736462358) (lf 13745439023113)) (node (lf 1499191) (lf 9371702679952213475356) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 725164211797442572) (lf 14027432081) (lf 14027432081)) (node (lf 16980467931) (lf 8560172030501967134728) (lf 16980467931) (lf 16980467931))) (node (node (lf 52231030431771) (lf 1135001675037114412) (lf 8560235090792355086362) (lf 52231030431771)) (node (lf 4094009373) (lf 7896044219945569435678) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 108862456250390) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 8781415867995595816972) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 891810587452260366) (lf 40134926082057)) (node (lf 163830319906859) (lf 981897979403911246) (lf 7748434245155675324458) (lf 163830319906859)) (node (lf 117661167575234) (lf 7600977388355065577518) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810641) (lf 1044942876494856260) (lf 1810641) (lf 1810641))) (node (node (lf 114908697043081) (lf 819744752043212816) (lf 7453286327881157722132) (lf 114908697043081)) (node (lf 7583703085) (lf 8043618164838932889616) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 9298276023513268551766) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946281) (lf 882780298318888968) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1270064574955225115) (lf 900809546275553310) (lf 945864778902454294) (lf 1270064574955225115)) (node (lf 3825655849) (lf 7527109337371195686940) (lf 3825655849) (lf 3825655849)) (node (lf 981901281160872082) (lf 141297579147278) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14020102025498287898684) (lf 666609712007069708) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319069) (lf 1135002774548742190) (lf 7748398213060121411620) (lf 1319069)) (node (lf 4228341807) (lf 8855419026968287068190) (lf 4228341807) (lf 4228341807)) (node (lf 14832853195) (lf 1157518573057687578) (lf 14832853195) (lf 14832853195)) (node (lf 3178789) (lf 8781541968785162420236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3244397) (lf 111057922768910) (lf 11476770955)) (node (lf 59927477723179) (lf 1117012565295038554) (lf 8781559999676346351658) (lf 59927477723179)) (node (lf 128106595147973) (lf 9372026952319524274228) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 141300801044554) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801155093) (lf 756694357796782104) (lf 801725399422943254) (lf 46732801155093)) (node (lf 3691421747) (lf 8043483061248158040088) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 630578723279699976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 24830951474) (lf 6125057697579801018376) (lf 24830951474) (lf 24830951474))) (node (node (lf 8043618172539944263826) (lf 810740302842593320) (lf 7748371185964799000602) (lf 8043618172539944263826)) (node (lf 16711622825) (lf 9298113862040845713436) (lf 16711622825) (lf 16711622825)) (node (lf 14564368533) (lf 115454224113678) (lf 14564368533) (lf 14564368533)) (node (lf 1056889) (lf 7453151215494289850380) (lf 1056889) (lf 1056889))) (node (node (lf 99517145063557) (lf 1135006073083625524) (lf 7748524313849688014884) (lf 99517145063557)) (node (lf 12819226783) (lf 7379535391378320605224) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1157516374705487908) (lf 8389369941) (lf 8389369941)) (node (lf 3326251) (lf 90162369576974) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 10000343173) (lf 3547567) (lf 747687700647411726) (lf 10000343173)) (node (lf 57727112241189) (lf 1135009371618508858) (lf 7231925408891845099558) (lf 57727112241189)) (node (lf 2105505) (lf 9297942734051098345516) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1071947978161569825) (lf 6376087583) (lf 6376087583))) (node (node (lf 95117487743109) (lf 3424633) (lf 6125012668180596998164) (lf 95117487743109)) (node (lf 1433647) (lf 6641530507245635469328) (lf 945853785531105330) (lf 1433647)) (node (lf 1486237360290627659) (lf 9298239987019668127816) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930637) (lf 630578721870413832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822122132367603810436) (lf 878288799225069596) (lf 882796790993436694) (lf 7822122132367603810436)) (node (lf 103915996995749) (lf 6420178592157042720796) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 1044923633363648520) (lf 5436448841) (lf 5436448841)) (node (lf 1693423836756508728) (lf 7748398197666958622728) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 103914386137229) (lf 837764099630121004) (lf 7748434236359582302234) (lf 103914386137229)) (node (lf 12550824107) (lf 8855220868584682405918) (lf 12550824107) (lf 12550824107)) (node (lf 8120901719) (lf 141297177165844) (lf 8120901719) (lf 8120901719)) (node (lf 3408145) (lf 6567788564747913576460) (lf 3408145) (lf 3408145)))) (node (node (node (lf 581647) (lf 3293515) (lf 1044926379994693646) (lf 581647)) (node (lf 128104984289445) (lf 1144024269602144328) (lf 891803992932794406) (lf 128104984289445)) (node (lf 7822338331541218279556) (lf 9371873825534146887724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 1157540564901183538) (lf 17114587295) (lf 17114587295))) (node (node (lf 5301739535) (lf 3441023) (lf 7748380189865518874644) (lf 5301739535)) (node (lf 855780697969082534) (lf 6420241635954756255760) (lf 1044943972449714246) (lf 855780697969082534)) (node (lf 59928551710789) (lf 9298276018015710412876) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 6272559592575707807752) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84628054252200188107210760) (lf 1116982328255512604) (lf 909824986230177814) (lf 84628054252200188107210760)) (node (lf 30239992635415) (lf 9297933718055750565916) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855378520966094717072) (lf 1157518572118163468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114685627) (lf 7748524298456525225992) (lf 17114685627) (lf 17114685627))) (node (node (lf 86441664369572614550798350) (lf 819750800632234030) (lf 6272640672762163413028) (lf 86441664369572614550798350)) (node (lf 12685107373) (lf 9297996769550045495326) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 115459526115350) (lf 14564270233) (lf 14564270233)) (node (lf 3375389) (lf 7748434228663000907788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370117) (lf 3375457) (lf 97863783038990) (lf 110511187370117)) (node (lf 96218878664843) (lf 963886879429279828) (lf 7453367404769078444074) (lf 96218878664843)) (node (lf 48933166964805) (lf 8855364992568851546158) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105561) (lf 1157536168196784198) (lf 2105561) (lf 2105561))) (node (node (lf 936845490254913672) (lf 918823943845543952) (lf 7453367392674450538516) (lf 936845490254913672)) (node (lf 11879702701) (lf 8043699229632225706000) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 9372026973210245202010) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695729) (lf 1044909887320145928) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 102815008792731) (lf 927848736225869854) (lf 945866977925742614) (lf 102815008792731)) (node (lf 3825639449) (lf 9150422815860589019164) (lf 3825639449) (lf 3825639449)) (node (lf 46734814781461) (lf 91268122460174) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 765688905285615628) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 900818892459933748) (lf 7305712384087305895972) (lf 1368227)) (node (lf 4228309023) (lf 9150666011339979096094) (lf 4228309023) (lf 4228309023)) (node (lf 14967070875) (lf 891801247240732698) (lf 14967070875) (lf 14967070875)) (node (lf 3309861) (lf 8781596011980690964492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624500363) (lf 3244399) (lf 1071972167417741326) (lf 13624500363)) (node (lf 59926403915789) (lf 1144046257687216240) (lf 8781695107665167712298) (lf 59926403915789)) (node (lf 128107668906183) (lf 8043735281518988918842) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 115459526328402) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1243039680132513813) (lf 878297595049787416) (lf 945840589646282774) (lf 1243039680132513813)) (node (lf 102816619602099) (lf 7600770210677578252312) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967755) (lf 88519813021704) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980287669) (lf 7305649318299359805448) (lf 16980287669) (lf 16980287669))) (node (node (lf 1286173) (lf 900812295390167080) (lf 6567788572444494970906) (lf 1286173)) (node (lf 33539064487979) (lf 9298140883638609985564) (lf 33539064487979) (lf 33539064487979)) (node (lf 8117540287063797563540) (lf 127554154201102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105593) (lf 882782497342144524) (lf 2105593) (lf 2105593))) (node (node (lf 774711505958748292) (lf 918834390481076278) (lf 7748542328248197529636) (lf 774711505958748292)) (node (lf 499769) (lf 7527172394363048755240) (lf 499769) (lf 499769)) (node (lf 8389369885) (lf 141298250907684) (lf 8389369885) (lf 8389369885)) (node (lf 3359023) (lf 107756703105038) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 11074117765) (lf 3260741) (lf 891802890870751246) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 927851485340483656) (lf 8560090982201348735014) (lf 89464347826477860678582280)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1157532867782803498) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293049477) (lf 3539321) (lf 6272631656766815633428) (lf 95118293049477)) (node (lf 25841409253391) (lf 7600761199080276983824) (lf 891820485607211076) (lf 25841409253391)) (node (lf 120410416455883) (lf 9372081006510169096264) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 747672307484442632) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7822230220957885309060) (lf 810737553593761820) (lf 1044926379994693654) (lf 7822230220957885309060)) (node (lf 12148170901) (lf 7822131141761518780444) (lf 12148170901) (lf 12148170901)) (node (lf 5436416017) (lf 1071945231127920648) (lf 5436416017) (lf 5436416017)) (node (lf 2040041) (lf 7305712368694143107080) (lf 2040041) (lf 2040041))) (node (node (lf 8117414157133615939724) (lf 918841537910636588) (lf 7453376403172240179226) (lf 8117414157133615939724)) (node (lf 1548349) (lf 6862999530218191224862) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 91270269943830) (lf 5973385241) (lf 5973385241)) (node (lf 3522833) (lf 747674511205515276) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3359055) (lf 882798990016725006) (lf 1122313)) (node (lf 6789194545579406164104) (lf 981896879892283468) (lf 8560235097389424853030) (lf 6789194545579406164104)) (node (lf 1630279) (lf 9371927868729675431980) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 141299190431794) (lf 729121) (lf 729121))) (node (node (lf 43433863667727) (lf 734170311808974864) (lf 7231889370199221420052) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 7822194185559232315408) (lf 945866979670638666) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 9150666037728258162766) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 7748299118475156291592) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972878685320454292) (lf 774708756708950046) (lf 1071954575231434774) (lf 972878685320454292)) (node (lf 12416639143) (lf 9371729701549977747484) (lf 12416639143) (lf 12416639143)) (node (lf 6107603027) (lf 1157540562351046668) (lf 6107603027) (lf 6107603027)) (node (lf 139654890078394) (lf 7748542312855034740744) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 999903581619609754) (lf 918829992434565166) (lf 7453232293481722200100) (lf 999903581619609754)) (node (lf 12685058205) (lf 9150503881753393463326) (lf 12685058205) (lf 12685058205)) (node (lf 51133398212635) (lf 10805411862) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 945863679390810126) (lf 110512261177481)) (node (lf 8633913991695816810658) (lf 1144030864524427348) (lf 8781532978078582079530) (lf 8633913991695816810658)) (node (lf 57729796874309) (lf 9150666020136072118318) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445732885817342951584) (lf 141300532609094) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14161191059) (lf 981874338628845584) (lf 891794097328144404) (lf 14161191059)) (node (lf 11879686313) (lf 8855419019271705673744) (lf 11879686313) (lf 11879686313)) (node (lf 990906280989769868) (lf 9372081028500401651824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111225898279995991730552880) (lf 6567734519353361776648) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102814874558603) (lf 981891931754414110) (lf 1044950569250865174) (lf 102814874558603)) (node (lf 8120639513) (lf 9150485866255372320796) (lf 8120639513) (lf 8120639513)) (node (lf 12544200349672429617172) (lf 97865192325134) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14093889002892771967038) (lf 945832893064790028) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 29140078370853) (lf 927840490224205876) (lf 801730900873592868) (lf 29140078370853)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 14698504347) (lf 945844442769276954) (lf 14698504347) (lf 14698504347)) (node (lf 3424553) (lf 747678904554258446) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 693635708220522516) (lf 42333143965709)) (node (lf 97318390292645) (lf 1144052854756982908) (lf 7748515314347014651954) (lf 97318390292645)) (node (lf 114912455598217) (lf 9371927876426256826426) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 141302814310504) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516339626131) (lf 878304192119652376) (lf 747687700647411734) (lf 99516339626131)) (node (lf 837769598330101922) (lf 9371720692151699734552) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 131406606491847) (lf 801715503818350600) (lf 131406606491847) (lf 131406606491847)) (node (lf 16644735156) (lf 8781388844198808289288) (lf 16644735156) (lf 16644735156))) (node (node (lf 33537051025421) (lf 927833893154439208) (lf 7748380193164053757978) (lf 33537051025421)) (node (lf 11584834534455804051482) (lf 9372080982320913285148) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232641372183) (lf 130849265950734) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 1116992774085738550) (lf 945846088949710884) (lf 30239724216359)) (node (lf 1564849) (lf 9371846801737359360040) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 801731996492808225) (lf 14832853149) (lf 14832853149)) (node (lf 3359031) (lf 127550328324110) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1054208840b03e2199c334866b191630049e78ad903964f4c14881ed03d631b41d693d503422dac9a9824702862c1496880eb1b361b3c6cb535386b200fc0308b050b4a03ac09c831126a61ea29eac7770ee632e41ac877519760eb43bc8cb50cd630043348c8b149603a418887fb0f021ea49ea803f00c22c142d28138a7ab199c32d8657092215d421e52d18d1e4b429e9c7730eee32e43bc8cb503e219a4645866b18024f3c56c8a490eea32ec3288417081630cc34c8d4300fa2dac0d093d18656008c0fd53cf8cb6105c20a805f01b107c60f88773274231b43bb87790ca2105c205832b03422dac3418773274231b40f8877519761de465a865b082e10540f581ef047a30cc06c93c115b14f363bc877704521a0a9d0c7770eea4e820f8c40b082a1dcc3bc8cb50eea32ec73f869918660a446a08a4b14921ddc328841718c238ec37d81f1065606846ca8b6b02f2379403986ed1cea4f2e0718012a79310a49cd81e4a78f1ee445487a8910b1e1444253c5882a102c9e281f1002a0a529e2c65b082e105400993c303d6019c04580d4a7871054205829500de0a329e0c17704ce1a6403e80b11a85342e6858d0708b234629dfc71d08d220a644d888710514ef6413889911054eee013801b04911f8e3c487e2a773195c20b8411027d4ede0518012a76b1ddc3ba86f8a767067c03a8012a763024c00953af85aa148406553ad85aa148437053ab875a1d429d4c3b30bee1c743a893a7912a4e9645488a6a7474e7c21653a1860e1bea9cfc823273b1f640f4539b8fae208642a8820a7331e243d853978eee1dcc38653958eee1dd49c9c32b0df54e462ba86f8a71f17dc0c6538da65622529c5c42f0df14e267178d4304d637da9c3c651082e102c0d080db033d4e160398012860b076c1cc8304a707196c32b8021002a1242975c42125d54db63b986330cbd2cde9b2936c96632cc41d383a3166d2cc659883b116b14e061fc871b26b2203a228c41d08a14dfe2018649037d4df60af815b00254dee03680aa860b038418248498c8221242af53798ed617949bac64126ea1d729bbc6410ebe4dd64598856a6e70efc0e780ff02ba0672966c40d07fa4b329b8c0bd01762bca0b8c2d7052105be0b8800902dd34ee36086649a7334e469d84188dd71de43754b018bf217ec21e4af795ee02e4580536f901a0fe25ddc6cf0d652e4e5dd80bd01762e4a5ddcbbb0172312a9b6c20d047d4dae20d843aa6d31d749aad35507f14d9e0f58248a6cb07540eb823ea6c71074009430383b60c0a9b0c06d014d2c463b5876f16214d7e3c48862a6bb081c1a4535b8e364d663c188969c3b19043dc88a910b1061670e818490bf073c30480a5033d212642c883d915221223fac78710be1902264c5f30d3a09f426487f510c220f29abc3f90ebe4d5640588b3916a22ca9a9c8a90ff54d463c088950e314d3e2ce855e86830e341a082fea69b074499d865708314d2e44c87fca6931a4c332413d83a204f270ec7bf07f21e1c4094e1b9c3a386c20c53479bf637f420c534587c20e729a1c4210ace153a9a0c1db063a0bfa99fc5b32675362e18d81149b1336246c58418a5ef126497b8250a67b076c18e8300828307442db8140a67707440a048459066211299cc3b3265915f620f8695095d15ee2be857b0c8120962b5854e8ef720943bd883109314cde3b08710a663076c3499330a66b1d843654803916a200a999c0e501ba429a998c39704c94cbe3458664898f1254263475f8ed61d7a996c76d0bee0fe40c6880d265722a43dc53298ee21b7c993c3f9110a221c40853258eda1dc4350532391522202990c06f0506029a426c8b510994c7e43f883f916a20fa98ec1db060922863f2886b914221aa98dd2f709354c6619581faa5c71de43ba8773198e1aac6604bf585424b8a5f9c4150816009c010829497df1de43bb8bf517de19a45f947ef85f61bea3bfc77f0fdd4c5e15b86c6a5f74bdc12952db8046004a419c89110651fa63ba877325b64bec39e477d8fd207943be87d28fb31dfc3ec52fb8ca2192497d85e1083e4b6c98b87750ee6102c201873f0cca076c1ce5317a5b6194432492fb0bc2107c0ec8664a62b09b4989c1e926231f3c3f2530f8226040c009484790f2211a986c2a1049d4bee96d81fd0eea1dcc39f92fb072e4c2e3bb87730822100c984c3490e194c1e011811ca60b05e407b53038ace1be23e7c8a10f9d4c063bb87750822102c37d92fd06594bfe19686fa8f1b22843c652fd8eee1dd42b586f88ff321e43fc4c618eee1dd418e86fa982f1de43ba8c61182d4bee2058403073a076c2108664a5f34bbc21452f78fda20de42a8836a5eb12dc24d52e38552356a96dc7750ee61a4496d92e30e814bce25b92f1893610b4977c82f1033228440c52ed8eee1dcc2c5870aa5d7159c21e52e38ca2192497185e0a5d3151c37c52e78a861be2972c42f09b14b8e3bb87730e16162c9694c618ef21dd434d869d18c1305e60b869718294b6e34987770ee64b6c38652e184ee12f40bc8088a5bf12dc21652dd8eee1dd437d52db8eea1ddc2058403073a4b6617b86faa5af22443f452d58b1e1c2a66ac69b0d3a3352969c039007a36c23edc8a30fb54b463bc877305661b1a967c3450e194b360eb81d9056d4b2e28e82d30cda1b7a964c44b090d) (ReplayFast.packedGroup 6 0x1ddc3ba877311062ffc34b8ce1193e2c4c607866903612ffe32d865709221ddc3b98e7f1ca634742318c9d0cd62ffa636c7770eea041c08286fc98671ddc3ba86fb08af044437c41b38eea1dcc3248403082e07045ef877719c21da432d8657090e35e47288e5b1b7a327c0d984571783190438e935910b52dae34d8c46960b1dd43b9877919be196c20b84150816036414a8ae7188e020434d8d4281f31de43b980f89497116c72d48838ef21ddc344877319ba2c346068c990cde06c60278d1881f31a5c34e8c40812b1de43ba8773196a32ec5248a4b03620254441869918664f0c0098c6d01d22c143f8807b01f2199c3bb877319721dd465d87690c92105c20180db037a2f040e2810116d617dc1d9818d0f721e0444a871682031ddc3ba810101fe1bf2645c7790eee196c32b84890d0131d62ba93b498db02540d887730ef232d43ba8cbb11061a6461993c31496292400980f9081610543f887770cb6195c328841718da038407286f9033a15dc05484390906035a636c1b10eea102c3bb841125fd2c160d887730ef232d43ba8cbb11061a6461993c3012a292c524877719721044205835f06b22c146369397002603ec17c832c9803104420585750659220e0d88df7012a03e43b98a4b0eee1dd444186fb0df20c1c2a98c01041e079c7298c55890610e20f3c42d2736079a600c0f903e31ddc0f84ad98ef21ddc1198682910703e433387790ee632d432d8415082e035c56c82d50ed2148437088830f06225c3bb8cb90822102c201934d160a16941af871c8fe302540d88773149629243ba8cbb0ef232d43288417082a102c14a8c330d324e246008ad927821fc45b54c01882a196c20b80d4812b03e40d887730eea32ec3bc8cb50eee194420b841508160254600829518661a646a18d1d002e06845b5807d15b2014402986889803025407c86670eee1dcc65c877519761de465a87690cae105c208807b002a007468e8ce302861a645828c330b4a0d7c04b871d15b2227c16a85210196030e3c4879e812b03e433387770ee632e43ba8cbb0ef232d43b48657082e104401f80c3003a050c58285a506be300456c8097012a30cc5b58699275130063bb87731972105c208803f0cae030c00e8143160a0d7c2d281c901f2199c3ba8cbb0ef232d416a8521180230cc04f8b6b0766102c20a81b1051a03e43338773149629243bb8cb90ed21c74332889704b2096c3c18c5518ea203c1e783f898031da434c86e126b6220a061c03f082a06c43b9877519761de465a865b082e102c14a80d918662b6434c8d43018635f20f8c7790d0503e60d887770ee632e43bc8cb5082a102c0f8829519da300433580f92706005404b8c8b1a32013456c40f98ee603e40d881f12786292c524801281f31ddc3b98cb90ef232d46768c010cd633ac169835d081610540d881f1052a01ec3ba8cbb0c92105c20180032646366c07480db1bca36f40de8bc1034e4ce45b5809901f22b640318b05271f012468c4d9b8eee1dcc65c8779196a33b4600866b1c7606c46fa8411081636541968d9aa6471ddc3b98cb90ef232d46768c010cd6192420b840301c24e3a676c1b103e210543b9877719721de465a8649082e1044201824919da322c3349323271f37946de81bd17824e160d28d78a64706c43bb877319721de465a81f1082a10441248ced191619a46fa840b052a00549e18a4b1492004c06d80e11b2a0cb471d8d9b861a31b2676c40b082a06c414a877300f600fc3bb8cb90ef232d43b4805f00c22b6458281cb05aa148406585a506be329e6cd879883e306c43b98a4b14921ddc65c877519761de465a8651082e1054208840b18661a6473f86690cd6322c6008249007e017c02c8ad927822dac0f893890fe34e1c9c2819e83e31de43b98cb515b214843ba8cbb18661a6467683b1059e1da403d80cb0f2e1e04453874a836306c43bb87790d061ddc3b98cb90ef232d40d88c010cd6318471d8a4b1492196c32486650d221a2c7368e810dda39d49768e5b0a02139c65341b183e201ec0ee87730eee32e43ba8cbb0ef232d43b481b11916147433487f118661fee0f592dc8fe30b3c34c83b104fa1b8499187f0836307c403d81dd0ee61dd465d8779196a1fec01f805f15b2072c16a852101961e5c3c087f1036231b40f58c330d320ec413e41b18ee61fec0308b0500be06c456c4cb18cb6105c20a80d701611fee3b9865b082e10543fd80d715b11fee0f8801f0ca2105c20580c10ff607ac05880ab00da0cac0ce47fb8ee6072c0f8807b03ba1ddc65c87751976195c20b841118da0eb41ac81b1160a050c07483110ffa1e0c3dd87fb271e2daa3fdc7770eea041c37e41b18eee1dcc65c83590eea32ec1d68779196a0b540e581f1003e1da43288417081616940d880e901d62dac0ce806d0ff61e044538cb126a70fe44078d9b8f06225c38c4cb18ee61dd465d87691b362f040ac8cb10bd21d326cdc773149629241e8937d18e91fee3bb877319720d643ba8cbb075a1de465a82d50396292c5248769101a0fe49be801318ea05541e88bc083631ddc3b98cb90b4a0d643ba8cbb075a1de465a852105aa072c0f8807b03ba1da4324841708060c443fd87810f2e1ea440680c7026a0fe40d881c1178107c60ee87770ee632e43ba8cbb0ef232d432b8651082e)) (q (ReplayFast.packedGroup 6 0x1de466f83b30bee071c04b877719ba1da432d8417082a16743a688a7115622bc3c087830f0e1ea442c884b0f7e19042af935b097e1fc424f8cc30a2a14445718c9901b24f3c02e803f181a2c341ae8138a7370bf49cb530381ca004a967c0770025353e32d8651082a102c03980750522310626f80f9012913262648781114e1dd43b9877919be220e1d985f70ed21d32406c359062113263ba87730ef2337c1d981c7012e1ddc66e87690cb6195c20b84150f5222544068c6f11062c342d2835f026e04d401f80ed01b2332457180490096303464c8d4f03ba07ac620807d09924f0c24844c9859a108c21780950a3613226a7c769082a10449e1824891071dcc3bc880d18de1ddc3ba8657082e104409f810b0df120363d487730ef21ddc66e880d161a220c2ce8cc9193a025c3bc877314ee29e432b8417082204fc08481b1199b15d46a78012993b195c20b841101fa04fa441c7730ef21ddc66e8359112a203e3b48718901b0d640e385a501d604d204bc7750eee1bec66680970fc31ddc3b992ce812f1de43bb880f0d06025a360c8870fc1025e3609303101e025c3b9877914ee07dc14187730ef2333453b8a79082a100c10486650d160af2360c80f11061dcc3bc8097199a1ddc66e880d161a0d7c2d2807b14ee1dd466f8a790cb6195c32884150822102c2018491090e00fc031820927360cb40fb82830116026415e801316f617dc1d98c9d01da33242bb86650a8a1b042284c9d839232729cdc7730eee1de466e880d161a16940e4876901d24e6a441c097101a01a4441480f901e03a43b987790eee33744068b0d06be16940e4877519be1da419581b126061c6444a878118662dec2fb93a8a6071ddc3ba8c010df1203e3b987790822102c19681eb1882203c9cb4da18eee1dd4981480f8eea1dcc3bc8cdf07624f545ed8ccd0eee33744068b0d06be16940e48769101d318e0368012901f081c63183db05864d4a3d5c8990f55025e208840b003e007496e832d0ee61ddc3bc8cdd101a2c3400f835f0b4a1da420a80150822368412486670e3a225c3c1880f25ba4e5c66687730eee1de466e880d161a0d7c0e4877519be1da417b82071902318c1d383cf07f20b1c1618ae3012e31026d0c015101a1de43bb8da0a7ab192420b840303814f4e00e80db0025372e40783f899c7105c67141558ca2105c2058155033933366668d878822100c63093d2999b1dcc3bc8ccd1b0e29e453b8dcb00264f5496e841108160cb417c9396a7ab104420180dd27a70d249cb4dcb8ef220343bb84150822007c00a823f1b43220c34193829b0f01b43f48d58999b36843b98779101a2c3453b8a790cb6195c3248417082a104420181c117b604940d28ccd272e0d246c38dcb0026007c00a8021047e035c4418ae3091202ec2258cc29b9701bc0368dcf27a6372a6c3c7790ee6194420b840b05f203740708c6f033a361c0758b7a9b43368401a8d4aa7a71de43b9841508060a7c15b8c62994f329c06553c38cce1c6a9e0c1c90272032c3d588990f314ece1538e188fff22d43ff480d882a10442058403269a00543bc877314ee29e44068013082e104432b813f0eea1ddc07e80fb0df9203620b84110cae04fc07487730ef2192420181c117b620346368b7a901b0714036806f007e01ec3ba87730ef2337c3bb8cdd0ed2105420584030bee0ecc9ad87b90f021f7440693c118824ecc606835d05960fe41ed83d118c64e5c64082b7268a07f417b821d03be31ba9d9c7730ef2018402d8c9915c60b349d953c18eea1dcc3bc8cdf0bee071403d935b0f721e043cb806f007e105420584030116024c57180950a36032c16382d118c6303415b822705194ece3bc87730a3e071c3cb86570822032c01f804b26762c326a7c7790ee6196c3288417082a102c26d84a500ea128c66b80d5033e4dfc6618ae316f62f6c05d81491a9d4ea632d86510f724d6c03d84e2a7370d7c38c8139272722749c7c8610f5d4d9e16486e09a1f11742738d0ea6b70ecc0c64d0b81be1532525ca4b1a16392c22e8e50a6731bb473a5323882a10449b352d58cd64e3a6fbcced10ad366e328841708164ecc08b479b8f0a1e6a6bcc78910a521fe43f8ced916a1f0a64ec139278e06320d8d3b5012a1de43ba87730ad606c453c8a8119721a5c58241b1997231d40d88017012a1ddc3ba8ced01f24e5464e81030df5341e1138cb499db15ac5824ceb83ae0c7c06e83450601338e036937e993b105420593c3051a07640094bff8822100c1a44b6b8eee1dcc32b864925a92c1673c86ed1c7d07860458012836302540d88c8b160a292c32b865b0912078464587770eea10542088c9d17fd292e685846314952c160d88c8b0cae196c24480951a0e392c728845d1ca607863bc87750ee6327c34b8c98836306c43bc87770d061a04229841d03c2341c0168dac81f31de43ba877301f22dac66f41e1882210549b2820f012a1ddc3ba87730cb6105c37d86f918660c1c19585530226040c00993c3196203645828df71a860784041808115512c1620a840b052a03e45824cb98eee1dd418f86fa83c307849cd842a8363025420a84110816100c9a681b097ff196c32b84910ef21ddc3b98bff1cfe337464c866f181932d60ea81f883631ddc3ba8415082206c464ed393049106c632d86570922) (ReplayFast.packedGroup 6 0x22043f980cb275a09f401f86670cd607741248b2e899306c407480970eee1dcc3b4865b0ca2071c2fb83b3031a10cc3dd86990f061364622884b084615d49a78c388943096c20e80f904b20074074807b0eea1dcc3b480130202037c06e84a1188e2ce41d981c70bee06343df8787115e1d32250cb050eea1dcc2018649082e06f404b869917be12843768de11b7206946ba44a18eea1dcc2018649082e06f404b869917be374c6d481a51ac110ce2fb935b0dc21d4212dc1d703b64c2a12cc0e9012e1dd43b98769028a01b40c793d314fe24ec4d881c70d321bf207cc7770eea03e40d89391101d040e0ed84110816075419692dc81f3194432d82590816105c0d085db01f210749cb810304b6203c2198bff03ae19943bb87730e161dd437c842f181a128426f44338eee1dd40ed80e10df210cc00940f9882e104432b813f081619440d087730cb6105404a80f91b2e37046a184c9110629e406c8d1d025e2a4253cc41d003611c421c488381f239e46cb87730cae19442bb8e530aae2dc40418c388bb7096412d81030c92105c20180e31b42203c04a80f91a86394c25c8e6f0bb607040b6480f8cb6194427142598816105412c82908fe31bb46dc47899b1a1bb46c9474983920d7c2d2813527261c7237ec5f707661d440c486e1915e128e43087be84b31fc4630930b0fe2076420e87770eea1bec33281eb04b2082212dc4a3083a196c328840b0806096c37e839d03b6199434884de84b71074205840303621b843f88c6104b60e72370c097012a1464328840b082e067c3bb87750ee61da407c880f1a862df45bf8b39099217cc3a482cf1552229c3c088810dc219ac3348b2f279e2d8237ec1d90cb6194426f859d8d2a199212dc1d904b61992253c4a716f22d6c0a68b2a894f1bf45dc814918fd128e25187750ee61a4c39f44a5883a1992251c4a30ca2102c20b819f020610743bb87750ee6196c32484150e7e198c34886f90bc2137c14885430a8e1674227801300a60362251c7750ee61d0212bc42f09c5042e3c487cc8207194420584170206067c32d84150806035412b888300ee167425284a3094e042c15e8a790ca2102c20b819f012e1dd43b98ac716fe1a6459c4ac7882e4dfc32d841501aa025c3ba8773158e1a645738c69198e01f405e8d24958f025c3b98c3718322e3461f86ad029237b253cc41508060af432d841701aa1dcc7178d431afa3a141538ac7167e01f460c459d812a03e42ce48838cb6105420b80d50ca2102c0cf877309be02540d880f9101e350c2648aa8901f37a46a181791b2d1d2e3ba877316fe1da43a5480da64e1b8212bc4150816095c6c382948ff711c403346fd8296051c5ea42578dfa095c00582090ff61fc620a840b05291bf620584150521042e3bc87730d89040e32d8651082e10542058d4f00ea01cc06a81030342042c04a859d8ee610542058d430522132455480831585132603f80811671042e32880750cb6137a081c65b0ca2137c0d840978216025c3b9877902062dec9c3840b0ca2105c0d08a770eea29e43bb84c90b3a333437e459d8ee61de40818b7b0816025c328841703421324636810b270e29dc53c865b0222366c26f44c98eee1dd4086810f0df9042e3b98779082e025c328840b02062dec0d881a08207025c3b987790cb6105c20a84110816100c264810b01b24d345718b0d0206025403f8cf1025e06c469441038cb6025c081865109bd042e08180970cb6194408584df0fe1042e0e387750ee61de466f85f70766220c085818b012e196c20b841500fe0354571410b8f721e0444a87730ef200fc2ce8cc902162c343bb8cdd0b4a0d7c40747fd9bba12f4698410b9106040c3ba87730ef2337c1d985f7038e025c3bb8cdd0ed2196c32b8651082e1054208840b027e042c0748c6f03121eec3df87830f0e1ff4457880d0ea2077414a8c409107040c3bc87730cae194432484170822100c0a281bd17b6052466b85e119862c3497e813e8b3b040c3ba87730ef2337c1d985f70eee33743b486570ca2192420b8411080616749a88145037a2f6c0a48cd70bc214e43a688ab0f06212c2ae80e901da220a9a8c7730eee1de466e859d0eea337c08183b30bee071c04b865b0cae194420b841126a22c3409f80e903121eec3c1884b0abe108c26d81b0a6a316740e3835f01da04e49e381888f17005c00941038ee61de4081878b0bbe335a606c6570c9211342c7478b8ef21dcc3c586490806105c30b81c117b51e2e081814509261dd43b9877919be0ecc2fb87690b96213c3c588a50e99220e09f8b0c82071dd43b981030d221cf2084c7b70f16213c2e541038eea1dcc3bc8cdf076617dc0e38657082e10440818cc3161a04fc07481890f7e1e1c457888282071dcc3bc84030c92132420b81bd17b606a40818cc902122c340768c0c82131de43b981031992100c32484c9082e06f45ed81a90cae104409f80e91819040e3b98779082e195c2088cc3161a04fc3b9877919862c340848103094a06c2081c1030ee61de453b8a790025330e3b987790eea337c3bb8cdd0ed216941af8c81876617dc66141038ee61de420186490992105c0de8bdb028e32040d4877519be0ecc2fb877719ba1da49cd85d901ce03a46068cc9020603f46378b0d06b21694661c74d26a2229a606c7750ee6))) (q (q (ReplayFast.packedGroup 6 0x6c62a4119823e000c08c45db86ca08822cec5a90c5a149432f457b8cf219ec0334547838a143c05f84c78c8237dc0dc44658b36109423244a1838e0e940a5818888d306d42e48d790f9911562cc8125026907e601181f884fb071c1d7807d0319096e21080df104908862d6813e83e30a7499441bd8ef21ddc2378680836700740c3c06f0025060e1ae822082ab169429082d5039619a402580cb08d21e7c07cc8171059015e444805590c21e72029c2d50a42031a028c1550cce061c3ba87730eee33843bc8769082e194420580f900a2060c02981a116fe0154589835f0b4a1c7444b88990f32015c9e7868280af071c01f80970eea1dcc20a840b15ce018c16a8521047a06ca02ac1872771014e0c387750ee6105c32b84110af601ec07c803f02aa199c3ba87730eee338404b876903920d7c2d2871d112e22643cc8053275e2b9a029c77701f205540c1877900be1a0a028c0f9007e055433381870eea1dcc3bb8ce114fe2a0404b87790ed2105c328840b0006005496e81a116fe071c0298c9f0d1214742d0805500a22c4c573835f05aa1c7444b88990f32032c03e93c5188d014e3ba87730816061c3288417002a06845bf81c7003200fc0aa86670eee338404b8769082a015c0298b1315ce0d7c2d282d50a421c7444b88990f3206ce065807d052a311a07cc1830cb6195c0d980f9091210c49da40f9836610440c38155082a102c07c81f1003e4b7419687e1047d06ce0c187750ee61ddc67084170822061c32b814316260d7c0aa86670ed2169438e88971132216c0e48a7f1502025c328840b036603e423781b10896331c28986f90aee150c2a28cd90026184c0368641033a17ac5bf41b38306195c32d8649091236842c781b18eee1dcc38541838eee05543bc868082ab061c3ba87730eee338404b84170cae10440aa8143162606c43ba87730eee338420b8411030e195c0aa8143162616941af840b0ca2060c0d0807b033a01b453f8a81012e1da432d8491091e4e0c211801302ba336438c86f90e162254217844b115232ec663883b0a32179c26341558816061c3288417030606840ce806d028a1dd43b9877719c229fc54080970ed2195c3248411007e0054009937d01c605540ae8c8317be336409f83d1038a185c589835f0b4a1c6437c88930aee22d421187c304b606d464f812508e212820c1c7730eea061c3bb8ce1012e105c32d8657082209f40c1814309222c4c0d8cc9f0cd216720c1c27d0ee61dd45bf81c70eee338404b87690cb6195c01f85db06be16940c186690cd6327c607848700be03e4573807b05aa148465341838eea1dcc3bb8ce10bb616941af803f04fa2dfc0e3818714fe2a043b484170c92100c6ca81b10e3a03b444e8ccb10c21ebc09b8183002a06cc00980e30a8e06f46f28cd902922f7a0d9c7750ee6338c0368bdf270a37920c1c7750ee61ddc67085db06be2dfc0e3818704fa39446ca865b0cae03e46a084871cb6060c64f84550365176e3ba8773030e105c32b84110af704fc58941b18eea1dcc32b86510aee06c4665427d8ee61dd40c3877719c2025c3b4842304fa327c28e86690b4215ec01f84691056218444e87148af7025c3ba87730eee33843348d95082e195c20881431a3215ec589427d8ee61dd49d08c7116fe061c3bb8ce1012e105c32d8657082209f40a1848f162603e401084c919624c8c607866b0b3b365468c857b825e36f2264c7770eea4e2a13ec7750ee61ddc670827d06ba0d7c6078061162509f601f87750ee61ddc67080970ed209f458985a5099219ac607805f15ce1c6404b852105aa1dd43b9877719c216940e38897113a226443087990f5e032c09c807f01da32ec2178cca89931dd43b9877719c209f458985a508e200fc6d081c7030e025c3b486570c92365473a871d01da225c44e8ccb11322184217885b0f5e32ec09b85190bea15ec250c58f19a109f601f81c70eea1dcc3bb8ce1012e1da402e806115ce303c16a85210cd61c5c44b86f9113210bc3cc8cbb00fe032a12dc51d0cd216849df425980da4f2a0d8cd951ca2155c73a418784fa1dd43b98a7f1972132400b93192602096c33387750ee62a0413e81b118ea203c12c807b01d229fc3bb86510c921284619807119c602345bf85e117be2b9c0c38cd884b71dd43b9827d18ea32e412d877719c2025c32d8657090e327c3348e3b276a15ac99c44c984fa096c3ba87731502196c32b84c9091e327c5258575004a10ea264c27d04b61dd43bb9391191509f613e81b10cb619449da857509c509f63ba877314fe2a0420a840b04fa4e542ce828c89431bec98786f884fb1dcc3ba81b1014a2dfc049801d14fe2a049e987750ee629fc540827d0025061e04b852105aa072c3ba87730ed2196c32485eb0292061c6ee87bf0f72218445488890f2e1b7c06386a709d6141c663427d99721dd43b984170ca2192420180df0bc206f466c8bdf029237843768dd284b706c407c801d00f61dd43b9825b094201bc0388091011a09f4623874b2632176c2648e2b04da37d23a5c1b10ef21ddc32d86510d0211bc26c45db9cfe13263ba87730eee33840d880970cb6194420a84110cd619a46078c9f049211c426c427d812e1ddc3b98769082a10442648b7d16722aa416783b10d32072c290874b114e22b43c087850f2e) (ReplayFast.packedGroup 6 0xe2c1c981cd1881342e29686e69a0f149c3734ce18d16304a66fc6cf0ce933760b681cf0326197a66cc7931045335e228844f09ca114c669d2f9093133463bf824e999b11ac2264ccb88de1132664c2a7049d331e00d936a8893139c2244cc589321ab43514cc383b61992660d359116d201e3e58806997f11bc2274cbba622093a658d2ef093132be96b824e995b09b40f44ca78656300a652c20f03ed32866018227064e082410583e90831327e01382270ff602740fb4c938e8e1a92648c3850605322e1c58c8a991f1a2c3a287430ece1d5420c43238646089465a4c8b8726106244ac89519074e943a64c818446082263fc01f18eb135c21e4c71896e10a262dc26d18b531be18f8b04980b30142264c6d85ce1baa634c4b70aae10b262dc21b03c931662bc84e508a1223e12881e906ea223a62bc7910fd9315622684530851312e106820b052e083c3be824e988f1d4c3a14c458fae1fb46194c4186d2106261fc02b1dad30e640e88650d4930ce0f28c29849e083c14b8208982b01b4010841b0025304e20d8664981f1a2c606c41d115109a636b82690d45151e1ed854698130c745824c07804e10f2602c4e509312c161cc8af781c20c0a45ac02703f522a60ea8664914701b406d818f02e522662388064912312f424c488f860e0c0a234c1c508d106160e38184911b0f4c9bc47858a3e1e12443c76d190110ce0e3843290f3071c99646fd838e1bf2437d37115ed1e1e2cf87868e3b1dc438e47498ede1d22232c51708c91fee00d87fa88ab072422a46898eda1a22430c76f275521563b8936690a301b49e9481786c64d7238dc76f0e35062e0e3818a8313071c0c4418d838e06323aec76b0eb91d663b587588eb71dac3ad40c58396031238cc76f0e31032e0e580ca818f072c06346db8ee21b6a36cc7710db104e60e48138826b072409a4137839204da3a6c76d0e991d3e3b6874e8dbb1dc436e47c1902e1f02404c86110a11f2e43087ca8f4b20243d2479390121e4a3dac8550f691e8e42a87a28f2321543c84841910e21023f9c8870fe5217644c885c9097226442548279132209a400c899100120164548804909f22d442747b390f21eca3d0c8790f412196448886e8f1f22443c7486391462192377c88f0ddd217644686ee8c83218c320485b90ba190242cc85b0c81215e42c86409027215c32043f990260fe2408c81107f106d60e281b4836f07140db40c9839603220dcc1c50371043e3488b04813f027c087478383a61e0a38ac4210e2908860e882208877009c21d41f983aa07e238bc3b70e2d014e0e58052894317ac2504c038032341a5ffc4211a152c0620d8b008683076c1a04bfb803e4c825fcc7c325c503660e980d881a7074c06940d783a6035a0cec1cf033910e620d843881ab074c06a419b839e066a0cfc1cf033d12ae20f84aa838307340e0425f83b2097a12ec1d904b91ba63bc86e88dcf1de437346e58ef21b9221bc41b086d10f620d843c8a9b10842a6454b8842152a5efc771259510d620d8434889f1074227444d883a11322a7c4210a9d154621085508953107c25444af883e12ba0a1c1d1028504fe0e8813e8413075c10444ad883e12b2105c1d7041508360eb820c83ef07540fb41f383aa07ca0fac1d503e907ee0ea81fa8603076c18042ff83b60bfa0ddc1cd037506fe0e681be84c70764131426583b20992130c1d904c112360e9848c823f106c08f45db83a2176a5bdc5ff26e5217e1e1885e8afb01dc2be4b71882e38823efc8990fbd20561fc864126be2052405c3f906fe200c4054b5b90160fe2285c3f9102e2052282c2a9054e482a15fc50b0c8e141215dc2bb07fe0afa20bcb6b082e2dc49e687e126012b8e2a9842a95b32b6464547f7916a1fda20bcb7b0ef21dd43b984170cb619242018bdf1cb62dac349873d0bba17646ec85011b6207046b48ae3034a2d6c5e24beb804a004a5efc03b006e352a573c69315cd2dfe32b86490b1d2df63ba87730e7d2c163ba877316092dee9688b71a5a6356401b8e0896c3105c32d841501ae005406a4b5b9cca1b3c72f48978ef2225c5ad866f0cd632325adc7790eee32fc3368c8e967f1de43bb8beb18b219ac62b48978ef21ddc44b4b058bbe1cf256ec77715b92b8e5828ae31cc92b7656e8c090cd22fea597c7790eea2c4e62b869918b52c36586829f055238ca586d3b31bf92c1627584ed1cad2b9e3ba8773072e1cfa571c4e91ce121de448887695bb1de43bb8c9319a619bc6034ad1998a31643558cbe958f09ac1284a91807a4d1a540c5770df1229e3bb877525cd225e6018c050cd22fe2444c0351c15220e60a86a9182520ee3b98c370cb6124c32884df0ef230a461a8c130d56203a415c459085120966a282711d09203e6a284bd1d091f3698d82508f871abc35680968f7f02ec05e8b948f7332bc656869918591ec604a87790eea32843548c290d3232923d7cce30ef21dd462b8bc5198202e456e808d0116328434e8c348f3f312c64886ab19191e765c98ad08f0f071c076835b027103e607c87b08f0b012c166807d2781043e08783c303411e0e17080d48f031acc24c8751906e21ea246c53505d2035a245c48b0caa12323a5c52b0bf6197a36fc7710dbd1c7616486dc8343073c0d0471784aa05c238ac0e50aa11a261d9874e823f)) (q (ReplayFast.packedGroup 6 0x2af405e8c10912f4bb473e46d78d9e139c64646d59afa040c33387790eea196c32b86510daa2dac6d084d9090e1b5c34d869d192d1b5e3bc8775190a1a6464446d58cce196c32b86d5102e121a36ac1030ef21ddc3ba86d50dae326c5718c968daf1dcc3bb81030e16225c36b8ae30d2e2b5464346d78ef2196c32886d709b2392c25b8c848dab040c20b88970ef2196c324841508161b545718c21051a2d7c35384e70a0232325afc779145e28b43328ad5190a4c6425b868b1ca92b8e08184170eee1dd437d8415081619ac5718c2526be2ff2571c7770eea1bec20b841508161a5c56a8c1f26be2fda56ac7770ee6196c32884d90e161b5e6d08b7e8dab1de43bb8775082a102c64a8c2319361b5436b82910d2e01ec64380a5013a2d7c56a85f707661d34456879b006e031a44bce57007636d2103c7770ee61c2c3ba86570c92163c6d086f915c63932081c7790ee6196c3248d0302061a2c28186c48207340c20b810308a61de43bb87730cb6195c3288649082a100c2808d3b15a20ae4385870d1afa081c36788970b1e30dc2738da109b2392c25b8cb2986f340c32487730eee1c2c32b8417082a100c081865b0a0234ec56882b90e1a163c2298207112e199c61b8e57086a15a468785db003601a269dcd031cca00dc6c14d0398ba340a60cc283003e07da5f4ce330cce1ddc20a84110816100c3768e430fc2318415c828d1bf209041368c1917d1340e229865b0c92141c2264c5d883a4d243458c5d197b075c3324be7a5da2f9a64fc3df0eb931763bc8773082a100c345931697df320c42b4b07805a340a525c41d2691040e2298103089a1de43b9865b0c92292c2838add8d161b1a525c4530cce19a43378c9f02061074226865b0c9234ec28348a7a712229c6f882711a65229e13682771a6d040e08185bb0cce114c3bb87750ee6195c32487410e1a1c2c37d82f70b1e4c2c6d092fd2602292c2ed8db8902f36845b541038ee61ddc385870d02061dd440b8b6b0fc2229c96c8740914f114c2a185dd086a1fa49ad84591c11205e5f787730eee1c2c386881725fa176a40bc65b0206192433386690cde327c5f784210cca1a2c28087730eee1c2c38680970b42114c3bc8403114e2b745838cbd102e0d7c30f8c5d0e320f7444988b30eb936e600c822700d1344e00c930e97df1dcc3bb870b02062dfa5f3c7750ee61944324840b17dd040e33486670cde327c22987770eea1dcc20e866502064d24345870d25da389473486ed1c6a1bec3f08be68207040c976841d082a104420584032692389c6d386ed1c361f8401c9346993f1de420a841103aa075c120898682071ddc3ba86f908a6040c3b987770e1a107432d86490822100c65c834903ae1994226868b0a0d2fbe2f093450e81040e3b987770e1615e4386841d0cde19a422987750df6040c332868b0cae194497685770aa6196c5f387e11802113498c84e509be127464f8835108e15046dc8bed805a344a5f3c24b0cce1de420a84110816100c1a482b918c20bdc146824117de2f9c1268bec9afb397c01b8d7ca69307649a444358cb619449b584350042137a9afc1eb05194d7620a841127754d6e3f48e02a5f74bec24c530f844e07da548ca9116e1396e72d84150822102c201803b1b7515163bb87750cae194437d86f9261e15142bb53518852334640c87e496fb334424c410f8816100c5be810f073938de9cf84289c1f38dc3f08e0ea69f4bb42f04b3f89d62cfa99cc987131a1aac4b6533393a21aa44e5532d8efa09425b0c41d0cb6105406a8b6118c5314628993a510ad2b4662887790eee1dcc568532780e60e6c1324c67841a1de43bb84150822090459b847b0d012fd620a84110816100c5fa8c67268d3866459875e99fb00c467e4c67854e0a846ac48838ef21dcc4414c5f844e0822628c7c30ef21ddc3b98c5f0d52319a61bce6d1cae11647264c358d52314260cc217041e082470c4883986a220c60c4c358f861de43b98c350d5630da991c8af0e9d4c860cd819f077e046a98dc0dd06360c0a98cc02708714be61e18290a5cf0b7437352e385760af416c820a9acb358c6b2865ea5bb00bc01c8ecea5a31774071854e998b331412752cb89ce12626ddcdbd1b7610627d8c79310713a1606e90b69cff1d3443bd3a526dd1ace43b883325ae13ac15386b3049d39c625b842d0936154c2dd854e9ca308f423d8d9303ee11341718d069c770f941ce4e218aa6152a705c5dd01c61542652c267194937f61ce87449bc30ed41ce42598842096269fc3bd05ae106269ecd3f1a7a10626efcde11bbe10626eccdd9049d37de37b87429beb14b43754de9897a12dc7d84de5897a12dc7cc4c91862e32426eec2e30dcd376613381f69ba7149c2264db184520822638c46318e1366e419849a8f0714bc3c14d9784e2021a6cac7310e01364e11e847b0d0936362298579089d334666888388d67126434d86b29b0f039498e487d8efe21f26bcd33323b5331e2418cc681630a5c12940ad816200040564d699ad202a26bac0e506053586002800f26d610f42a7854d0b5235826b4c3c3051935862e9874a9a9f159c9b54d1d8c2e11a22b2c0df0aca153a602c4531809346610b8e94988317342e9865e8727159c2a6800308790c9619286fe871701b406d818f003a228c0b68117023a) (q (ReplayFast.packedGroup 6 0x4b545f146d580a2044c00d8021040e2fe425e802d19e1044e028841725da044a2a2c0510daa1514089c7770eea195c32886f90df6044c2bb45458eee1dd4208840b004a009c97f4101837a4d72028d3d50eee1dd40808051112e03fc2a2815d25d2057a2a2c051082e10743bb87750ee6003c3dc870b0df21bec2a28c01272a1ddc3ba86f90df630043b9841108061c341a484170cae04fc3f08b070dda2fb23f0c4711b711ee63bb87750ee6194432480e10bc21fbc3a041b38bc21d041ce82fd0e19057e20b841d0eea1dcc20584030e822c24981839c82bb038c2ee816c80a3105c005800900a2057c0ae8b61112e06cc62e841508160a445fc865b0c92100c28382bd0f7234946c1888304e2356a3dcc65b0ca2137c5fc8207104a20ea0d9c41508160a4432d865109be2fe420b82070c92100c25e8d2518ba141c15e883b0366203a0aec651082e1dd43b9864902ba4d3c3a0415d912e0bdc3f484150816002c20b841d08060e74332873b02ba1f8415c415d882a102c1488bf90cb6194426f87b908060e741758375082e081c0ae85c725da383a0aec65b0ca2137c5fc82071b9e37b43fe8d3104e2057497b4b2f84e24bda44bca4b082d057e17b815e8f872c545c4814b17090bde62e841682bf01bc036841705ee057c44b42f78fd219243ba87730ca2102c20185390bc21d041ce87e1165d057e20b865b0c92141c2288415080601bc15e806d0eee1dd43b9840b0fd21be437d815f0f861d041ce8c6105ee319a3e1c6510c9205862a185e082bf105420182bd0cb6192428382070ef21ddc34182091c2635645fa8b3e82031944324840b0202057c0b0819d25fa17820d9c7c3182e05720afc0090eea1dcc328840b08061d040af819d036632e41ce415d8ef21f0c61a4101882e10743ba877302ba1d04584810100252c263ba877302b7198c39e41018ca2102c0ad810082bb105c20e86510c92102c584801302ba067406f85e096131dd43b9840b080607640ed86630e7e058c1ce41018202067221acb87157a059e05d80b916f90596331873d02d21cfa0aac6930736098a07fc417083a1ddc3b984110806004c0ed81d72611025e3ba8773012d02460aa818880a3192420180510382024204bc16702ca1d02028c65b0ca22fe404a84d909be008403d809700a21a6420b841d0ee6195c20a84110816100c9a6813f08e203a421a8c9d020e03fc578c3b30bee1eee0aa818c81ff24ec9d88b388123196c3288bf9012a137c03d80510ee6024407f87bb15862bc23ddc0330f752aa659c809d15511eee07f80910f752bfe0c580530f7b1e6c3de47bb8b4a0d7c32d865117f2025426f807b012e2bfc04e87bb00a62c243cc47bb8b4a0d7c32d865117f2025426f807b00a21dcc55483b30bee062c3dd8b09a6b21c6257fc65b0ca22fe404a84df00f6025c02886990ee62ce4561c3b30bee062c0aac4a3115e1d3207fc65b0ca22fe404a84d90846137c03d809700a21a643bb87750ee6029404d8aff158605549c58c268123196c3288bf9012a136426f802100f6025c0288699082e10743b9876908160514584819d0122217c04d89b1171a2bfc5618013038a06940d3835f05aa014c07f805518360eb41fc4b09828a19440288417040e1dcc32492ed0bc2308c2e38b7916120d7c2d288869847105c32d865117f2025426c81bd012e39d462e86cf1cf92fe620b92ed1cf237043768e3f0fc200e470a409596be02523dcc7790eea1ee46168c3d0d2e30ea3dcc2670ef21dd466a87b891371c6c36f888511352b6601381f69113154c9da4817802a096236ad2ed082f4b4c36a8e5b102e081c70487770ef21a0c20184110816105420b9347111208f467e48899c2a1de43bb868108a61a0c1078415082237bc11f826d0906308c7014817902e2b62103c88917f21b5473687790eee1a049e68df308a61a0c1078e6f082e389413681e50fae20841034bf997f21f844444bf99c6a1bb45fc4c858d264c9a444c8891ad931f663e814716ed06ce20b841d03b21944205819f03660672615ce1f0822102c20a84031b1238bc3bc87750cae194471385770aae30ac61bccab0d3232a23dcc7790eea1ee2618c86b105d309620a84110816100c61284bd1a7212dc612ce530972350a611c4b72791220e32d8649082a100c28382bd110530863bb8775196e1a646184c1f9a66086c6784c11a6b221625fec7f5113a1c625fcd2ed1cd12fde036818f015d2f9e25880ae96ff15e40d84b71803a063c06d811c96d721943514b5f812e1a5c0284b2f80663562586c07704c52b8e9db829495ab01dc1324a9180964f023d8c4b1093220bc4358a910d9e1ec43514a918cb6194426c841508060af4324850715222cbc1538e2b037a00dc5b84a918cb6194426c84b1082a100c15e86490a0e10442058883051a2b545be8e2b037a4f345484ad5961a0a9c9e68e2a8f63196c3248507082a100c15e883b0cce1b542268ad50eee1dd432887b1271613623d8c41508060af432d86490a0e2cbc1338ae31c661ec434e8bf895c7196c586841508060af41068267054e09b46fc8c6118be2f9c06b937a9077196c328841508160a4426f883b165e2b8c6a282a71a6d2b8e25e82710f6238ca56ac65b0cae10542059383052220ec453802700321242412c41508160a442758e33104a) (ReplayFast.packedGroup 6 0x1c32633c46308b23422632c3850e7d31862948c0098bb0d9c1b0820a808b1e8c41080f5008a10aa0b0c5f90c4a0582149c47b08990a3e14784070525314e03480630b5214cc0894c4f85aa148436f4c438a3617b442c4c418836107c61ec60709b130ee1af87188c6f18dc0e04c37806a00ac7834c35841a082c180931d07c60b641b38319020130b62d785a7089d30ae321864f0a0d0a26143828902012fa620e844b17d24c64300843a984f113422885a909211fbe16e87ef16c21132612c7a51045308e29386e49843089c00c8db1196a344c60fc20b07d20d840284c1b86ca082a60cc491089d106620c8c1909d613b49434c19a52613a49464c1787e618dc0df41ef83de0822605c26304ca0a0413f8b798562040220cd059209e139c828426185060984131841916f1300616d80d497f30a0c2714bf58b6a16c421d4825804e01dc34a8b8503f607dc13183b510492fce36286cb17db0b743754be982be18b421d85a702252f9634a8b0d0afa2f8e226845115cf18945734be18d9e1a8a5ebc4b908512de600f828318322de40fd83b517ad2f7625c8cb10859209634a882504c20f8c5ebc2d902012efe30481a0971318140d04b8583f60d9c0fb4b7f803208e465a4b798506007c60c836703f52d8629886e896bf4a2422d9280967f18040894b3983ee0ef465a4b0f8452082a586c07709551386291850689bb138432784dc961719fc1244b098bb21542583c23304112b9e2d4818695cb0e241314a8184122a041324ad5899e11b40894ad180ee1a5456a8209150309841f088a786c6203a44bc3eb111318c40e0488387ca070241dc6350c6e1b2a412c6951619203e16f83b702011ff60e981d10032089c03147f18046073c0e880dd1b151fbe29386bd05ba1ba23f4c5310dc91f8631881ba8f73169c3d8c62d02251ebe3b0870a8f1317642564779896e12623bbc3c3033918fe31d863d0c7e0f4c73f4775879a0d349b74769a74a1d3a3a5c5f701061a740c586e10e9d197e1ac87188cb70b3c36e465783aa4b6a328c0410109192617480d88b3b0c6417f45498b7204fa2a2c6b70dcd132699786e68863007408a441980de09841f18262882f17fc302854e882b17ec300854e882302bc05482e101ad08c6118833f041501460288d3e881701446b0438b80a20e2a201c05119410bde0288c8e840f014466e41bd80a231020d8c0511915061e028874a82bf01442ce411380a2197a080c41900a30404028810f883e4d22081c7d903c9040608080510d22043a080c0510d22107c66140ff82922d6204ac675194a1a8a045c2270415014620b808b012a4bb402840958cb6194426f802109b1014604587770eea195c3288051004200745404051882e107420a840b00a24d241484051811604045fc8417083a03fc02882712692229c01380231855014620b841d26922fe43bc8c2f012a014420b820718ba371436a8da681ff022c0808bf9012a105c1038779112e34dc08180ff18ba3512081c403082a10442058d3d0ef21dd432b8651114e009c0118d391a5215dc2ab8c3682032fe420b82070ef21dd425e8c25037a29e45f98027020222246a08c1f0206044c34e869b1815044e5f0843117c903fe36a8c2e812f07640c3408b811601445fc820701fe225c17b8dc50226025c2a28d4a8227014444b82f71b8a2fe420b8207082a100c25e84b71a5a36b40de84c91a960af46de84eb0d9e1eba04bc051112e0bdc6e28da7040e196c32484150806352c28382bd09d60a9c627408b80a2025c0458da901c61fc204bc0e10117057c0d8405197f2105c20e82070ef21ddc3ba87690cae1054208840b00a2044c5af84b309762dfc3dc8ccf19b629ec9a4869b18860a44146801f012e2f740e2808b01fe057c12c885101c204fc2a4877302621e22045c0510f721ddc3ba809717ba105c20e9349082a102c5fc81130ef2336c34d8c4305223174201808b0f620af45728d830172319204bc417083a1dd43bb80510f724d2420a840b17f2044c3bc8cdb0d36310c148828d003e192420181bf19c6025c07f47b9840e2fe408984b70962105c62e87b914f21ec472a47b9882e01440898bf918ba195c208933b0a921ee43d88d208f7307243bb80510ef2044c5fc8697040e12ec2598b5f0ed204cc9ea8bd70ee7188c1ef93748a931de43bb877516161a5c58741b387be1d7a089c65b0ca2044c26c8da10f6201445fc8417083a06cc17b8e7d26922fa20d9c7b1082e196c328811309b206f462e8e8082bf105c20e87770eea1dcc32886490816100c9a481b3001215240af47b18d4e014420b841d0cb6192420a84030a0e2b449a482bc8a8b13ac3d8411380a21ddc20b865b0c92317408985071945044e5fc80950f720f7410380510ef21ddc6598775196e1a640898897082e31742a286d5087e1924201861f0a261d7c45c884109e602fc0e08bbe8f7301443bb8897082e105462e8403057a314a36ac6a90d562df22a2c7790eee32cc04a8415080638cc36786ab1c56314c9e682b88227105c089844d0993196c32485448227196c3288113099213622a2c2f70a0d044e0288bf90ef21ddc20a840b1966308444b828c80a3105c32d86570ca2105420880510a8a044c0de802517e6008400d8027020204fc26f80d90daa1ee457388a68f731de457e8abd185e))))) (q (q (q (ReplayFast.packedGroup 6 0x30749e0804917e207ac9a4828c82fb284450981cd1762073c1ef8893094d014e0d6852105aa20541fc817d030201549c78053034a04d20d6c2d5035e06b40d483f900aa4e3c6a1431187ea060c0e88b03039e074c56781cd176218ec188835b06a20d5c5f88c7318d634f43828c79094e148431181d11606073c5a981cd1762070c37a86f318ee31f42f8859f17dd0fd60c18a11142607345d881cf0ed61db4253889318f90c460c1863d0c760c440e88b03039e2d4c0e98acf039a2ec40e183f926de4e3c9d2863917e201243c383f518ed18e60c1863d0c760c440e98acf1a7a18e42908c788c7b07345d881cf07be0f5c253870518e518ee0e7818316a607345d883ab076631ac3798c7c8c73074458181cf16a607345d881c307f24dbc9c793a507ea31dc2f8859f01da20540d4813487eb1bc46448c7c8623074c56782d105aa2fc469e8c788307074c0e681c315de0c440a383a51562060c31e863b0b3e168c2d28bc9177a2f441fa86390d82142c16882d517022d145e746c1839a0d5c37a8ba08c73073445886f116b90fd60e681cf079a0f4c5d28705094d060e0e68311028e074c55883a515de070c0e783f517020124168835b0c72129c3d58bcf0ee214843df83cd174a1c145e8866b03061e64065418386b60b4402481cd039e1024209807b00fa05e43e18139052a1eb40ee86c103051efe1ad82d100920fe459a805516591eae0e981cd1562070c32e84130dce1ae44998bc3172a14543df83cf19ca34ea31ccaef06b6074c0e6814715620b4402483a503861974209876b07a62cd428583f902f222f402a80cb0c7214843af8bcf0d4e1b9a1fac1cd0622051c0e98ab115de070c0e78b0b0f560fd41a8835f06ae2e945e88ba11a7a2f3c2908705094e1c1c5e6861b0eba22ec3fa86f315f11eae1888147039a25744af81cf0f560f341e98ba5094e224c5e981cd0e0a221c5e84b6d8d261d0a499c65d08261aec37347ab8622051c0e981cd1562197420987ab058e0b545ca8bcf0a8a1b9c35d87448f570c440a381cd12662e8457781d31562070c58583a51b961eac28588b116da1bdc0208bc89267070c188814716160e946e587ab15de03ac4998138808303b4020813896db0c441d28147039a2be45aec74d17a52d1632e84130cfa1baa596c17901952c2e0e687710ede2f3c69e8bd092670c440e6814715de074c0208ab08fff1a44332431195de103c0e981cd0386073c20981d116462a941e887ff16ee24cc37986f1168a04645b683a106ae03bc2cf8ce7166a2cb469e8b7305aa372c3d5934b02720c4401f804b03ba2c2c5ae4b3580920b4464781389267073c3ff8b77126624c444981cf03a62a94209865d0ffe2ddc5778b7506be169459a86eb16e60b543b781cd16460f440e18745094e1a4c34586231a7e0de49b44d3f9c6238a43678e2c966b073c5ba876f0812073459183d103a62a944998931038619742098667265e1c6c373889f16e60b5428583a307422cd45a288930e8a1a4c9af868291271ca433247ff839a073c59183d115de0e9c3ff8b7506be16944494bb58a16227c59ec5a51875224e3b681cf03a62a940e681c30cba2ed4333871b1126227c459850b059a0b1c16a8b35167a2dcc6ee86bb0d4e1d6c2534bb58eda073c0e98aa50386197420986eb1a822dca3ffc7470ffe1d025a5c68b0e851ffe1d3876d0e8e07340e78b2307a2074c5528aef0386197420987051696048c1a887610e861b9c3498b731b4a0b541be8b5b0ffe0ce25abc1c317f92bd60e981cd155a0b545d94aeb839a073c5da814916ad03fe0e681cf01fd06ae0e681cf03a22bac0a48af4834f0ecc1af85a505aa34fc06193990a1606ac0d38d4380a605e409a4d4185aa4d4a69fc89f0e312be60a385f717a52bbe0e681cf03a22be40a38aee97831dbc1af85a5178134f632e84130cf61baa69dc0c91a731e6c40840ff81fe2eda69bc64b0cba01dc2834d3383a6073c2048413051a0a540378021015131966ed8d2f097a379a07ec0fd027d0abe1a281d70d160abc18080110cc90abe1a2868b0ec231943868305266e075c1b58d371a661cf41c686250cca107c21085e1041a194c15781009a6f1d841a286f30e1934ce1a2870d05fe1bcc39f4c65870a31941e082fe9a63037c001877b8466082c034868706ca1522224c4e726d610f422984b10ef61122696c0f1085934a62fd8c468eef17fc3bb4d2587060c0c00482629a4309ac0f24c199a06306268ac6250b1d33ee6908d15042e33ea690c21504363842687c5ff033d342631881be961b1a54586456d8ada15c40894d03889e14942284cfda6260942678c3bd0659338e2568523095d1f4643187d099bb11c42274cdb8aa60472328c1d9051e2672079c65101e531d60108c74914f0f840fd88a719691ee629184150aa21ee42a7443b883610ea403c26b260a07a43d087d4862b0cf418a82fe87030f441c08807036d33562378684999f074c0e784090cba194c20984d9015a32cc1464cb9800602a265bc27703c932ce0e981cf003e02a2654c345041932963b086c499470c7465a4ca18b16114264ec71f0df5326e4198496992f0c743804c958cb2192c32e86531aca155c6b84c8f8f56372a646c3b30e99322e679802d1a9132262fb874c8f331c6c9ac8798990f1c7c34347378e6e) (ReplayFast.packedGroup 6 0x1ac08c8cf91b0a01346968a9c82ff043c32e865309b203fe20d934880a701040e681cf02de05fc02980ff083e1ca42048de7039a104c44988a92692371c1468dcd04da24fa07fc05302fe07340e7816f0082197407f8dcd03b206ac0c188928357376c6f381d3039e12c463284b7015a2fec6998dd481ff1d8407f41839882254a07fc24b0e52379c0e981cf0cba060c07f826704da09c46e38d2f1152310405641839bb6379c0e981cf0812104c2588c65096e02b46ea828d03aa304a07fcdeb04ae376a029c0ff03060e9402981cd039e05bc0208de7169637ac3a186910d26376c6e681ab035a1a5c12bcd4d036713ac1538b7c835b192c0e981cd081219742098bd3156a2e2c2f5829100f62bfc2758507178d06ae0e6841308021a6412682bd1735069e1af85a52701060e0bf876101fe07345d885eb1296074c556894d02fe014c0e7816f0082379c32e86531bd6199434886930e52376c6e68bb707661a5c34c8ba925ee137c275807b15fd05fe0298041039a073c0b781af0e8a37ac349817f17721aac0d38b9082ff07340e7816f0082379c02981af1bd61b3c6f187450d261d0407f84130802060c0bf82bd1b9a07342048413173a0a841268dc9171a36c4146417f8bd6379c6f586cf0da61b4467481cd038607441e986150d56069c579817f171e1bcc5e08b98834f104c20082bc830737ac0e6841308022f5435582bd1729014e0d38053039a06ac3458183039a1ae44ab8955265d06ae0d3805301fe01040e681cf02de192c32e84130dce2f140d587470e861a4428341ab9bce37ac0e681d30cba104c3738ab30eae073c358887510d61a7c35084b100fe099c0568d2e834f014c0e6864b0cba104c0d787450dce1a442838bc480a701040e681cf02de1974209840100a6069c0d787450dce37ac3498bdb0d5e0af45cb41a78cba104c0d386e7126635340e981cd035602f446188c5265d06ae4a18941265d069e0e68bd90e5207340c1c96312c21992029c041039a073c0b7874700a637ac3a186910356376a07fc1cd039e19742098915122e03fc2648b2481ff07340e7816f008203fc6f581830e861a446ed81a7035713ac6a641a78c9607340e7865d0a0e2c720c1c1cd039e05bc02081d31526148416a891703a22ba45918b1b122a33a40e1889316560f4c30a817f16321bcc37b8b27163e1694446417f87420d5c178880a81ff1a2c0e781cd122e245433240538e8e2d2a020c041035e1d84020c0ff039e014c020814d03a607340a58a9302fe2c9429082d50ee2074457481c303062ca42f483a70e9a22bc3fa859f0b32169458f8b21164e1bd43818b19094e0d5c31f418381fe073c0298041029a074c0e6814b152605fc592852105aa1dc448b81d115d224540e181830de61bdc5938b1f0cca4d241af85a50bca1ca442c87f5094e4d641e9871b07f2199c1bc8d3e830703fc0e78053008205340e981cd02962a4c0bf8b2505aa1dc40e88ae90386104c2008b1907420d5c0c184a70e8a0f4c349850b117a1d7c35582bd162d060e0e781cd122e245444940ff80a601040a681cf039a052c48b89150c2217142e1861316422c7407f8053039a073c30a8761094d05fe02081cd00a605340a581cf122e24540d3404183a6073432e841302fe2534556894b008214842648bb2808307340bf80530356073c58d804115d616940c185eb038606b425386150fea227461d41ad80a606ac0208aeb0b4a0d7c0c181cd039e05fc58d85eb03862ff402981cd02fe18442e285c30c262ebc5d58761039a252c4a680ff8ffe192c32e85010b16399a020c183039a05fc02981cf035a03fc02086110c2a2ebc38184a6830707340bf894b129a073c3b5876d094e224c5db40ff839a05fc0e78b1b00a606ac2cf85990b462eb45d78ba70e06129c0c18af503661bd438386f1173e2e8c07f83ad01d60d5c1ec8878836707340e98aad039e2c6c32e865300f601fc12b8ba8830719742098182835b07340e98aad0cba104c290851f17662e9c0c1c6790dd5010602981cd039e05fc58d85eb03861fd432088af2732014c0e681cf02fe2c6c2f581ab039a074c55681cf163632345db86f10de62eb45cf8357008105fe02981ab03a607340e181cf03a2052430b8a9b02fe129c3b581ad16aa14840d987450d22060c57586f10de62d445a081190bca167c07788571b1e20f42e3855c8307194c0bf87450d22074c0e7805302922a6c0d68b550a420734253876b0c2e06ac32e835f0b4a0fd431c8669169a0c440e78053029206b40c18b548c73070c735871b0b7e30421fac71303a6073c54d8b550a42070c32e86530cce1a0438d889d0fea0c462f385e5169e4b945a841b382fe1d020d7c68b0e8906b60e780530292249449181a78cba104c264418186be169438d417f839e014c0a4892512461974209817f09922d520bfc76100a605240e7818115d6060c2f48b590e5205fa0c1c053035616941af81d3039e052454d85210ee2185c5ab41818802073c0a481ab081e10242098705168e048c6df8dc30d9e1c7c6dd417f839e2494491866480a7060c5098a110cba104c02984c918f105f631181b282f7225438d405383a2060c581831118f616941af83f51426073c5a981d3159e07345d881c30812104c16a8521034e31f40be805307560ebc0bd817f18d6)) (q (ReplayFast.packedGroup 6 0x24924a9c3b90339250e3278c2b184d24ce2c18c2d0a991ec62578ce30f6124961f1820c922f040419f891692471d8439e4917845e082a470cff51fe60df47f648bd89ce41ba44ac3ef0381224e16d80d6911b160c23b844e910f208c216428580de0a1242bc0e510ad21e63b0870c90eb171c24d4857868a0c02429c23300d1213e27e883d895e2f8c255481188ea1132406c5f90c0212b2404c0df1fb5200e00e811a8f73176436087b9095d1fc62fc81128f8711ec2274395872a2bda25dc32f0e1d0a1614284ba89a7134c08947c185ba0ada3dfc115267e04723dec267015d1eb61d38c828213072c08441a78392069a188c1cb06211eae1f481c08ee707143b9420780da081a1bbc3cd06ed1ea60e48bc08f33072c621477587421dd23c4c46b15a91e1e540820c85ef010417b47858b461e12219c3b3086512ce29184b288d30b542344279859209e2328c1d50ca11d2e1d8874a8eaf2b441064709855a320237ec76d0df9014e29080528b6717dc64640fd8b6603f2122c0250aea4daa121c245081a090a36ac037186d1b4e3458ca48da300745fb454585ae1512360c6910f111a26138824e8c9317dc344455f8d2a157a31bc3f30c6d18fe3fe8c208c7b106c5fa463b8a6a19220aac07302a918e6072854c8a930dc42a4409f8c0a027a2e5c1d527a11726231842a8b87082c106822504462de22afc0770959132620e8cbc89771a4c57244b38a4a10e2253c3ff081a0d22234c521018e015c029440f8b4219a438d43f585ae0ada1d2c2c90dbd0dde1d0834d102109e635686de84af0d7c38d417f8272157c41e87a88187190406180c882671fd4991410985aa1484406406b8b161542029c2d50db9010632e81cf04f2074c0848267015a07340b780411bce01ac6e6826d1b8e007c053807103aa06bc325813306ee073c084827903a607340b780411bce01ac6e6826f00f605fc02981d115b62b3454f8a8d0c2e0f442f5818b0f6e33b409081b4826707340e7816f008209e4084826703a6379c0358dcd04da371c00f80a71a9a02b40388ddb03aa06bc275932f1bd5042613c807b02fe01ac02981cd039e05bc0208de719d2074c0e1840908260744264828d021212c465980711bb6353425984bb096e375412b8aa5151e2b3c1d283d107ea062c56d87b7265618842748ced10ae375c0da8a79026633e212bc041039a073c0b7827900d6102420984c9051a04242588cb300e2376c24a8de7097601ec0bf805303a60fd454f825715990fd6035840908261324146810904f212c46598071001a0754325865d06ef4cbc283425787a2185c1d2818b0f6e200c427837f0dda1722084c06b0812104c264828d04f205fc02081cd039e05bc0e9810915962b5c6598a9d00e2170c6ed41af8cba194c20f841b09b10426264806b0812104c1468109035e1a440bf81d311c222a20d7c109035e01ac0e681cf02de01046e68ddb04ae1d846f541af82fe01040e681cf02de01ac6e681d30cba104c0d7874515c21b9c6f5869107ea2b7a084c4c904f201ac2048413051a01ec0bf81cd039e05bc0208dcd00a604241bb43f58daa376a1bbc1d3039e2a6c6f382510fca21ac1bb83b30d490dde0e981cf153617ac0e88a8b0c2e062c3db884f0b921bb46e887f11b0a03ac18e8ac88213014c30b827900f605fc02081cd039e05bc0358dcd03a607441e88109094e2a0a084c0530c2e132413c806b0812104c146807b02fe01040e681cf02de0ddc6ed86910e8a0fd42f583a50212062a1facddb083e0f4430b81d503a6073c1fa85cb10a6042c0da812502462a8c3848a9887eb074c0e785e911262a9a1bbc06b0812104c264828d02fe01040e681cf02de373420781d30cba194c200849309b2170c1bb83f50bca16f455085671bbd0dde0e981cf06ee0e846e8831d152d0fd62e1805307a2185c13c817f008207340e7816f00d637340e983f508d21724092812310a620245518a99021622ec0db870903661d6455443f580a60f4402083f50f8a2014376837e87eb01040e681cf02de01ac6e683f500a5170e02983d10c2e09e403d8041039a073c0b7806b1b9a17ac1d2818b0f6e33b41fac3f5036d132613c807b02fe01040e681cf02de01ac6e6805303a602b455d8ac1152a12c41e88617094f17ac1d2818b0f6e33b442781b70b960fd60d98deb07031d840d7427982fe01040e681cf02de01ac6e68de703a6102432e8653082634bc148827104f2137c6328abc84f307340e7816f008205fc035841308120a446f38dcd1a5e09c40e98abb15822a541d285eb00a6185c0e88a8709261a442e588530f82062407580ed157237dc55f41ab8f7a032a0bfc1cd039e05bc020805301663532087c23d03ed01ae035805302fe07340e7816f0082043c0d581d304ce02b469783f500fa2d9c30b8b4f1bce09e412583810d261d1405d826304be2d8c3618d3687eb07340e7816f0082043c0d5817f03a623646f38267015a34bc13b835b1b8d01ae0e681cf02de01046f3810f1bb606ac02981d300d6371c5fd8d2f16da1d1c35288710f2220dc24c8087017635321adc69311510c461ad8b3480d701ac5b641ad8e3e1a020c1c71f0d0501ae0bf81cd039e05bc0208de7021e376c0d581d303a21d1c352887110e620843ec80ff1baa4b7c21481e503d2154c229820f060e) (q (ReplayFast.packedGroup 6 0xe419992431cf63d24201c32308050cce25b80030d9e350c2298461089a139424c8ce90f0220c441788350ab6218c43587f90d3e1a8c1d88267049a1d340fd81f711560c1c107935905ea19cc19987189b3712dc93a86cf1a86114c231844d1e2e13943c08039052e317c9074d43800636e25cec0e9028a366a143c287173a399c5d38003007248ec1918403005a3cfa201cd1318be0b5c2014b9d974e038c0199010850f05146d382eb01d2000c6a1844f08a62e741438179098a10a440d881d10c61e3c4328089012a09c43678c0f24dd31260a280e6850f03a417581451a86340c228844f001e00443328da70cce000c2118dbd225636cc7bd837d0d1636b414387e922ba339c0de911b0d9e18cc2a582a105761c4438586f5114e31226decdbd00663d726dec0390846002466780e905d605146a18667001e004433280031b760a1e1918dad1832344c14384029b7700cc8194db98852206c40e886310ca02525d5cdb917562ef425b8cd31a6536e617581451b4e34fe69f8da1896e368269fcd3f1b6b00cc8104dad8ac21c842a58da98e5e1be26d3c011269136860748d9b99a6039a6c6d14f01be42226c5c0e121e5362687980e3229d361637692ac9b07171c9794bc5978a0374070907e9afb445401a8ff48b3b00d490d4383868a245c1c1859c9adb43ec070913c9acb44fc07090fc9ac343d407091369ab743a407091029ab344fc07291629a9744dc07291569a8b43f407191629a87162c0734d41806a411269fd109061a2cac8954d3d9daa037c7574d3b9a76038c072900a9a77404c0709052905320a42334d37a53203748734d338066408a62ac4e518a934be45086a299fb32cc5934cf984da093a5ccc4b9173133a63bc92ef25bd311613584b918fa31123e8c7d119bd339e08981bd0ac6152a66cc4b719a7162c66b4cb3896e31f2656cc5d0659094e1538252972b09dc9708b9503d12dce01c8b72994b13ac95a4c9b896e334a649c2f319f932360199034991300cc80a4c83806641d2640c7d718fb208441b8c05085130a63ec877f185131ee019900e95071b3c5414c798066419a625c033189531de1ff828c98e700cc7f44c6b8066415a632c58d09fe114262cc5df0959245e1568916989700e481c4c438712311a61bc033207930a61368c32892f125c62c8540984b03848284b7584ee2dd248bc2b1122d308692580e123112dd6262817916ea10b260ec039200d3046570842c97fb109c6c685408f5b03743d64bf789d61e025fad0a301ba475a5f8d0c101ba492a56ac819085221ac3e78ad497b32f648c980dd21312f8e01c91b897bf00cc80d4abb8066414254ec03320152a6654c85d50b9e2a723eecabb01cd1eb60198fdc843f1eb43ee821e97b7038484a4bd981b603848664bd584ce324a54cc4af153212b223cc58708f2113a5e9c26d163511de23b8bd18b0e113a5e7cbcf01ca03748714bcfa51e037c8674bcd8b8e4bd25e0d10b01ca440a5bbcb7701ca2f02223c81d103e20cc42384469793037484844478aae171c2a0844709392f165e29086978f3ec424d4bc581b643ba5e1c3e5037d2c96592913296c72d8c07180e521dd2f065bb80df210d2ef688580e321d12ee688e80df21052ede8af80df211d2ece5d980df01b645fa5d9d0b701c6425a5d8c6ed25452ebe36686d2975b4af407191aa975747dc071916c9753457c07190f8974f455c07190f496b306049c981369097212c06f8b58974b422c06f915697472e8c06f80db23512e8e87180e321352e8684080df22152e7e07180db214d212e83f814501c62d622aec84b0ab92e760a282eb01cd2e6e41c849897334c14612842c972f05e45a14b958f221f5a5c8c03b22352e3e85280df23ed2e3601d8ffa971700dc01d8fec956300dc5584b8184e202225bcc27104a12dde89c80dd21192dd666c808896e73a1490e4b6b8fda2d9e178825096c743dc070913896bb09dc9ce4b59a11a036c87b4b57898a09dc0444b55806e3fd25a9c3c304c52d4617186ea911730a469047e397be087c3f1888a969f484c13b8f94969b1f3c0f14b4b806644ca5a3c03b22292d161868b2a96831d1c5434b358bbe12ba596c30d218d2cae1be8b2984da33f2593c26d18892c9607090f096470c346564b21a10203748814b1d86c21c3a045c34501152c6e1be82509633116458bc6ed1e492c2e22c8efc960716d43874aff80763b2a57cc03b22392bde018803b1d992bd6231821b27912bce032806308a6083c9e44a8395061a8a577c03b1fe92bae01690f295932b246384ae999362072572c02d1e6d04f609e806295c32dac40e4adf80622b6e01d8ed495af0b6c0804ad58d4619b40f24ad1868a1c3a567c76117e52b361cb82629597171c6348ac9896e366c40e4ac1951640fa55fd067157b00ec7fe4abb868a312a55cc20f19bd2ad601d8ffe9567407c558c03b1fdd2ab601d8ff6954f2a9c8188aa980723fe2553c03b007a3fc209ec13d027e16dc0334aa58b4e15da551c6430c9a163a54fc217042a3aaa54ec07109a6044c27a84aa95370b8c17480aa953313ec2694a97800611ec0344a95877a0a32549c1cf03a6029a547c345151709b46254a8783d21a94541c8650fa52a061f48050942716342834a1187e21c324b1c3e10201134e26684d292bf08cc105495787c2) (ReplayFast.packedGroup 6 0x207c42384970b7a219440d886301d2369c54b8003238e46e4674802d09ca3bcc226877b08a64774367826919be1a8c34f867104de1d341ae88ab0fbe0872427c08b0f5a45b4070884e8f5b344404586ed0f5a2f7a688c08b0aae360c6da4a978022003c3ff8a9699af1c7c37f41938326104254bca97011600e466b8d111a7f1bb45e24d119a7e31a440e855725ae206c4318011001e1bb433293490d16350c6b286a700060a84674802f049e1394133844d03f607dc229831d041e3b3466f8d109a8743b407091249a7f1bb46b04cd780722a5c0458cd70022003c00186ed0cca339c25b85c7179a00bc4178835103221ac4238bfd0aa62f543458d3da27e12dc00190871d9a1c64688ce512275339e89b80dd2115335e2ab8d83196300d47fd4c8d802231540709349231531569a4924c97ab0c7464b8bd503f531262b9870097b700449a490c2978334ec85680dd23c12a5e54b808b00722ede3768b2097531bb45d480dd17b52ea68b380db21410996349826497431bb46ad4a97952e022c37680391ab52a5e14380390116155c6c19108909f1bb48ec4427a65e47ea045cba9109e109c0458003152e2e845db8bb91b6e2eb25dbc003005a03ec6734ba18006335c5db4a979752213c213808b00062e848fe91c1005a3bec149847b04662a5c10486bd0d092a5e23d823304121a14033853525cd03ee11e847b01f6315454b4ba9909e109c0458bc10d4e2ea401c8d3f176d03ee11e81f901f62a5a5e0c84f0116000c5d48039176e39440178d3c9753213c01c8ba0909f109c0458003001232346888cb11a862ea46db884e9753022c2138c8d19622f040018d111a86108c624800300122ea45de8b9d2239312607484271891350e9638d45240132c66588d11191a109c0458d3f22bd2f061758bc122be0be488e4d119a221a9c64684270116000c658915f179e4472688cc8d084e022c658915f0d4e000c728802f1da932c6646842722153236213808b196234446468d430072000c0048d45109e00cc6b84d45979e490a6a1c009258e39cc4274c8d8072350c0018009084632345ce8bce9a87000c01c8cd69a7f34ec0018e51005e3d2217cc0030452082c17c8cb49a23022c2138d11196134de0168f0a99af00b466b4d338dfe1bec3a985769a631a1c0c184730dcd34463538003007200b466b8e5119cf34445d68f0a99af39cc91f84031e8932c6213808b23fa03a4001803923821dec0168efa8ef711ec3bd4c558a921a1a5e7c229175a07dc32e8ddd0305109e00780110ffe109a5c7c02d1d71109e66c842701162f3c5c74c1f8e3e1c2a602c02d1dd92e761148b9c97df00cc8024bad9b6208a465a8c1f03ed109e1438426974736c411482971bb1109e2138ba2975700b476f4ba3811633640718bad1bb62eaa213c08b084e2e8a028cc5d00a12f8e90f8e3908063c92213c0e5084e2f3e00780110cca000c00484230d262f8c5e78b390452089c2c58dad18312f8e6d98bab22b12f3e01c8dba975711dc2c5871f1a061c2c3b18ce6974703940458bab17462f048ee802d1de611ec6984bab81ca2e8c5f18bc09747369c07280e31a7d2e7610482b316712dde130828315252dce646911c967332d40fb8b390416082462e82d705220fa466782888ef31de425b8c5495331a4454c4b638066447258dcd332215213e346884e90db004400786648f031a4c345926e8ab71a4c9064491896e335a213c4b717390cce01c8b628117022c143c011001e1ffa045c28706662f3c2138d79011634ec69b408b896e000c38c8b77005a434475f808b16e5109e1438333179e037c07290a101ca037c008800f0cca109c34590d2884f1b3c2ad4333850e108c1998491084e12dc008800f00061e044368b1b01b64cbc8d94b1ba69221b499792750656172c1be8cb504ce094410792f70fce1f94272886310d6113435284530e8e19dc38986fa90db4cbc8734781884e21b425b82eb0f02036c6c8884b000600b401c8ebf08062eca3c0c0030f0121b625b82eb000605143c0c0e70e331b3c19585cb196a099c10786a310da21c44318837180a337a213c55b0d9e003c008866501be12dc2c5844f08a2340c22984e50e32152c2a98cb1084d1c662c5932f1b321a866d681bc8ab7162c25b844f08a6350a248c4b7174234cc008800f01be162c997934908a242b484f84e50d9e1e041538fdc86670bac008800317462e3c5d281450666039c607832b0b964b0465a826726921b3c107926916361f9c3f2886310d619cc35087130e8e1bea199c6670022003c00180df1b1e162c332844f1a0636b42488039080642d2143c2870666156c38c485d896e000c18e8ca303f6083c13386a310da21c443188210ce64b7c38985530dfd20c61378bee8ab720c425b855b10ba2eac69dc00f00224cba5d5cd59005a00e47a4808b2485217689c8b9d006634ea2adc4b70d9e350c229844d09ca1264417881910d64b7c351869f0ab60ec43a6885d115520c607280e31b411c661438bc1066634cc25b80e301ca2e748b34333850e0ccc38c928f22ae000c651802d00723cfc113923a8e33039489b80e515750cce8ec80e523ed0a1e5d58287096e369c66982eb096e2e74008800f265e12dc1998d45225a1b3c6a1845308c6113476a84e50f020a5c1508c5f22390cce0018d9b005a)))) (q (q (ReplayFast.packedGroup 6 0xaac376808b19050c6625c826b0f990be642685808557022c3769160843b16c42bb409585c22a52045c28701160254072821d04e72aec89b408b8556003c0088665043a025406f808b0b16113c681845305f209cc9a4803320850be61368b2b061a2dac6c788210d422172155c21d012a037c071808b0022426c42793491046462c3ec8b22843b12dc6698095812a087424b8ab8840309b40f28201049d025610e809504eb00e401a8ffc812b022c04a8497043a09d4155803300224d2482242aba27236dc88e912d068a3ff4106802b07063b5213accb310e21de43bf87d9096e09b467e86a303ca4c940f48251049e0b241aa837b06f208043778e0d0a1509ce9a4912a843b09cc01c8273006a025424b821d1ff509ce0089349012a125c10e800f0022199413a855b18aa0d14105820d05b2022c13980dd17b6108c711932f0f020aac935871f046211dc699870d06321d9408042ab868a082c10682d90aae199c36787ef20860af40d283ef07e20d045e586f50e1909d604a808b04da125c10e8273028a09d407487dd1b7509d624b80330ef509ce0a280112236339c0748a9726922a2c895421d8116004400787791b061dfc2ab82730072369c99787ad16820872139c08b196621ec4388d830aaa155c5e6882f0ef21dfc3ec85c7096e004440d802d0066087c9a4808b103210a4229844d09ca0044007932f05f209cc13a80dd1fc109d62e0925084e71b3c56a8bbb0d3e1ac413a82730e9a0f7445287f70555087e25b826d0f9a07a41278ad503ca1a941628355043d206e045845f1b4e33f43d644978dda02540458011092e4d249348b2b061a2edc5d2449780224d2404a808b0ef21dfc5e9849700661a3e3769044892f1bb40088b8e812b025424b8333012a125c01c808b0022003c5e28d61265e4d246348d651a86207413682a1195d125e04a80390dda2e9c376884b011600445d48b8e812b022c008800f1742206c5d5868f1062025425b8c69103a4cbc9a492d71066219424b80e123062ecc8ba449798d22074432883325ae12dc0458497240e2ece1368cc497572e8440d808b00221bb491d8bb32692483c5d4cba91645206e6d38bab178200cc40d4bc1811633f40198bc101c240225e0cbab011633f461b4bab80224d243768bab176f00cc8364bab8dda022c67e803320892ea665987d697432e8488e846101c243aa5d0c08b1742358467e8da71a852e8604580110dda2e9c67e8b8fa69244b25a0c2a119f12ae683680331a952a5e1a280e68ef3208c41c877890bb3884215484f81c60044007858b089e340c3328453085610a42a984b70a96376c3504831a2fe038490e481b984a40423efd13b01ba423a3d6d12501ba42123bdd05101ba3f9204ac0950ef51c6638f870b0e521bea338c3071681170638f81ad0d0e0b9c683445fa22a037484142f9a4aa0374864421da126037489f409581ba038484b408b850e2a5c0458011001e000c0048423043a025422f85c1080619c438c82eb01c20be45e290f91d8e31a4231881b10c64d249978b39157243f238ccd3f0006100c004842318d2206c4318da71672083c1148011001e1bb4332913b1d9a1a2c2318cdf227d19c610e808b152e117c338808b152e087422f80030b82025400484231b4e2ce41148bcd105e20646348011001e1bb4332913b0d1631c469e45c181162a5c10e845f012a170406e80e121062b2c87545c181162a5c10e809508c31bb488a445f812a000c22f84031da600ac7fd445fa236025600180090846025422f8da708c2100c59c82290b8203740708671005a3ac22e0c00308c2100c2e0871901b61bb45c747198006100c3768baa8b83000c20184b70a72051401680e70b821bb46078f288b831bb438c8be288c312dc001846101ba03842e0909688c31184376877ba162036c8bb44618022003c001802d0dda1184781932f1ca214e40a280e7096e000c3768719243d19c625b80030b83171c5e6882f106a2064435884717fa154c5ea445f812a000c22f84030b8203740168ebc8b83000c20186ed005a3c82201c7fd0805117e85a80dd0dda486a04ac011001e000c00484230aae025422f8d830b82369c59c82270ce203849978c048ce30044007932f0dda00b479445c18022003c24b80e1265e460a24bc011001e118699786ed2445117e04a8011001e000c00484230cca117c9a48b39044e00b49978f4288bf1a2c91e40958ce212dc2ab8c69103a20cc40f8847092e17042de88651036218c6c186a70006002421186ed012a1c5c6d38b39041e089c22f80e10ef600b4774445f896e117c0168f2488bf1b3c0168cdf0d461a7c67f8d011e22117c23088308ef71b3c42e4095812a03840199006812b12dc353800319d21394016844d1e06114c728921f0d9e025238bc003179d19c629c80030012108c3768671191a092c3478b39044e00b477280e11e411a3e8be80e1243519c600880e900060024211814501ce4d246dd8b39063a0d041a28427844a0834137c31d268207ec38b8ccf101d087610e808b04de1bb45e0426f843a022c2ab826f1b06004400786ed265e45cc07091e084df0044007842684d30acc3478786843b022c10e8bb7043a022c2ab82691b062e82134d109043b022c3d68ba90f5a08740708bee843b022c376884f096e155c634881d1066) (ReplayFast.packedGroup 6 0x198c0c385310a6612ac4ed89eb119a483425b84b909d2139c2344ad583ae174c0ed8ad5240d2c860eb8acb2412174c09381db240e149429389d7035a484422c920b15ab340c2c58ab89597075c0ed92070816159c55c45d3829603dc2e980f7081617e40eb8dfb03b6481c089856115712aee2fc85a70c4a044a205c40b1133075c0ed92070dda483c2c58847a226207e01d920a8fab1be41e0832c8f4322649b5440b83ae076c903800f0a9a2ae20a5c1d70295079e55c920682a312e424d412783ae07548db81db240e0c348578dfb166a049c904840b1571049e0eb800f1bf6002c093920d0f72052e423920e824f075c0ed9207024e45d40ea91b7060e0c348578b352426003c002811d02ee03dc2dd84b7093620d43d982f102a1049e21181d7060e07548db81db240e0c348578b350e02484c37f80f70bbe2dc490684dd096e2b5207bc1d703b6481c55d8b3901ee1e8440f81d703b6481c55d85530016198c0f384ad241a1bb4907856724124b7c90940f783ae07548db81db240e0c3455d855301ea03dc0a58acb0faa1fe417a812722252b2e0eb81d5236e076c903830d02ee079c0f481d703aa46dc002800b04ce02bc5a7414b82ee2c8400781d700160dd40a58aca96432aec0eb81db240e079c51f800b0cc612b490686ed241e159c5909208966b075c0ed8b35240d2cfe0cc860c967342bc59ac56b15712c8625b921295ab075c0ea91b70de62dc49098f9504ee19420f3c1d703b6481c00781e70aa22ae2566c6870d020b9c9b241118df61be438783bf06c204441964acb82e645d20f3c1d703b6481c00781e7082a2ae20f3c4b103ae076c9038acb1572075c0ed920703aa46dc00780050a9e096c2a98567215e4824186842d03ce208c10787a501ea04b40348f010436013c90889d70dea1a1a565c1d71bf6076c903852b0b52044c3768589241d2aee0eb81db240e003c2a78ab98dda483a54bc62f0e89226621e8ae70a9d21ee313811290db0d9c1b5868690bb275c4ef844113cd213e9b584390b4e2cfa426c00503ae148c29384f509ee10e4905921524121b3c22c8a2c909711cc6e98680908f075c0ed86ed240d211614f82a7248520c64e589910d32273a40dc1d70025188614f82a924a904361958cb4814302840868bbe8a8f18842a347bd803e1ef2084c77102111dce3b587728bc301bc2f047ff883e1ffa3dcc6910f7110ce3b68432902f10849a447f783ae205a3f7c693159909e628982788fbf006c44c47dd80ea206a3d6c0750fed1e2e0c7816a8f03107c0ec92ce8efb0b7c1e282908a830edc1ce449d802e3c1a23bc5311bb9111620f842783ae1ffa130c06f04c10a1e20e878a84df001c5d6421f84de087c3768bc50aae109c22282871ac20044007932f1aca139c6748d6c888b362c89a426f843e000c0048539084605143768445050e11dc24e824b0a8203a42ab8d830efa4424418840316722a5c112820d0f0209bc18e83408f0300c4790477d828a09b43ee88308a83111414386ed043e339c5e688390efe20bc40c84b7093a11dc00187ef105630a43ef8ba3164111de14384450dda087c213878115964532223c26d1682085c3be44458dda087c14387ad08ee456c22385570b8e10ac22184450b8221142a047ad884e087c8a9449d850e1bb410f84270022003c6d387ad225244ac24e932f226120c601e911a8fdf00f422f4781a26a037484445e18d262dda10fc03b050e1bb410f842700061e0401c802d0bc21fbc41884031e3e03847714831a3ae03848b5481b8d2231623fbc69116691fbe2138bd900224d2461087ef164e208463447efa51603848d245e18bc248623c0d19f01c24a1a2f0c0e122f5087e01d8145084e000c29c821f0dda17843c08d83096e2f342a98557105e2fd401c802d10d62f543f792188f0321b4348821f084e47b401c87808bc31bb410f842723e64a2c01c831d246e300c3fb421f90da1a4434984270a721bb42f0881b1062171c6c18bcd0aaa20bc41c8039005a1f3c435877f043d20c61368145250e00e406e87dd2461206e213803320d11fde0168f3a8bc3109c2f08bf08ef709b43bd47ef81ce329c78f47bd996a07ec11282888f03000c9188403005a3cd23bdc4b70f991bbe0d686b18d0e1a8617386e68d3f1c7c37c45e18aae49846c19264893b155c2e3844709ce10ac24e8835088a211c2a044278a72369c213808b0b6344bc0199048884f16c4213808b1895109e2d8800f00221994348808b084e00cc83744278b0216c406e80e1152e082c00780110cca1a44213869f0aae1a84997820d0116000c00485c725e200cc25884b91ec2409c97187dd0bc21ef2350c0e10116322234fc0dd011631ca2d8c00f002219942c080e10556022c2d890fb0aae1a448ad85c725e212c425c8f7d0d3e448401a900084730c7465181fb04720a241c6834326811a7e070808b001e00443328691265e03740018009152e082c10682d9084e443c3ee8267015e0af42f0c0e101ba0fec4ab83410eca06745bd87530e81109e211800300120c741a084268b031604155808b18d5160615585808b83171c24e45b1811611da2c0c08b2279156e6308066892f00bc7514477979244f210ec7010df6203410e438380d20194172824086f712e47cf43798bc201020d2c22903ed054e0d281528557)) (q (ReplayFast.packedGroup 6 0x35543fe8d510076359c6b58779020630a41bc806f1a4504860208033007235540168cf30ffa3544204841303a21ad469184b9052a35ec13b8afd02422aaa081c27702061de21bcc1d3039e0de469a4aab83a607340e78b87162a01fc5554ac58066358a55bcca91aa92a4e0198040945f2f7c691479d8076359a26dc575087901063ce84db1b6601046d584b71b7d288614f8990808301046d984db8d22136a3cfc26b049d136e6a480371b5e13245f3416783a6073c5104093802a1e7c35a404183a6073c2498ac50126059c0568a9309b61a2c51787310e5e0102549c00b000a2a4a26dc65d0ca6304c26c44358d9e30ba0b3cacf09262b140498da503a6073432e86531a922f64345816703ae304c26d843482cf35242498ac5012636940e981cd082610046cf82b7053e2adc0b38b82959f34ac5628da504e236fa562cd4914962b123cec79d1a912b1601b8dae945f36fc6d98d491b4a192c32e84130802370c5ec85070dce0af427582a716252886054879f958a2a4a0d7c1d3039e007c5fd81ae8f3b074c0e8802b006e33dc3ef8dae8e6b358c0198daa8e2f10741ad46d7872e4c7235ac1d3039e005405445c189d61702123c56709c506be0e981cf152606bc054415d881210042ec8041073a091c0ae4379812602b2123c409080201d403b839c840f327412341ed8e1a1ad4340409383da0de4325865d0a06024c32e868b159d07b60498bf117b60754605932f000e106c5ce409388261004325865d06f2140415e8bf117b61ff46d880930cba104c3748659091e106c5c98a21137a28bc3ce86ad1b01024e5ed8bf10ffa0de4325865d0a02104c20082bd1b6208341a28209012607b40ea82670812004c1488af309622f64019865d08261ba432c848f0c9614046b58cf31aee36046bd8d6708ba1b5a049c6590cba123c2098401057a07542048009001a199404982912632081c5c987350f3a1e7c6b1437986f230142048401083a2fc45ed81d5073a104c1488bef0e622fd49978c1515e6192c32e8507057a1134104842f17450de60208379181e2f6a1bcc3790b161144325865d0a0d0de62dd8c21180a2fc420e8bdb03aa099c0e981cf0812104c1bc829117ea007c0368c1501524cbc2588717093620bc4358c250dda38f47208be11c7130967398e7717c239ea610cdb317b62fc43fe802d1a1930165f8841308020d1410682af05792f665ec8db2972730145c98e46981700340ea932e980b2e4c727845d1a09024e204841301260a425fec03d1aa92fe620e932e97eb1024209829100da333a1bcc64b0812194c200837882bb07340e7815c97e32f9c557caaf1aa92fbe4548bda95e7074c0e7800919712b8e204828c86f30e741bc40a381464ec2562c4b10cba194c2118ac517f22b8c1338be300062bcc6ce80331aa12f9e01a80331b3d2b8e211865d0ca62b145fc8be700ee107c0ec840908262b8a5f3c4230cba194c26c4be3991600ac0198cf697bf00cc6954ac58812104c0d78290955f00e46a4479d83a607343ce41af97b607540498423199e1a440d786648f3f2abc5c984130cba1bac211865909122f7c562879f1aee13b472c4b9398ce345c22d8e58958b197421186590912319c367879f189a1abc64c4aaf8cba192c28484230cb212240e981cd1cc6347c6c0845b0f3b2e4c3ce8ac5017e2aba3cec1d3039a1e725efc65d0c9614242118659091235ec68d8e5d1d06116c276879e97b71024209828c97b3370c6d281b31a91081e32c864b039a102432e84010082081c1ce4af383a607445794bd58c1606825e7c36f17970b7c1234bc986da08825e2c22504152f065d4820d07de04025dbc4b925e12ece0138b21101e07ea5d5c3451753082c16c820c974f16a49644ba5a06640ec2739030974707ac3804ba18b4e180c08946a987d20f8c1fe83fb263a0cb230fc61f0ed60b543549356827f0da4082813e88cf110423348ff888213ca47bc071002523ce47f88f311ee004a56bc1db03ae0d2247bc8f1049a23d2479c8f3049a23da47fc8fd11fe004a4a6c3e915ad252e4a5894d0025213604d884c90c321849d3871a971f14bc04d860909bd2dee004830288d314d42344b778c161c025b8c09b09c5102e18e840a96d70b7c97c4b5388e209123f9c3bf03411c762b1854e84f70b3c3f9888504f60a8438e4a8187b606da4b1c36112c51fbe1b087ef15024cc25a0cd2f049d2ce608a811b0c0a067a59ac34518692c860138cb495d301dc34a8c0a824f20340934ad58a4e1af49734acb802a206a55cc3450e21248e0398b5302d5174e1d085d29133182c0cf484d8c12067a2e9c35516b51516082819c88d30ba406a440b914e0c0a0fac3e905ba04020c3c22903ea15146d8414b8ace1532093c5a70f610446345892281ef075c07b85bb0816154c2e98acb2412044427285250a4e06b49099211109a483496f84b715d1044608881d703aa46dc56592090ba61954323840b0aa6049c6fd800b0cc612ac26984b11f2a484c2168277273d04460ed81d5030e102c37a88990e1e0d840a5856b19e2075c85786f70222483456592090aa6049c07b85bb000a002c2ee917517323e545f392f0830f075c07b840b024e076c9038b2115aa482c0c3885d0a862ae20c3c1d716422b54905812713be2b2c90485d30caa191c07b8dfb0016) (q (ReplayFast.packedGroup 6 0x182c3fe4095877a03d40ed81d50df20dac19680950b76066459f88aa833307540ec8a95122e03d40ed81d5077a1be41b5832d000a003c304811701d2157432682e105be14ec0cc8067267514ee57888e6833303d42ae81db03aa0ef437c836b065a03a404a8199122e0b8416b82df115624cc0e384b104ce2bc407a8c75060e193c2f18a5d14ea1dc4290853b14d2248c4e78a750cc607543648a53017a1ab45439028926731d40e385e30cc610cc52e8a7511ce273c3b885210a7629a44a689330d92294c05e86ad20f925364c588e714ea001451980670d0a01343368f4a9267193c491c183174d245e3048199126a24e43b680f5125a076c0ea83bd0df20dac19680950b7603a42f181d9051e027446081cb0a4214ec49786630fdf1c0c39e419983aa07641718a94812b1fbc04a86090bf624c204ac1db03aa0ef407a86f906d60cb4455819901291fbe0ed81d5077a03d437c836b065a03a40bb87ef14e217ec04a88ab83aa076414747ef95e215760ea81d900f60a3a29dc6110a76164c2ae88588f47075c0ed84a681eb07540ec817b0f4601ec14780f48f471e8c302860103aa07643f787fd812a0a3a3d1c6050c021c7404ac005001607540ec80a9012a02ba38ec5f9101e003c38e417b8c9e190c20040f582f6181448d8601133a01fc46487ef0bf226a4002800b015e075c0ec80f509721254916925d134231844c8829f20c103d60ea86630016203430087ef02f626743fe8553060e4a940f487d70f46208421586630c06002c40687ef0c0a05ec48d89af0766154c18385e30ae61bd43a790e5135a22ac07a85a126b230ea3f7c60502f6246c30189af0c0226743318005001602bc2fc880d060e193c00781d503b21a5c4d58573107a1bd43f785630dce245c26284bd21ae479492b81791652466c1ba8172922f245c4d78697135626a4331849513421ae439e491783b63f443768fb4914f09c413b888ba39e1bb48e3487b8dda3e8a429c1d503b21ff4135884fa4da12e492e47fda3d612e48fc417b8cc617e442788530dea15cc30186050bc6076c0ea832d06d205ec49c893711d60ec43a788ab26b22cf20bdc1db03aa15cc196836710a620f42b186f50c061804002800b0c0a02bc32785e3075e1ff44078083148a05ec4bd86670cd61bac52147fd83b6291c04187fc90a715cc41e86f50c061804302864f0bc6076c0ea81d9104a0ebc4298a4714f6020c34d8a750dd6199c43d83b5065a0ff41a58369073a24440a285a503164e3438d487b8bf2198c62348538c02180c3028825075e15cc41e86f50cc617e432785e30d3a1a645228a430dd6199c0bd884f876a311a0bdc1db03aa0cb41a58369120616940bd483d83b60754203840d0659209649c869d1251203e0ed87fd9faa1fc63768fba8fdf193c3218005080210f430386f88943076c0ec84a10312265c0a287df87ca37823abc35d0cd61c6a2b4c2d50191009606f80250ad21d5a3dec26b11151ee62288d030c4e044a117c3871245016620e81d7089e082c00980591606306433f870e845708ac11781008f63182c1e3819c8f43148c23e843883c3159c3ab40fb883a00540ea8103047a03ec0f0879d88f6019a3c4c02303a11e1e09384ad0136045a3abc7570a991de629285310da5102e50d8a1d0cc90106020840a8eaf01043d040518082014239dc04112991cd6020884e8e5f01045d041f5808207d2093c041024d1ad602087b08cbb0104574465980821fba329c0411575192e02089628b8701045d9456d80822cd2284c041178109be020826e8473010411c44fd80821ef2269c041175909a6020826884c3010413044c3808220f225fc041122d112e0208a98882701043dc44098082134a200c0410ad90de602085c28513010414442958082314a0e9c04115cd074602088a6839f01045f441cd8082203a0e1c041104906f60208788836301045f241af80821d5a0d4c0410f0d059e02081bc82bf01040d8415d8082057a0a5c04126d9044e0208112820301040804131808211443138d030a9a24cc3f840fd92be214c1b280fc825f0054631410f808217e42bb858b1a0621ec2284093883632f2020c0410076024c02040ad8b16382a049c0ad03a2024c0e9810e824313a424c40c381ca052c2b3854f0e761cbc0618d86821f1f7c5f140c38e0e1be2056c0331acd024e06180ad0e6a197432984e300e2024c5f141038032043a061c65d0ca61364056c041158a010401981030fba353409080ad00f6040c3ee804103a607340e181cf082610040e8816700020024672815d1ae21bb46ae81af06f2045c14a8d47056e05e45508aed163e2d9459d8131025e06a425f84c3058e030a1bcc6590812194c0e88577063e2ce214ac041039a073c0e881171a8e05e45768b1f02460d145a441af839e07442a98c95022e351a0aec6910c96074c32e81d102ba176458484a9155e0abc284844b00ca322a0b3c1030d8235c4081869109560104090841308021bb40b384fd1aba0af401c8ab682cf1e7402041218206192c32e855f00ee2c342ec8a931ae21bb46ae8a4b266214246b382b317f902b651781030d2201c42558121082601c40d781d3039e2b8c056412180e2059c002841f0c961974525932f0a11040e02080331ad604846bd8041006600b467981d103a60004031820f0072) (ReplayFast.packedGroup 6 0x9ee1b786fa84270d6443041f18c021c020c5c095123e1d4c49c83ad126a01fc2f181d703aa1c043008929031614641fd8407080a0904333874b03ae076436c88550d4e0ae448e418b926a24a428c8095123e1d4c49c83ad00fe178c00281d70016198c38086fb0e9e17e41b788ad0e861cf41f381cd020202bc48d82d904d6247413d8f9e80ff1d4c03f415b878a03660ea81d905c60a3203fc09501b2063430085f9086601fc4f7891f12de0ecc0e382110426085c0ad809513de1db42f181d70cc6076439e874f07ce22b445888850a160a744da82b90d4e1aec36d89ea82b7025448f81db03b20ffc20380f5873a051407a407f886606342fc860101b2178c0ed81d907620844109821703be1bf44d7891b133a26a43b683ad038e056c1f381f1080e0e740a2874f115e22c4251850b03160a7403f899105b623220f8c3ad0eda193c2f183e703e21a9c3b489ab0d761ae44c889a1053e0a74309850f092a142c42184f08ed31a9c1d686db0e971da444041f183ae076437382b91356264428c82a103e11bf6002800b03aa07641db88ab01521926170828c8763198c0ed81d9131624641d683b10c921bf41db873d0e9e0f9c457839d094605140c546fd800a002c0ed80af1f75192603d826b115625aa219c18d0bf218221d8c30d076110560eb81d905ae0ae21d8c1db03aa07644c589190dfa10cc0a2837d00f609ac4ba896b076e0e741ff828a86d709ac7cf40f5812a276c4f783b30bc61d2c3248993115e22ac251807b0315036606c81d703b603d41b5830d24410dae04a85e313de247c1d9874f115e128c0c5807b04d622ac4c94191876e1d0a0c6c0950e0103d606c8095028a03d4186837d123e27540bc870103b6076400281d70016198c30085f90e7a0f9c1ce83b7015e3e7a07ac0e9012a075c005866303b61c0437d8563101a17e490e921b0b8e24c44f480eb0a92242a06cc09503ae076c06c90b10e02158c37690b681b3025400780050ae6047204ac7fd031a20c413683b10322003c06c85fb0cc634a40ed83b50ea61cf41f380f50df20dac0808415012a213c3f880950322003c06c84150cc634a41da875301ea1be41b585fb0e7a0f9c08083b10ffa20c40c6826d109e07640ed839d028a075419680e9000a075c00580a705ca033437e88530dda4882429c215006a3ab237ec98b0dfa2462427c00503ae002c9208fd5014e0b6c17280cd20ea3d1c14f821512d920c63fe83b101b2198c69483b50ea603d437c836b0bf61cf41f38101031a003c20a8191012a001400581d901ee213c7d580a724e60ba417280cd1062085478b484f83b6076442981d90762076c43d81d901ee1ff407a8191000a076c3a986f906d603643318d29076a17ec39e83e70202063404a800b014e0ba417280cd106208543768f109063262c34c89868ffb0364007841503b607540ec888b076203643318d29076a1d4c07a86f906d617ec39e83e70202003c20a8191012a001400581d50ffa213c7c780a723fe0ba416d88312045213e37687fd076203643318d29076a1d4c07a86f906d617ec39e83e70202064404a80050016076c0ea8f87014e477c17482db203620c614f88308ffb0364007841503ae076c0ea884e8763003c06c818d082a0ec4138826b0ff9213e8e086ed23711ff60ed81d523be183637691fe8763076c0ea81d90762222a250c6ed239d0ec60ec81db04ee229a0c6c0950ea626bc0c8891b076603642fd89a901ea1be41b585e3001e002c33181db03aa0764694873d0b660ed41f388af065a0e7425180e9094205b206cc1910ea6025407a8005087a183406c83b1133a265c0c681db03b2173c2e887fd101e213c1be919d097246b2407d28309724a423fec1db03b2131425e925724fa0df48cd418d812a1d4c1d889af0322246c1d980f513461be42f185b3115e128c0c680e901da1524478455d888211921d8c0d9012a1d4c002800b032202bc07a860d087a0ec449c8a47142e020c2ae85cf0f6f07540ec87b704da3e9425b8fa88f6f3e2425b8f8c8abb20942e8855c876303644078a09032224a42f180f50ea600140058095015e18343fe83b10b9a17442d988af0946248c3db89170315248e2ae8917828e305c4a848a7a4e6214e3769252904b076c0ec8fbb06fa3eb2407c0950ea600140058191015e03d4306843d0d3a17342e78853101d1ff6331873e8bff1a7437e40d9876a02543a980f50322183432781db03b21ce42e8839d07fe0f941f180d9135e246c4d8893f132216cc45288b302fa1a9c35586e7135503660ec81db076a1d4c07a81910c1a17441ce83e307fe0f2c9a285cf0b9a001400781d50df20dac1968117012a002c057843d0c9e17fc3db88531252291c4fb89bf038e0ebc32481990eda0b0c45888d70a1603641a7805b12f51ede0ed81d503b2229a2ffc1d903b60ed43a980f5032218342e8839d07ca0ffc1e587390b9a075437c836b065a03a404a8005001602bc32785e3101e20941d7818d0f6e128c45988af0bfe16cc52345ff8d361a7453a8a7f12ce1b9c31186a70ebd06463a980f50df20dac33181db03aa07641df85ff065a0644304839d07ce1cf2304c6630e8515760ea81d922e2157413b826b231d15767c1826d1f0114ee25b8f6c877b28ec0768902833301f403f899c812b07540ec80950c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7493282771f4d23ce8f98f8b04e2472a34ec26d04d63f3221bc4b10d3a109421b8fc4914f08345d48c5d263a222e1da83e30201220649281cc80a3009c104820b164207dc1f480508cbb01cc134438f8e1204041c7865c8fa3086c3e88c5a8b6b16d4292811290ff07fc4da464d8c0a193445f487b85a60b2c4d54861938229443558a5490ab003c002800b11e5214e4fc81ff138112b625688fa909f1634228484390fe06e2418c00500c614cc034480f91ea012446547fda48a086c8e247f1817a2e923ddc6630dc61b123cbc8c7000a018c4bf88ef12e624f409180bb1d351da629485250e97231c38ec04b12ed1b864bd8987118e001400580ab12d6020434d8e968db70c3477e46d983ae075476b8ec9042e3b2a35dc21b223d1aa62a187008ca3287c29988da8c9b01344804649a13a0864854463b93f2277c1768a0c8c1b085c77c457383b607542b9460b842e3c1422c8f068c13085c75a46079dee2c2c77a45738ae63bca302c049009e234a2fec62f0e7915ce0eb81db0ae5178e2f18f1d1e3e116479245e396be1174231927a8ae73c0c10b8f248ae300146a74563934211044d34129825227ec091895a8a771134002843911f624044818907121224144768425088204ac8a04129824a04a44a4450fa28245442318ed089e3249c4978441125503be07780eb125912b647781ff11e9128e30e862314d512860ed81d5020a0cb21d8c83d001e075c0ea81d90d520ae21acc2d9056d084e27c811283e3146c2f980c70e9e4e943cb40f181e203bc4754191800a002c33184cd095614a4054418d8a5614b4340418b83aa122c0bd818d1dea3bdc22c818a831b075c0ea817b043246ec231818b946219ac516417b930e262433489768287001403281d5121e2404477866f1dfa013445f40f585be4d9204ac1d503b22a5414683c50df501fe0bd814300fe076c0ea81d90ae203d48e3809523bd03d60a181d50ac601fc0ec84a1028607540bd85710ac601fc3068095812a03d4331800b02862034300807f03aa09c44ce84c5097a47920bdc1430c02025407a800500161814057807f03b607547c385630dda3e3a07ac1430c0a180437e40958cc6050c301818a812342ac1388f6480ff03d4048807f012a0014005866303aa076430385fd0c060d644ed84ad087a0a3c4c982770f6d03d6048809501ea07c44ed40f5812a128c048c09504261c042b98213031a06440bd80f5061a0c2c03f80950bc6076438085710ac6154c30290bf218a12dc6c18a47012224a210ec6e10311084e0c8817b01ea0c3403f8095001e00140ec86070c06182c1ac811d08663da20c8c17b01ea0c3404a800f000a002c33181d90322181c2fe86030c1612b408e90c2832305ec07a830d012a002c3318191101a1c020c8c09503b23124861418d812a07c20bdc095042605ec1ac80050016198c0ea81d9032205ec1ac818c82f701fc13680f5061a02540ea81d9051e194410e89af0d2e26ac1d887010ca2002c331880d09e2108c0bd44f183b2075414786051236198c005880d0ca2193c278819911920ba431d86eb023e05ee2b9817a89e33f042ba8f6e876307640ea807f051e09b432880f5061a08744d7830b012a178c21987010c0a1eec48d421d80fe025400780050016198c2fe86030c1612b421e811d02f610cc29d417b9ede131486b40f580fe025400780050016198c0ed81d503b20ec410e80f50c0e17f4301860b06b212b408e828f249a433c136817a843b08741d8807f012a002c33181db03aa076427885fd06b212b4147924d04da264a278c09513b6128e03f81d503b227bc34b869d13d6264c171828d076e18242fc8700876301fc00281db03b208741d884331f4609b43288de90ae210f2219c277097a19421d8c21d000a002c33181d503b20d640c681918bf2181405780a905c206441464359800a002c0ea81d90c1602bc05483c50c91087604a82138c0e07c20bdc9a301e2246a07ac09503e20254002800b0cc607540ec80f502f602a405782e1051a0edc380818b8bf21d0a0bdc0950c0a1c0207ac0f501d201fc04a864f0c86002c33181db03b21c042008563043a493493e8fb504da131432840f5812a1c04331800b101a076c07a8573219d03d60bd85f90aa601fc2b9866303b6076485e90cb04da1d0c1ba825119a24b7a03fc18b0ae601fc10980f4831701fc07a818b0427076c0ec8b2d24a5062e04a800f000a2ddc08e40f5812a062c04a80050016076430086030c0a17e44ed891f0c1203d44c980af01063eb203fc09500fe18145bb407f812a01fc0c5c7530e0101fe0c58753012a01fc002800b0c0217e430480f5132602bc135871c81eb198c0ed81d9076e1cf41f380f482871d4c0c6407f800a003c04a8143022a1d4c03f864f0c86002c33181d503b21c0440686010bf2100410980af05be0a341db8c468427084c18683b082871d4c03f80950c9e190c005866302861c042b98401101a18041ac83b1a1b643947b8826b097219421acc36d000a002c05780a905be016c9b2421383b6084a0a1c07f06da1934074830d0286016c3a980950c9e190c002800b0cc6076c3808401101a180405482139f7609ac4078650831701fc04a85e3123e062c3a9893906b2199c33d867d126e249c2d0821286b301fc0c58753012a0b9c0eb81d50482) (ReplayFast.packedGroup 6 0x59e0b3854a846b00643768239222903f600f81d5088614f488a86ed223a178499791132246251c07e911b12f225c45c281fb064e25f476582351fe204043b2853f06ea0df487585dd25a21bdc3a0497d80563fc24b8c01f0a7a44542f091130dda44744a380fd2236110c0ea932f12e2448a4bcc01f0a7a44542f091130dda44744a380fd2236110c0ea932f224607dc4b8c267224212dc0d98ff0928f44840459119006e3fc229fc4eb054e4bec25b91208a7b007c5498041043e4472221d1210886108488e841b222e107c88d86ed0a7a44546c18b0521d5110e1838421223a106c88b841d2232107c88d8011000e1bb429e91150082448487f8d83088643ac49691128a7b108488e86ed222a106c88b80110aa6155c29e853f21060c7c18183010e021bfc399870714c5236619593068fc719b43f148d583ae1074155801285c704041718182918b063c9b0487d872e2dec99844df8ea6137a41dc1bd08791e8623787a0888733a413684b7088638da3cbc009000207823acc2a7199221f45dd409f88420764039809f002517c63c68819011210b40bb8cda8bdf0fbc44445e5842a086c85c44ef88821444277450f8882143a281c20d0481121e28f891688c7118c24385ef0be22da2243c46316ca17dc65544638bda17cc2fa8b6e87bb145c28d8ad284bf107420f8502849b0f8c39f400d8e420934307879708361bc4636841d090e003420f8c3d000e1bcc5a881fb0cc21d8c3998bed0dd61b945f9820910760b0417486a70c5a019c12f83dd16ee28921eec00700ce082433085e508c6266c2058979137a235451b8a2907520d540e5851b0b260f72231c59b0eb2118c28b851f11b117962f685e514811d6620d841d131e278c4d944638ed61d643b988bb118a098e0e587f484bf27644f289dd13e6251c2cd85170bda1dca006c721001a09363a98112801b1e5c20d872118da10742438007001a2e0c033400d8f2e107c20d8c3d08421bc41318c6d16a2003400886f30606001c0fd841d049a118c4b8825f0c0d25c63078421083625c43768f2c92e3106c20e821b08ba26044b8897d1c8a3924186884888c71bb495342638e4231b40068797083a106c24380070de62d440fd826308c61bac16e82e90412019c59d446384c6118c0ef89e5084a2772231c9a5084a267a131c981084a25f212fc41b083a117423191e2849b106c20e85e2801b1e5c20e841b0e42121c37989d9140e001c006866118da32d44bc86eb05c60b741748263133608244de806703be093412f91b704323bc25c1c2e90dd52dde20d841d134a278c4c04b098ed64dda3cbcb090f2e01fc5afc7210ec6044a4f1c1df16751e5e58487970e22075c0ed84a70dd518160eb81d50c0a18223cbc07f0b56044c3168b3c8e9703ac07689e2825b04b43a5879696931c840894b3f85ce090259ec66317e61b9259dcb390c0e118c22d91f096733bd48f482192375182676086091d652cd621285ed02fd2cb67448e951d1e085c22c8e8b09923a42424c5170bda212257dc76b26ad20562cd85a315f50f763b583dd0c36205258fc4591d9d2c5610a82171e312c4e15082a91fe51ff658587fd1e1d2c2e10a82171e992c2699786e496071dac1e98e190ba5245e3b5891681430efc05040b580860b1c05a80c885df0bbc6494afd804e134a579c6470caa163a578c81d10664b2a576c52d02252ba6265811295cf3c542118ef101ee075c78c82430916085c22c897686370c6c98d4ae38e3e06b434382e7047d2b764458d86959f13d46664ac58656172c0868bcf0dfd222e5d4820d18ba222a218c18f08610c6e18d877783a20c020d5c2cd03551aa605487770155167e39986a8860b0d14182417f8b3e05fa55dd36b035a14b420047a1889e11343d087c2956f18d444a44ff8076368a109c4ff0425224e2948892955f0c7c1804aab80723a6a550c41d0cad2a667548a958dda3a8a549c0e500812a1e210932e86770cec5e2408d8466023253fc003100b162c098477588a2340c31385f9185a044a1bfc3a105da1dd4402837e94f30b342fb81aa889701c4225464b876a192a40dc6270a46044a3e1c62d0e69180e00d87c3198e29e414985a70c0218b43d08112823f1c7c66b86030df503f60388412811b082420d84830036331c08f80fd00ce14bc40d808d180129761fd8407056d1c9e26282710d490c96393856f06490436011810c945f14ac24741cf889a113c29181ce942f1a4426449ef80ee104a4edc4c504ee2a1a4d7c16d110605ca04fc07325a217740aa839b013e05ca4b1c56b25a125369908116926716b408b413182621542498c4511a06052a496c073060a19641ca425f852e093412f91d088ab11541e8861d024a1e9c67681b484fb0d8c08041ab84fa01f40d548ff8ec22b7209bc51f026d210e28888fe8c2b09e405f83db108513ce28986ad04f24c7c27943d98c2a0f643ae8cc10e3524961fd8407057905c60b882d707f60af2491c6270a0d15a628f85a300960d5c07593c080af313c02b85688083010499e484d8ad62ffa33ec2e70cfa2d82424c59b084a2122414c3c71099103e3348829081d245e30d93768e4b1c94089479987a206da09bc0b9058e0322091c12306a204da1b8c3710b724cea232c799104e119228cc5190db923fe30c88fe8ad314842b448f391e6)) (q (ReplayFast.packedGroup 6 0xda41b689e713060eb43a688b10a160b1416589c707ea269a09fc72d14d21db41f381c503ae076c0ec84a706920d8c3b0864b05720d2c1b2898313ce271c48483ad07b60b145da40c580ba256c00683e70e722984108872d03ae076c09f84bb13f6129c062413f83b203dc007800b03b61c8c56b89fb02520cdc48491850b7215240b6813f020e1c0202ec00d0e72003c2a881db03b2017489686ed224901764ad800d07ce1ce453082110e5a29a40a389fb00ba06e2108c1db03b205140a4839d077224ba0dcc3d70c2e17a40da87c50f8e4e94400874d07ee0ce20a3c72d03ae076c2538705018b192c37d405d8e722984007855107ce1cb40eb83d70dda44741988a690bd2076c0ec805d13ce0ed41ce81450dda347202eca690eda07140eb81d9060e0eb437d874d0e4622c428582c1053201560808a5d138d014e184830b15f50036007800500161c44385872309de0154006895b12d2186c3b5805312b2164c02e873312960f4c3ae88bb0e42189c03f881b0226254428685290bda098c461405d8cc60172029c4ef0de21c2a006c70b0e461c4400683e915ad003627787550e161c8c38883dd001a1c2c390871f00aa198c3a2862700fe044c40d870b0b6a1c4429485270e4600140eb81db03aa0764253843704820a3403386e0801b0154277870b0e461c4403f81d70cc6076c1a483e10e8a189c02985270e4a0032029c0550e1601fc331871103ae1c8c0ed834907c21d1431385b5089e0f2c253820f09de031425181c503aa1bcc00281d90d0a06e429185290de210e40338053028e0a343b58c9f098222cc355851a83731c2c03f86630e8a189c5a440c5818a23fa0a3c0050872292451a8a5f084a2692062c5270e3e003202ac70b0e461c44331805500bb0f743a2405588a21c2c27786f30e22003c00281d70016198c0ec87330a760f2c1fd83ff07d21b2c02a894b12b625a44aa89451282186c3ae86af1172221402e893d058a2c0c73084ff1afe0a7c70b405d8e46075c0ea82410cce19ec13c896080ab198c365872303ae0754251805526ca090401f86670cfe19ec25a805d193e22dc45c88bb104e22143e580c51382287c528851d0749031606289c7137616542888466818b17d413c8a1480bb128c5358a5513a228d453b80bf09e5015625181c50cc61b2c379821114d6286452a89f1131a27441d08355058a02fc2aa85d30a160fe4676882d00aa1e640dc8145028e049449d89130f62343c1b8810700f600fc52f80c511d201744148a350aba29222aac1db05e2357a108c1c503ae076c0ea876b193e22ec45987cb0aaa146c05f86af0bea40a481d905913aa25d4185821106122d6a28dc9b512da146c16982cb1396056c4c845f583b6076405f86af0f32412c1be90588aab28344ef897f13820b142e9453b8e161c8c56b87108a3726e42e9896c8a2f1bc408e44ef8e161c8c38886630e7e0f761f08ad682c7076c0ec816307b90be62ca84410a220be440944c183ae07544c38a2d1356278c4f544b590c24ccc35786ad14ed121e83e8f63098a418a231c5d702250f761dc839c83e317cc2fa89388357198c0ea84c50f6e2cb402688c880a706ac002843d001e153423180530eca1c1437f836115ad014e22781f10982121c52b895914760f7452f85950c3a327c029877311721b9429384b5108213bc5264487884a166c2aa8951147a235c52481c5090d130696384592569014e28b842514ae23744ac8a5914be16540e5861d193e245c45c84c1110a014a231c1db25561bb494241f19436288c469894f144e28d42f681cb0a3618742c98b088357113c007854d00fe4cdc388870f0ec61d9439081130a1a07c40d58a1b1446234c4fa894f144e28b42f681cb025618742c9877122aa00dc26341f18e4600140eb81d5167e149c03383710a7506ae2868723000a10f400581db03aa076429b843703560a3c05483c302020b7c0338f331e7a2c647a441ab8e46001421e800f03ae002c0ea80ab035607c40328067027e090438084070e561cb40ba889883e3075c0ea81f0886f075c0ea803f04860dc4326876911dd06ae002843d03ae07540d580e90a9201940f8c2430c0e1ff437041ab8e4600140eb81d503e20dc40d58067058209020f8c00f000a019408b8ec48357001400580ab0e46003c0eb81db03aa07642a48371023a019c37983290482118c16c82bf0fba0e740d588c911ba239c46b88c1010610da0d5c9bd0356246c598891d126a24e448a8699010202e40f841ab835606644cb893f028e3e124deca47133a29e449449b38ee21dbc53949a583aa075c59d89a50436085491549a583ae07544cf8f2e8a770014033853b025a04a4304424d87e209324cfc60b0c0d18a63a186290e7d13ce22084f293372c5c7a246499d2a05e477446098c9a1b622f2c6090bca1922278c93509e2249c48e892b0d5a19b495c498f817241ea0d1c1a30af204a409588fa93031bb48c8497d8c4621224bcc5fb0c4a044a4b8c8c5065921be376902c8b9f21bc5468a85017e2a222d2c04f16723cbc10b8f048303189c2e784f5022504d60c085a5272604d242bc857068a2b722c4c347067e0402254c6910bb212a229fcf5304e2409a29ec729182508d600187c3089d03f611a80fd222d08d629e8235223914f62b38c7f087611fc24081130b12) (ReplayFast.packedGroup 6 0x236c4e0885301723fc2068c10b00d20154681800d0ec21c14064876502520124418854901d204fc39181d703aa0764299852f0a520344067868505e604043aa83290e020a3c08383c906621ce40e3812d028604d442e81370882158c42981df21fd04de3318a2b1466102c4cc81490bfd04d60eb81d52232441c10b9150825b25dc4c3897f12f61dc40f882f8809300141b880490a6614bc2948685087204d44bb850f12fd01260eb800b0cc6076409685250a560aec25581b5043609e409b8049101e236c35688e2826f075c7658ed1026e3b4a13cc1d7095a173c7f8421b83ae07548919111042a3b6a0dac1d703b20aec49e88c7130e25fc4b686ad0176400a096c0050d0a182447788c712ee04b402585231dae3b4421c8b1e8253075c00586630a4e14b429a8531027e12ac0948371025604b43268ecb1da23b4c76d813789ce214a096c12d11dd04ae39181d703aa04aa094c5350e4600140eb81d5024a15ec59f40c9801a042c38287610e4601a4681805503ae07540948371007e04fc0da806100b60324095c67b167d03260958941129e230c4b08595019225543568441017a41aa064c771058e072c286800f000a075c005866303b2148c15f895119c61cac39c8967129617cc34b83a70e9e22b4457879b110a1fd406485190afe1412095c50d0016198c0e2861d025626dc4fe89f5119e1dc42ca80b9026e1e543cd883f10b6086c4fc8523057e27dc67185f30e56280210dc6ad108506d601f850d000a06d40928143025626dc4fe821b00ce27d429485950cda27e423393bd04f1086e0eb800b0cc6075429985250a56233c4fc84ab01721ab402b8ba5034f085c814414383ae002c3318949128207fc0a185330a4a14ac461895509561fc20a1c96103b203dc0eb894f0d0a19b41319036824b001429a853100cd042e0348d0300aa00340eb81d902161d943b0870f05762b5c1b1834b06c20d9410d83391062050c0928599127a069c29385350a62255432688c3129e110405e8ea6828720c410d800503ae23bc4878597034e149c29685350a62241421c864d02862404220860b1e7106d64b9812b1279042e0eb81d9036a042c0348055001a07643b287610e1e2b5c1b1834b06c20d9410d8831026a24f4477897512de25b418580f7162644c2185c1d703aa06e41be8455061a43fc184c0351fdd042e034800d07ce042c3878ad706c60d9410d8989106204d2085c1d703b2042c0dac7af0575042e02a85970216184403486630016003439c8ce307ce1cb4681850d03ae076c0da83090a4614ac296818d0d920c2c2f4870f094e2b5c1b1864b06960d9441881a711de05ec3d443098b2e1dbc3088a4712a226fc2f481c50ec20f6c15f84c7017e28e20dac0550b2e1dbc08580690cc6002c006873919c60f9c68185e70ec21c3c15f8ad706c60d9410d8831026a24f44bf854712d9042e006873907ce1cb4034850d00aa003c00581db03b225745378a71038a18743b78597061228fc2f9864110b2042c9ac865f13d20ed41ce814502da06d406283db07ae0d8496689b686130154006873912ba187453780690a4614ac29683090f5e04fa1a9c6ed20ed0c264ae8a4f145629b418489c8866313c448c430b92ce29ec5198a5314ea273c184c6690c290bce30e861912a90b2e32a807f000a002c33185770966132c25542b781722382152c2db056d01a6006807f16be01a20d1c00503ae07541c1406980d21c3a09ac1d70db20a941844129834604a4476406980aa003403f81d703b20fb4165840d06961c8c1b1836106ca1d8c3b08113057201a4179868680d3164400286e9026a069c1798068834f075c0ea83310ffa069c36c82a5842a1aea0d3c1d719f626cc0ed81d906720b141a980f7054a0da40928965128a2584335921f0616069a1b4c9b303ae076c47c890f121a19ac3ab921f113e0c2c285435385422c5219cc941024a23d2198c1d703aa07641848339024a25944a0833112c10ce60eb81d503b2243c48688f5066319ac8e892030542470a184c1d703aa1b6487f8219221904d60eb81d503b224f4477896d024a04d48809111054243fa09ac8ef12de26240ed813502f60bce2d786fe826b44ec1868134859700341f68ad684371a1c29886828423075c0ea82110432086c80b4263853e0a9c922421183ae07548128215206d06e610881d703b606e4816421183ae076c14f82a7244501760ed81d904c603da02ac00d00aa283c02e87650ec22b5c4fd82f30422076c0eb922303b203dc09f89c7054e40b2108c1db03b2084409f89c704c7188481e421183b604fc4e3829f03730a8482c413f83ae076415d40c583b607541df845706590176391805d163a279a02ec05d12121c8c533876f081a0ff44ad8055141e0f4400681d703b20e8406283630ec2260c15c89c7058a069c333866b0cde29945b08a26818b1c8c387405d8e460d943874055818a01744ad800d07ce1ce453082110c2e1cb453485e9027e299c3918ad713f604a41eb89090372279c1d6834d00a906e6007800b03b607641da84a1028f05b41ce413f818a01744ad800d07ce1ce453082110c2e1cb453485e9027e27ec09483d706a624240a38055073e0eb41d989e7094224ba02ac76d038a075c0ec874d114a22c4676850b036e0b0414d8054828f1db40e281d703b2))) (q (q (ReplayFast.packedGroup 6 0x184c70e818885170ea41ab8005001e045403281d703aa0cdc24a834b009e012c46388c1047e03ac160828a8697075422b8e89061a3a1a19bc3a906ae075c4fa892711a603ac166828b9a4e12847b383350309080e0dd800500ca0fdc00781d703aa076421b8203075a0f9c12182e7080a0d9c3338291022a11541458a31120227d449388d313ae01f407584a1075e3d9a145c3f7037610dc10183ad000a01941f3836703ae0754121866703b20b9c202829108aa0a2c48788e5126e11044f682cd0ad10a2e1fb81bb000a01940a2843704060eb41f3834b06ce075c0ea82430cce076417384050522115424a800f022a072c3b785a1066e128c45f83d311f20b3402d88fd02d2242c1ec8913058e0a2a251c1d703aa076402588c1119a03ac25083af01ee3d9c135909c8943076c0ea81d91ed6428413590bc892b23ec467892113a603ac3c2433788ce115c2d0876f03960cdc45f88eb0a3e0152233c1d703aa076407b8eef04d63a2a22bc1db03aa07647798f1104d63a3219bc33716b11156002800f022a01940eb81db132a26b44cc82b711e204cc75a8eb9075f0cdc3a443ad800a01940e581d503b226244b9897711de231c48c876f06be012c28f8055051e25aa02ac1d703b60ebc166807d01963a2c02a8e8c840706ec002806503aa0764107864d0d0e0eb410184410cde249c469807d051e2662220c1d503b2239449b807d051e26b2101c1bb000a019410786870c9a0eb41fb81d503b23c6477e826b04060a3c4ca420383760014032820f0d0e19340eb82031e1910de0dd83f705df075c002806503aa1a0412181d9051e0bbc4bb88ef12d6231c0bd8919009601f474a42ef83b207541478681000a01943268573075a0cc478c8f4b04e2265477e827105dd0eb60eb81d50759102e381800c87f307640ea828f03ae3d8c7d7812314423e821f7c7030e7d0f3637b8116838f075c0e341bb801a18c40dd83ff038103be07783cd123d0ae604087b7026d0a2e4888ac311d506ee006863100fe16a4089852b0a62057400281d70016198c0ea81d90ef20ae40dd86370382220c1b284b507f61d1405485dd05162bcc04184751d3200bc7d042b983ae07641f782b887ef225c00643b9800a002c29780a709b90ed6007800503b607641ce83b9076a04521f6c1d50db615ca1f3c1d703aa4d9412182e70d010f7601f804f009625bc46682e526c90f5e0ed81d50fa90f4e47588f100fa22fa0e5c1cb039222fa1e8c1d905520a9c07b43cd81de1d2c47c43c98c9a231c38e88ee87672464561898a81e324344788699122103be07880ef120d0eb67458d191d110e96379851685f31ff417c91c50432480a1cfc663039a0b7c39f83c50201098e0eb81d920f64b0c93b92b909d2098c5be438383aa07640a4c3fb18ed048e0ea81d902910036091800d0e2105267c98faf04da3f62041c149010626721bfc1d503b202447b4436983b6076471d43658cc605640ab8744801b0d94391800d07d62b5a185c0050a4a019400580ab03ae075412182f30c9a0c2c77e8e9508663d2a179c525000a14a403382f311dd0d96091870a86731aac4dd418b83ae07543fe81d50316480a198c33114e619b451843318cd619bc516432983ae075432682f90616139c7838f39042e3bda185c1d703aa3d043068f0885f3075c0ea8eff16163c3a179c5230ed21b82085c04f02150b26295824509b90b1e007800b0e561cb40b942b79236264c07588f084f33e0c09b882512e9020e0a4808312350876837906109723d820a4c21d00fa052210ec8c1010224a2048c09104d609b47b8421b919e0bb4468406991b6072c03441f1857e076c52889fd142a27ac1768418838f3df401c8f9e836b116c10a923481a3198c0ac80d083334adc22d8f4a8293020c46b413783ae07547cf8f91042a3a5a09ac4951351020e0cc8083119104ce464804b11e104b638f82408253032c16a82c7139501261d98048824718dc006410b83ae07540ec866f167603e67a5826d1e31032600281d703aa0322068c1570e8503261b68065048501a64fc8a51141a277c3b8805b879a0dfa02ac3351a7101262d985f704390036085872300d2340c02a800d03ae07643b287610e0a0324094804900b6034416c82b881a314a429285230a1a003c002800b0cc6076c0ec82bf19c61f74395873901a225844a8896712961a5c89e90fb06fa44ba068c123025a03e44dc80b901a103e630e81c503b6076447080b9137626fc4e78595074e03e2096c1db03b2285415b89ca824718740e288d711a6239c4688595074e238c07cc5f30ee21a5c09940d183ae076407c405b83ae076409f80d112aa270452887710592016c46d80b901f33fcc7f882a12005016e4fc89c107aa07140ea80c105ca194459b81010b2a00fc02d839f120a048c1a88c8e81a304fc28681d501a202f429982e5166e140c080803f00b6199c1cf812d017e26dc4dd88f50b2a119c07c8122825b25244a0896111da0f5416486ad03920d4499440bd8292250405e88c281a3075c005866303b23fe47f890030882139c5898ffb137614ac255404980d2340c085800d0ec21c14064812900aa00140eb800b0cc60754024813f01a2019c292852b090a06d42558143026a04b409b81491fde085c7ff4149817e02ec4654137a23613a47f8412d83ae) (ReplayFast.packedGroup 6 0x29c2968a9b1ad103160eb81d90576075406a80eb0422034c74e82171d3d029e03f8117022622ac03d804b001a00140eb866303b607641c180c5014a042429183f50d92029c39187030e7e0e7c25a854100ce1a140a280d50765029e29186630d92075c0ea818d014e0b7c0648240818b22ac1c1800d000a002c0ea81d901520f0c146840d02561c0c06286fa8257198c39e81630e7d042600685a90211029e09580a6825b161c089412b800a019c34180eb024e25b44c386ad12fd049e19880d2822f003433186250bf90426006807f0cc614ac0e985fd022503b605e895511b602e44e040eb817a0f444e040d583ae075417c40d384223aaa053c685000a019c0eb81d5014e0cc43fe9202814f1a1449e88c712da05ec4c740918caa11d42c7407d8096003c005872d0e5605d2025c07d0096001403f800d0c6202440698533089a195405380d50fc10246053804b001a18c403f800500160244089852f01d602bc0ac87e081d7003431880eb070606fa075c04b00fa0034318807f0122044c299844d014e03562ee858e81230fdc00685ab012101f600687e1000a01fc0068631009614a4069815d0f86029c00586630bbe0564283863700fa17bc363815b187a02ba04ac0950225034e08985ad01a5029e31b80a681a7035406982e5052903460eb81d90549029e00686630e8a18c444140958b4e16ac37c40698d020cc40cc89a48097012c03440918c6e1c32025c00d0c62012c0dd800503ae0754391837100ce02440df83ff02590246006804b0e0601f437980050a92003c1b2851680fb059400686310cc6305c5e1873e80970034331804b00d203ac379809107dd01a61fb806907e61c32034c8890019016e4368acc80ab07540ec8f191dfa3cbc7a589db16563a540c78ee88097012c006805506ca016c38186fe80b700340058663009601540ac81270c6201f439785a706ca0fcc0ab83c703760fdc03f81d503b21bc402d81a1051e258c16480690a4e020e226858e80d3001403281d703aa1a0429b824305e60cc4185405b828a0f1c00280650396075c00581d5031e020c055852d0a4606344d9844d04860dcc08082c100d2016c3b083288107001403281cb03ae07540ec815b051a0b5c4d9868105820b7c02d864d0bca0cc41f68f0d10fe274a02dc97312de016c4ba4055809601f41e3800d0c62003c002800b0cc61ec402a889910061cbc04183f30e8a058426683830155020e684800c80fb012c006866301a21bec1f7805580fe0f941da8952809700140068631001e002c02580a900aa045403e8701001a01fc33185a70226135455286fb0a861fba03ec0550016001402580a704ce02a4258807b037601941fb800d0c62198c0ea81d902b60f141c1828d05820b7c16b868500fa169c39786f108121354291844d0d9206fc16384b5031605ec131407d8d0a0014007811500ca075c0ea80ef0bca23bc4b9898712ee231c40a83510a3a2a4202ac00b000a012c053800f00aa1bcc04a83cd1079015602a863702c901563318091182e1cfa025c04b00fa02440dd800500ca042402a826707ee003c005866301da1bcc37b82ef0d0e4dac08b883d1bea1bac041852706fe09e425587b7077a24a2076c00d009601f404881bb07ee002c331873f0e8603b438186f90ca60584078c5270a5a12aa076c70305dd02460ed81d90fbd01f602a800f000a07540ec811500fa03bc1bf8091218e09dc84f407d801a18c403f85a7022601f4002800f022a012c0dd83f70cc60bbc37887030e7e1cf42cf82cb02c101f6025800d0c6201fc005866300fa169c08985270a5a12ac0b080ed0df61d541b48c170e8903b60068663001618c403f85a7022614b429384ab02c21bc43f7407d800a003c08a805504ce0034318807f01de1bfc1bf85ab15da020a02ac1d503b20a3c02a804b0376001403283f7001a18c403f800f132a2664464891b02660d442d1851f00fa04244b582d101da03a44a693c10b4e020c089852d0dea0bba076c96b060e266407880ed13461bd434389ad0cde1922078c1db03aa07647588eb91d663adc5958ec280fb246c007800503ae076c0ea81d9022a0adc4c98eb51d723acc75b8cf507560cd417683112659015602581bb07ee003431881d503b223ec0b48901117e147c475800500ca072c03e80f1021223bc326834f00a9042603f800f000a075c0ea836707ce08fc41e86f5129903c645f88eb00fa099c0028065001e045447c834b0c9a23bc078936507fa06fa078c1db03b2101c16c836910aa23f41768fa2809706ec002806507ee003c0eb81d5028a080c39180eb022a012c47d88bf11d623e41a683ab0312099c166807d06961934477812b047e090c16c890d0cce23d43b883d5030a042407786f101e1062602581d503b205a614788f08097001400781bb040603ac08a800d00ca0fdc025840b02ca1bc407781d703aa076438f828f048618144b540eb801a1bcc3818164809718c403f85ab02261434391800500ca072c02589d713a6247c46683dd06a201f402accef00a9012e3918145000a0194145804b124e01f4469404b8c6201fc2d5811304ce020c291852d07520d5c002800f022a14340e584950b4603ac025807d08ae119c4958935066a1c0c30f893a81d70ea40a288c111c6236c07587710942086c0b488df0bd6)) (q (ReplayFast.packedGroup 6 0x44c06580f11395032e03f81130016198c35a8991000a032c4e0881b0a5226fc46580ab0d3602040e340cb80fe044c005866309ca12ac041c52b0105026e025817b1282018c4c88169001a0624323860f0c5a18bc4e089d107be1a844e584b5059e144c3af88b90f36221436f86670136196c34d89be8137075c0ea8243007e056408b864709be01ec06588cb05ca026c12083fd028d0626031817b132205a4025807f02260624299852f0a6a14a44df89cb1382113434d81918322066495d84eb255d066627684e9258906460ea81d9031a409a0c4c941132207540ec818909c214ac4e080ed089a0634814902109ce407a0c6c18d208209b4834418d831a09b482584e72085063645e907c8313232c4c8800503ae002c0ea80ab137e061421c847f08fa090a0c2c0810f6e02cc7b0417b827e05a6006807f03ae198c0ea876102d218b408985270d8e0b64966824102ba06b20b4c76100fe198c365817b022605a407a417b8cc61b1436581d703aa1eec9668b3e82eb07140e488ec82d3075c0ec83e306b105962d3893282c71cb44ba41618c5a18bc362415b8a4e1b2a0a3c04b001a003c00581db03b218940a34159822e0eec07a4147828e03d20abc1db009e266a0a1c1d703b20f447aa82a11ead04ee8e9829f238904ce13b826b24f104a649f80b9119101f60eb81d503b201f481441078b5214cc08940f5801a198c3128a9681df16ac3864099936a277c05f8944812b003c002811d044203bc0eb90bb006a3faa031c00d00fe198c4558063013a026404a85a90a6603d206cc94913f202fc4db409580c60b840ea81d901b2025408381a3080a0a32083c8ab00c6026406c80cf012a041c025800d00fe003c005866303b607642d681130c4a18bc08b874502da0f149a2870c820f003403f800f000a1c8c2d581a30226045c1d28220812b22ac03180d9019e027404c800d00fe198c04a86810b5603d608986250c5e1bf43a240959156018c06c80cf001a01fc0ad81170129036603180f51126075c0ec80d9057503d600288ab00c6027421c82e10096075c33181d5091a035c08380f50d0a14a422686c901aa26ec4e5896d167619b44d281b5026503561e880d5021325fc05f893c820f001404e843901320b840eb866303aa123406b85290322113436480a5017a26ec4e08ba501ea25b434280d30432267a07ac1d703aa090c07a87230d0102f622681d703b2024405e810708b640bc150903e820f075c0ec90310542410205eca2d0d5a287a052d03b007a41aa048c1d703b23a841508e9e80c7029400680630b5200142d680650b56169c0ec80910d0e0f240838109017a049a084cf19053e3aaa083c00d00c616b42d4800500ca02441e485ab0d0e075c7868127001a018c2d585a7017b056c37c40a5801a018c2d480050b5a01942d5865503ae041c0848091017a1a1c1e480a51e190426002806503ae042434383c902523c32084c00500ca075c0ea813a820f003403185a9000a16b403286550b56075c0ea8109020e04ee16f82430dce1a02083c129020d04ae1f48a1082531a1c05382d70dd2049e198817a8213003403185a9000a16b403285ab012202f408480a5814a029c19886bd01b1042600680630b5a16a40028065012216ac083c6870792001403280351d5502f600680630b5216ac00285ad00ca0244343804b09ca03644b680bd014e034a06cc1d70cc607641fa824d0ece056c36240a793762734337896c814b25fc4b686bd02f502462d485ab03ae075412180f50d02101406c407da0320a8480b405d83720172031c063014e0f140ad81d503b20a3416f818280c7029c1e281d503b2018c16f828c80c70e0c0958109014e0f140ad88ab0096003400780050016198c0ed81d9082a049c062806700c601f404880a503a605b46fe409182561054053815b0212049c45583c500960314002806700c601f425a800b00f6003403f866303b6076405484ab0122044c30786250e8a15040a2818f0bb6213c062803f0252041c3ca8ced027627044aa80b9150104ee0eb81d5017a2e940d3907a8253075c465814311b5041e09485150a422942048c00b000a22ac0548415014e056c1e2806700c601f400680910276041c2ed86f10e19050e46781ff017a2e9209dc00500ce11d42868663001612ac05484b508a6018c01f804b00f601fc00781d703b60764968854f073a1aa42a2813b02020d24160814303e207143b8815702521e543cd88b302fa280c4f883771431055e0ed88cd0ca2086c20c4091800a019c23a8af280fb003403f800f000a002c317872b00fa044c29580a9033a0244083854e824f012c006807f000a0574316806702260354291812702ae08441e888cb009a26ea0abc0050872075c0ea813306621bc40a6896111c6290c5168a7714b2188c4cf876b0b3610fc232414d8cda0ce451a413383ae034c01a8f0c824f01fc006862d0226143406a815d0016198c39587030d6a049c15f83d1087e272c46589bb139a01341ae85a1081d04ae053815b03ae07641c183f511fd042605383c502b622ac03d81d503b2231c08482d7051904264c3852105aa012c49e896d0172031c3ca88b319da0424396872b12ea261430b814d1501042699c817d131903ae0eb81d9206e41ec1509046814f22ac03f8005001607540ec81170226) (q (ReplayFast.packedGroup 6 0x18c006807f000a075c00581d902ba18b408985290a4e148c055806701720aec4b68991137e272c465869b010204da05cc0050a4610e429386850a52019c00580ab09f213dc05c896b133223244d5899d134a013433681ab1e9502e6002800b0156026e0ea81d9006e23ca04cc05700a6018c006807f000a002c0ea809b02ba18b408985290a4e148c05580670d0a10e405c84f909ee026403e40b98a4e1a14002852900ce075c0ec82bb12da272c4dd866d01a5026e02b8063001a026c05c805d0c5e075c0ea81d90576264425a902920fa09b4825405d80ae014c031804b001a01fc00281d703b2044c02e852b0a5e019c34280c5057625b202ec663001612ac03f81d703b20aec4c889c1137e272c34d8191199a113423a810700b902e604d805700a6018c03f800503ae002c33181d90172044c29a81250a6214b421c84ab0576017205cc09b00ae018c025800d00fe002c33181db03aa0764323860f0c4a18bc08b80f502b21ad497386e7132225044e089d107fe0b0417483df073a232c0a28515036e1f243cd80c700f6137c04cc0910131026e006807f03ae198c0ec809b0da614b408980b901e9026e029800d00fe075c33181d90136044c07a81610173017c052c3e30f81026e031809b0da5024629f826b0121026e331800b095600140ec81250a6214d4371844d087202ac04c80bf00fa020c048c26d1ec101f60eb81d512d626640698211133d0176002800b015625b44c889bf0572232a02bc663052e026c99a800b052e026c02b805300c6003403f866303b201f404881130c4a18bc08b80f502b21ad402e80a5096a41c483e904b04da268409a899c814b056408b8063000a002c37383ff1536051c06584db17a9017614b806300fe003c00281db03aa076426f84d926860294217805d096a342c37283ff081a0ba433c839d12e21bfa02ec35300b90296002936b0de21a1c59e812701d50246025809b00ae01f40298063000a076432380910a5a14ac2978685089a019c062896b12fe261c041818d0d5a10247b14091800a075c00586630956024405580cf0a6614d42268439017a0292048c07d052e00140eb80cb0192026421c847f08fa0244150845301d61f4481c409b80ae0a5c02980630096003403f800f000a002c0ae862d022614a4293852301561a1421c809b00ba03ac0658127082602e43818353029a4ce205fc1d5203a14fc80f8e9d08b6266204cc1d503b24064821904908663d5a02bc2970096003403f866300ae017c08980990137149c47f40998cc61b2429a80ec80bf18b431786ca80af0f44031800d00fe002c331805700be18b431286b50b1a041202fc057053e03c41e88063009601fc0eb8113248e09b449f8129017e14a44d0405781e20f4414b805300c6012c03f80050016076402b811300be14a429180ab025204cc1fc405f83b203dc07883d1052e03b408485330a6a085c342927680af076407b80f107a20a5c031804b001a18b407a810903fe085406c8f1b00ae24fc05f89a080af03b40ec813307f2077c04c80cd0c95014e031804b001a01fc005866303b2083c0b4809b052e015c323860f0c5a189431780f50d6a0dd435084b500a603b417280d700be1134082803724cd041607881d7053e491c91e923904da13a44d0405383b201740eb807d20fa412c81d8d7f04da0a7414c825113621f940298b4c80af026c0b4800f03ae002c0ec805d00ae104c08283530d1e0a843769034820b003c005841300ba075c0ec83d1020a1bb493a41058dda2112078c3d103ae07540ec813a80af012c04d807f0226018c0b4800d000a002c0ea81d900ae05742948523015610e4065812907a2048c099920504e2474a065c29703b201f406481430106267410e84bd098a4172041c26b04ee412202bc0830096026c14b807f0226018c0b4800d000a002c02b8453020e14ac07680ab00fa03240a186ad134219440408a38819341f4838843307f1015e041804b013601fc089806302d2076422680570192064434d80cb052e03b405f852f12a10326025806302d2026c03f81130106015c14b81d703b2032407683d10a5e28e434d9279053e491a064c04b00c605a404d807f0226020c02b81d703b203242978a390d3640e482482a120f903260b4809b00fe044c226800d00c6020c07886cd00ba00140eb81db03aa076429b83b909ba163c0c28243019205ec032824112c604140cb83ff073a129c31d41858d9a06b20bdc00503ae07541218bc900c903c622685710b1d015e226805d127e26644d080bf0d5a41c483e906b01e214bc464805720c615c41a9405788b6116402b40f1800a10e44ce84b720c5020e025809b052e01fc089806302d2003400281d70016076404180f102f619f429385350872113407680ab00fa06144ce89a1043a121c5d28143054210cc821418583b206344aa8a39030a236a0bdc07f000a002c4b089ab148605ec0ae8529087202ac0c288e282f7075c0ea81d914a202fc03e818d089a11cc23a824281e30a5c0ec84e10a5a14ac2978a511356113407680cb831a01f2041c06300fe044c04d816900960034007800b0cc6104c35a80b91036020a05cc07f000a002c33184ab02ba14a42938439015625844d588e3148602e40408143090d026e031800d00fe003c005866302f6026c20986b50baa) (ReplayFast.packedGroup 6 0x12dc3524169863e0c0a0b2cc510e99058e3aa86fa82c320342d7811282b309b40f140a1a5be12dc61c4001800600041cc8b050fba177c050817282af01d4071841282a71774035414d800a4cba0a3c7d70fda1ef20a1c4b91902348209fc015024904ee20b819a8273208c7384137914e0c0209ac3e3124a0e7204ec09d0f0503ce3d2817901e504ce2d4858e825308ac104412780da1e2a092c41f11ed048e1388b40823712f40bc8b80823315842c2854a822f11b42c1844e822330c45f0410b806644d207cc02d1fe903de07c803901ed03e607c8ff1005e3a6a07cc035006603e2084c0391961041e2368bd0820b0db460d40f980563b2a07bc033005a3a7a07ac7e918461132078c033224d03be376925881db0df40a940eb89d617043a88bba81d300cc8a040d980722c9206bc6ed2539035601c8ff681a700cc82640d196964132067c26d0eb103362758758819700e489940c98ba20442063c30d100d03162c48378817f046c08c80db10bd02f61548bf681771ddc18140b98046037418d40b58e3e060c3438531091102ae00d8cdd08e2029c3e1844c814f12cc66640a592621c4204dc0db0861026631a825e812b147c05a4081803a231203fc01b080501f6195878880d3007c2f040678032100a032c5fb1035018e00f823880bf1c7c37c83c119ad0176387862f0e19016e1be82f480af0404144823715b1015620d8bea80a712dc13692f125be16f440e882325ae21943ec8251049e1a940f281e9079e0b141d3874d06aa21da027c0030f41012e21c8abb035a1c7c32386b0807f16ac089400d801209a2005c6ed242d001600680530b4e16ac37f8057001600141d883d70d86003e1b0870c800b002c02b800d00a616ac2d386f90e8e1bfc32285a9000a195439a85ad001e0c940b2804b11260f9c1e4803e8097068c09f86bd0d0100fe18381db00b60f9c5f6812700aa3c92005c057001a014c2d585a70df21d5437f80630c8a16a400286550e6a16b42c8807f001e002c33181db03aa012c4c889cd11ea26ec1af803f137e1364271849f00f6013c19680e90f0e232c28f82cd1521013e4dd88f500fe00140ea81d906ce21b414a896d014e013c02f403f801a014c2d4804b137616b447a85a7138a16ac37f8645000a195439a807f03ae0754212803f07ae0d9c43682950b4a25b201fc00d00a6169c02589c50bda16a44dd84250b5a23d42d589cd06be03a4192817f007e013c1f3896c8097015c00680530b56169c37c8755009616b40ba86ff00c619142d480050caa1cd42c8807f001e076c0ea805d06ce0cb41f380e902ca00fc03281a305ca199c3408d0702021a9c35c83cb16e201a403383e100fa26744a88a4514922824161817d0ede025203ec07d146a29f40408a5e80fb1dac03e894f133228c4502817d058602561af83a326a901f603e896512b202061af8b3480fb1dac311817d109222dc52d935904ad01a60ba88ed1202241c588891312fa240a033c06702721e9c9c788b3113a1d6c38d8a7c80cf0d441af89fe80bb0034029858700b9017e07c8efc80bb003402985ab0b521a1c32a805d11fe1bac3d1887880bb003402985ab0b521a1c02585ad02ea169c37c80630b22195437289b3024e017449e896b12ee2624477898707b60b0c1af871b0a3a227c44d850b26720e8c0b1405d801e002c02986550c8a015c2808413001a16ac2d4868700c61b9409380050b5a01fc14a8735031601744cc815711e10176162800d00a616ac2d48127000a16b4322807f052a1a1c32a873503ae07540ec805f00d2269459d805d04da2b9a02fc00d00a616ac4d9804b0b5a05d42d386f90b5216444a78a2d146224041ed86ab06be1c6c51a889f0e5a142c1d18a0480bb075c0ea89a5036a2cea02bc00d00a616ac2d386f90eaa1d1c37f80630c8a16a400286550e6a16b4025807f0cc6113402b805d00be019c3438295091a01f436480d480fb1a1c4c889cd11ea26ec085896c80cf017c006804b00c6014c2d585a70dfe1be43a3875500ae16a432a81d70cc607541b382e50482040434086a10ece1b2a02fc00d00a6012c03185ab0b4e1bfc37c87470eaa015c0eb81d905764b34068873b0ece03ba02ec00d0096018c02986450b56169c37f86f90e8e1d5402b85a90caa16b4331805d0d021a1c43682e70d4204043b386cb03ea03ba02ec0050e6a01fc02e829506ce068a02ec44d03ae075412181d9091a01f4093904720f209b481240578b52113432280050caa1cd42d685ab03ae07540ec806500b6090c1e4805701da01f47568ea104da3a7202bc1d703aa16a42d5805b04860c1c32280050caa1cd400781db17da4b34093832d1e4a01540b2405380c6012c002800b0132019c02b805300ba14d429880ab089a026c49f89a10176232202ec05700ce0264025800d00fe198c08980f500ba017c07682e90dcd01760eb81d90149014e02b80670132014c025800d00fe075c005866303b214b44bc81130d6a18bc08b80f5187a2cf402e848d014a03b202eccc709061bc4343405780ce026402b805300c6012c006807f03ae002c33181d900ba044c312862f022e058435a82bb12da26444a089c1139603b425a89d110f6144c0be88b9110a1b7436f869b0cd626fc4e68b8f0e461bc4379809480bb019c32386d300b9019e04c805700a6))))) (q (q (q (ReplayFast.packedGroup 6 0x113441b84e5112103060b28035155200e47a88175007204248008277097a21d4417878d0f9e021c0f280c1041e1fec54f41758c0607f407b4165856e059401a80391ea105960b282a5021209d41208175006a072e01c81ca82eb171c0a28035005e05a41ba8397063201e41218ea0821309040844165848200d41238fe71ebe41b40b28b7520e905960b2907525c23ec40a841658b7e171425c8d6f1ae6156483a92e104ee1e3c3c8878d0fa621c441781e90d4605d4448830f02c9091e01c80350482091c7ae8f4f0aae360c7b0424785ca171c25c82471fb50b961208fe50aae2dd483742dd8dda3f22123c55725e105762ec86910012000c36084af048e133c2a5815d26d50b5e01c8fee85ab00d481142d1805e3bca03ac02f1529000603a80e1000106f63ee87ad09f606f4291840103450b3e06d8242859b00d4165c0391fe90b2601a84968003107c000801283370aa40cd42c7805e3bc2162c039220d0b0e01a901a833b00e4184419b833a066a160c0351d39091e2658601048d0aee23c844a85731bb47ac42b7807200d47fb42a989f617542be42a5806a2aa214ac0391ff90a1e13b8be0842309ac10881e884f700d483b41d5806a419a092c26b111d030e0378aca801f09ec07f82870dda0a1c13d81d5024a0aa415c800f052a017415c82bb0186093415d82a5056e00ec87e40c385820934771801b234609b417591a725d600942588a8301850b068d28eeb056e09348da42bb80622baa007c08d0576003c77342bb801e00b487b42b980ca43dc01680ab1dcd0aa68c690ed00ca0aa215bc01b0126159c9b58119089211fc2bc8166850f09ec0ea8125056e0ae48778287005a02ac76f42b982660aec01d82b885770d1454591a485732a3c87d42b7a1da461409982a980764622143c287232507560ea8124826704cc027856c853b17e43a0427b84f60a7409282b70d26132213dc27b053a260414e82a9230d0ade8cc803b21e10aa60928345053a45a4545919c854b00ec763429f843e15b214ec27b043e04942b686ed153a43ba094c38902510a662ab85c8852708cc583847b05262b54342427b84f6404c01990f6852b468401d90f685172bc441541d9890a0762143c03b21dd09ee13d90f10066403213dc287171609ea143c131191243ea13dcc7b21e5030e061909884f301bc134c0150025098e2e68564822f045c36b425f9056096c41142198dda45fa0ccc21922f50496092819921d5095e06e8575063e36540b44213807243e208cc1190e4236a2061d189234a2c8c8c9405f8c0611bc109400f804a106c0d0871f0ace030c02f869f19ae0cb412b800e84b709b43ec877f16ce07a212cc03921dd049601c80351fd90016002812480ab001402a4257800a14f2126c00519c1028e00280a2849300145fc412f800a04ba121c005050d090600287fe847f001412c4239800a3052116c005182508ae0028850844300149b14013800a004a0bdc26d014104c62c58130814312dc0bd855301424e8c3a383071939086601d90ea84234c449864203897231f2090c4b70241045e1cb865906050176108811704320844110805d022e080c0138323063a4d0410683e30b8508661a28202839f073c98c41ed8452086202ec1170406088402e82110266467c01b901082670d1420d820b175602ac661824918ba0dbc39b82fe80bb088410881170a72024c11582030e3e0d14568805d15e604cc0f686ee84571c7c65f822b109608c42c6822d0436100402f422b9996082456a8cd48443466c08b821f042215b4101421b8b120404508820c843308240c1871f03e20b7435b8d3080c30cac2e5824500c202fa10ac32b0aea335c5624211842245f2109c0050e3e2b8c343836306ce1c3429e8c9c817f009c2ba80bf180d084601c90f484071bb48ca40fb803208f407d8d9308d21e720ffc019008107c600284a483c700645494117a1ea045c01d919e816b019c1148afd016906b600d81e0822f46a40f1919b00cb162c0d68393022e019422841e3a352162c8d68131811604c20efc58b0c721dd438a41db800a1074045801283b30824973818283af044c1098810827f001409f41d5a1d2075476e81d722ce1bb48b781d9007620148b541d9a2e200ec8b5858b19ba022c8b441d790ae43a48b7856d043e45a4055803b22d5075601690e883a71bb4833403f8c4a00fa0e5c6ed1fe907263168112838f00d483641c5806a404a0dfc0311e0505661578f33068a08341058857052e083c79681bf263a0bfc008830726923cc478981c502b23cbc1148ef4837f0d140df888b060107160eb86ed1e3a0d141068297060a1ffc7708f2b01d63a920dfc2fd05f6076c1a083850022082c5d4866502021cc413d414b8a4a052a0ddc005150d06e6498870a836f0cbc4af41b58d9e0a8409141ad8ace152a0d5c25b21a906460c88fd504d647fa0c8c27103223e3a096c58d0259069e21e81d326d5068e001936a83430014332419d899e2ba20cdcb0d0302157a09cc839027106660198c1c832f4114019912c81231314048418d898a06320c8c27704da3eaa0c6cae10851062e019905e83130014346841f0cc902469a88688810702447ab8083203105661368cbb02b106161118225020105fe111822509fa0c9c080417d84d61f643bf8c3282f7335c338869e82eb) (ReplayFast.packedGroup 6 0x1f943e781e9060e0c34871801705da17c207ac0ab0dda07140c880f5026a084c10c806501f608fc17984b900ca00d46079075036a41da11fc06501f63f4c7af8fd5096e02f41248fd6843303ec03282ab083a04bc80991af236212dc05e8c0f2365084e10c80f4838b03d40c881c5026a084c37680650556107410c801901f6004c03992708433019416a4213851e084a0e2c19101ea08640e286ed083a01941558019002601cc8228065181e0c620e2c0f5026a1bb403281c4843303d403286ed05a9064607a80650dda08fa07ac0f503220b2c10c86ed083a0194155812f1f3a12e40a69243248209c40d99034843303d409a806504310b2e07a86ed083a01949a4920e851f03ec007419181ea0194376922881eb1bb409a8067001e019420e831b055604bc14982cb1f1e47f425c9349029a473c90091ff01ea064426e828f08690b2e09a8067001e0c6c20e8065055604bc1658cfd188a01947ea42cb80ca1074165431b80ce01948f384c90d161a4c14992ab24b24a9c954826d019a417a139c5d10701062e0c5844c835301cc0d484bf045e225455b884e8317006462f82270ab504d60c5813504e50a5690680672399090e913806723c9062e376818a838f01940e3418b826a0194836803322ad04d6055813482471b3c091413584860a540c58c0f01f6019c09a841d006a487c910922301d60d6c153920685f7019c90b42958dda090e121806505f60a5481a42fb806a0bea18cd27324ea0c4625b80bd8d9e02f217dc06516c5090e033818b8316090c17d86ed203600d48dc42fb80ca0ae616a91c08487013c12186ed05f5090e027806516e5062e0c5824304f31bb4184424380ca2c6a0c5c29303161074121814d043e1bb420e8279006644fc89d85c1105e44f443584b719fa2f84192912484f3087c376841d20b2415482b84b7196633f43678871207a1a8c13c82770571090e0c58065083a090c67e82cba692065a121c0650485062e0c586ed01a1062e032818b228904a61c882b30251090e6419160843b12dc5f041f99bca0dea0f6c27104ee46da0efc02d1e0506e606f8656820b3c9466f8f268107041499d406580ca020a0a5c077048504d6165902c810709040418805026a00cc82e808b20dd04d68a1808b22b502b60e0889707f61422041c0ad010601947fb8cd9200104c665a8bcb03f5031e65a8b6b03f502be19081f8810700e404140ad806a020a052c26d0199020e0ef814b09261074188858b100a29fc0328ca1015a4d24681800901be05340d08c2b1246046418c80a509b206e42a58c19068e1bc4033874106ea254c09a8541015e082410780c7010607b4098901d265a40fa0f6c49300ca328427281ed043a4bda063c41d029a4d2405684930b16340c65081a10632248c0328119185602940dc854b0de21d0409a8209041e20140048a7f068e150426c80df12a602bc2a98713018e0c6c0988b4a818f02b4249858b00ca3064033800f089e114c20e8ca109ca201406f9349065a04c4063867710d220dc01988911eed031e86c8fc323d2031c92d432d8b1601942278453065a19dc4348821006610ac8a4432d80664592194c033187d0c9613c82771ee90c6e019913c863318cc35f850686230c440328805205e022c81c43118b1600cc188849122410c4601980f719ba445a125c01f0081052e44684930b1632840dd844f1856052c60f41ed883a4d242d8412781b6049a05ac1ed016906e62c581b88323092c0c842d385a61f8a08cc561023102fe05f85ca842b0854030c0610219037606e8aae82d303740b440998a520262027c1dd009d0c3e80b830b806643fa184d01b05fb00cc88142fba05a00cc88a42f985f23a8c0198ecc85f300ac07c42d5809e0b52160c02f05810bd63769022813f038c04f42f38072457a177c02f1e7d0bb626292be85cf022c8b042e5a4ae022c93642cd990e11dc0c142b784d612e49d14275807244d2134c14d1db5095e01780391da9091e3768f3e847f00e48a241258fda1f5c09241cb805e3cb20a9c5fb09b1012e241801b0095013e01a8241009e003c0a980e3052a00d4120804f001e054c07081ca845b3aec0128f3682eb053479e4153807a00d4120804f001e05d4554803902a63ff210bc3072745049e1cd81271909084600e823e82eb1bb40ba41279146049c2eb889482eb0b3401a803d00720904027800f125a3fcc10b8b05060e00bc150821100d63d848348ead00da0422035d31519f1013e01e806b009e00d40ba8039042f3fe4124900282eb05d401c8da71fe6111c800417580723ffa06ac6ed20d9013e01e806b009e00d406a8039101205d41868b2b200105d67fc8a4b1fe5035607282ca809f00f4035803502ea2aa402780d482eb087c01a9067022f022c83a40758066453a035c03d005e00d4555803500d62aa408b807480d700d403a806b1551056e345876102b623fa087c421034101ae210810f00d5059625c8886821f006c3cb801280d701ac2c58479021e153208bc58b1099030612b822c80eb00f413a80c1048200d40b28aa902ea01bc084811700e905d60ba81fd00723fdc100c0ab01ed05d60ba8bcd105e20e43e7877f007208047f94175807240020b2c0391ff5042620e8268818309040b280c1006a419c83690751ebe00bc75484710c0641cc10b8cb70fae)) (q (ReplayFast.packedGroup 6 0x106c01580ef020e06b4094d2b102174ad49598151019d041e79c8f3b019a05d2077d2ad035a3cd2064c06501921114376808920d903260328a1701921bb4044802b1e7d0166791821f1e3900a6014805901ab042c82740598052064402c80c380920be202cc05905f100a601480c301aa000c004806511aa03bc03281b5000600243488acf098613ec11a81611075030e6d380298052075c03282f500ca030c045818900664442061c6ed035100a60148445018603561619040818701940da4029818603540148107033500a606180d5058a06c40d7802908f212fc0c083890eaa2db202cc1b109ea06bc154869308f212fc0c08c43022500a60d782ad0f0201dc02c802881ab030c094812f00ca0352094c0c3019200ac032812f048d030e04982c5102e030c0e940d7805600cc76840c381ae030c4f7813f05b9030e06b813b059e0b740378285018632b40948d85061a1bb40aa4129856604a41324155857e27840a8cca520cd04ee21080c31eb600cc7bc40d7888a04ec06b869305aa003c64281550736099c25f822f0eaa1d0c31485bb0f56082c10781e50fae20dc0a88d8485ab3614167830d1732155c5ca92b2859f1bb486e413b80f6027c4f782d502760b3c86a830d02f20c4494d807b18ba137494f8cf104ee12f45994311a53601ec26e929f097a2d0a167c9ef06360c6418382cf06220c86019915286373f8c832830d062241a218cc2d5059e0c64186803321110c6625c809f00f604ec4f7831100f6437c26e8b9686232d7409c42f380563b42176c5df0f5a05b431a89ae836b1bb40da42c5858a0bb4376819685db0b1417682f302960c440a58033005a2a62188c3110dda3ff2188c02b061f1bb476a414b82960122179c30f03a70bcc0e9430f802e1e046c242fd80563cda17dc02b1e690bb609782c505da1bb463c42f380561bb479b42ed8dda453a16ac09f13de003a167c06513de4194165c03322990b16032881720820194161c03322510b06019802d1d4d068e01d8f7482cf000c2b392eb0892068c2bc852b02cd0ae601d908b061a2ca48ad42a389ce2f7214dc0311d9d0a5612d81388527022c8fa428f811249fa143d125005a3c4213cc02d226509ce25b828a82fb05f425c8b9a82cb05f40b2425989ce224210cc02d1e3d084e78f802d226907660459200836b493c0449268835306cc8ed41599e5200b489f41378466076464340a788ba1f42045c08b00ca2ac410c808b10ae06d2045c1590572056405391e7042606d41a2808b026d067601c910082b306741098259014e05640d481b5061e0a4c1a2856d060a083410f800f052e47ac80e80eb23d106a613981b482b30b0405381b502b206a477741598ada087c0ac802d220909ce8df829f23c9029e353821304b209cc00d847119ba029c509844c84e703dc0da8133042509660da821304871a4411fc41d1985022e04591fe84330b148de41b5836a0194109cab103af407c0e3c033220d071607181ac836b09e458d405988960a142c38da70b1201620d9c08923ed06a6017802d21fd025e010809683271224377418b8836109a0a1c4d100424baa09ac02100da135c0c9412f8dda0222049c6930125015606d805481eb1074115408989260bac04440d99e8e00b48b0408980920222069cf0b005a4472044c08900560194065c02d1ff902260328ed500663aa202ecf17005a44b2024c0bd01ea41442ce806701ea02f48ec804f00ca03d405e928f0092087c044404981ea02f4065924d083a04d402e812f1f6a4764032928f24364a440248089815649f2024c26b02fa2c9c262882310e61e443528089085a155c02440cb81ea02f48ec80cb009e486a065c135017a06a402e40bd8156034407a8135017a036410f8332817b050c06880f5083a02f406580d3025e03ec0c581b3006a41520d9c4b9006a303c82c81b520ad062e7dc8f59181e3eec1888fbc81a7034407a813504b102f609a80f501a2050c20e8019002603ec069818b025e01cc7d19251207a12e46079253017a49520c5c0f5026a1c5c8c2414381ea034402782c281a302ac07a818b01a2050c10f82fa8287034407a8135083a050c17d81c5025e019c7cb902d0972303c91181b304e248820e2c06722ed050e20e80d10032004c07a813500ce45dc039920681a74644039924881a3062c068821f01ea04d4592821f01a503460e2841d026a003c09780f501a2485c7008dff205a46e47cb826b028612e463e87d70fda07a43cf825106aa0a6c15183a11015034620e812f01a2071c0eb901b19fa415a0ebcc4505f9071e7c38cfd1f75071609a800f031603d40e28479038e31940eb839b04e5071e0e381a92059071e03982cf083a04bc0d492171f2e42c4911855709d62f720d4c6930351071607a8191a07a00cc892418b81ea019490e927f00ce03d409a8065232e10740c58fb70b0204ba0c5c06501ea476c0c58c45249d062e25c806501ea476c09a91970cba4a6463e887105264a54143929681eb02ac37680f5038e03240ee813501ea017420e81c5025e06443768065254648ec7e8818b18be114c14b8091257d071603282ab0485064600c81dd083a004c0398294819302ac376813501ea017403292a323ee292c9348191258211e463281d70ea603220c8c065083a0aac097906d00ca3f4413582ab1992) (q (ReplayFast.packedGroup 6 0xe3409a40638262108c075805b03fa018c07b413180b603ac09892dd00c70c740a3801900c6050c65181fb0efa073464b86fb26821c84382829d0aed04c609880ab021504c618e8b21004e02ec0fe8131062a0cf41b787371151051e1c6834305fd02ee00380110175050e1898b7e82730c4c11d8cb4826b0d0c98e4117804e031c1df810397122efc21e40eb83c600f401c802f00ca3b4206fcb7918ae046a057c23d059a040a034c27f03ee0b6412e405b80b6098c4b185cb01be0f0c0cf808f01d5016e120803d00b602e413a80490591016e09a832b0b9600f407f86ed0272050c02d8069028e292c26e92b3256a12dc0a6811713ba09541788a0a80b7050c3768139026a172c133803d01fe05446079263256602bc02d41518dda09ea0a1c1430dda00f452581d4828f1a4c0f880ae828703fc05c803d0b96043409a86ed0272050c150820f04ce4c343f387db040a0cbc3f2886b028e0544024825682a34acc10e92b0828f0cac0578c9d0e3e07c4394870c82871bb46a0413b85be0a443be8405040d04e601e80b901fe4a7402481ca826b00f405c8139250e00bc09a4139807a02e437692ad00920bba06fc0df0ad6236209ac0491e4104a609f804882470a240fb405b896e048c02d8b7c82470a5c08b40af821a08dc11e832b015e335c38f81230ade1ebc3b0870d00fa345417b412399ae1c7c2b7816302021d9460f8af3032503fe012804f02460904094813501fe03045a982d081ff1bb407f4135a3de1bb406091d6826705349464129809e2ac4091c1fd0429045e47f815b16a101862ba80611589042e01e82a4820f108c0fc40ff80ca06ca07cc64f026903c601d82c081db2ac414940d189260342075c421037102fe19580be81d300848e0409383ba024a05ec493017902be11d80ae81ab0194155403f83ba00fa066c0cd00420b5c80b40cd804200d418540c3872e05a2046c68911421c9a010c0c3011a00fc01081331565030e010808d026600fc55881c6811b023401f80210186215c81140c3811a00fc01b8033014b442c0329106811b00fc010808d053e4072046c033053e441201fc02110ae02940468abf011a029401f8021022e15b2046c0370066029401f914f05ce0232052c03f043e02362b68020807f00fc0468aad006e023201fc03f055e008201fc08d087e008407f83451756083415e83f107c62ae438682ff15e62a8c01f86f30e81023604680a520b6008420d934920d22a3c82040a5811a0084061823f068a1a4c5609060813f18ac0e0408d80420abc010809f011a03a40528033151e4522052c0f1083a1a4c661408d811a030c06b409f813e02940748021019a4a9c95592a309d6292c92c80cf2551033606680332296450c8a384eb019e4522066c41d060a0d142b69349001e0834172925b24ba497c14b80ea814b030c0668033229a45548a880a522a5033620d8033269244a2061c1330041027e010818b048603a2010c02101262ac204bc4bd165d024e06a80cd0376033404b80930186008407680e30fee055c04f92d10aa62ab45c680f902ca0a547b040f9a0960a8c7ab40ed819a025c04980c300422ab4120800f01da2e34085800301be03e4119895f160e08c4492873b027903e607c8ab5020e12dc12f410b820e04dc09c80f8820f00ec80040f9a08e412c139904881db205c066c0970042033457740938126035604b8aef0041024e1268097019a030c04980210036159c0f0936b090200ec0b390028127033406181c50186033404b80210036024c06a800f208600941be82b881ab07840a1815c819b008404b86ed15790326274845b1935030e04b8021007602de0188e9a812f00dc01040878836025a014c277098a021a010c02900420c2202dc4e5175e2d02014c02101aa0084014805b20ae02dc8268cfd088a414205bc0ab00d703e4751405b8042016c24980c280b7285c024802b1e41011626280ee804303240eb8445019200a401086ed20ce011406f80e31fc6003c1868b2b20d10116376906720ca016c00785dd25a2258c9a185531fc6416c18682b71eb61fdc75380450fae2c8c834405ba0d22f4c3f287cf16463f8c012813920b5008622280c900520084376805b028a00cc6c4405b8dda34ec007837d059602dc07680cd054e00cc1298d8d0fd60c3401587f900d6016c0db8f3a81db34ec05b80cd09d600cc0919150819b43845a292ba816f037c03a402181921bb401080b700ea06ec09b40b78192035a010c0b7088a032401486ed019a008407681070fee01d2083c68b021e0bf2076c24d001e01d40768139064103b6007929f17a61fb43f291410f6a1f3c0768b230b7606aa010c0cd0dda02dc0648029020e00843fb8128804300a40648445016e1bb40668021001e042c01991508217042c09d92a1257604e65e9877f027104ee27580330247033c8a9410780563cf479c84eb019e3cea010c02103c204a2066c44501920b2a05bc445019200a437680cd016e3f247e38fbf052a3f3205bc02901920334222826b0596051c3c88033228212e40be80b7010d03be1538122819b1114064802901de3f1c066808d00563a42066cfcb0d3a3f34066824d1f9d03be3768445019200a4077808d049a0bec083830d04d607a401587d31e761acc79e4107805608b2077c6ed00521114064824d04d6) (ReplayFast.packedGroup 6 0x4414027911681cb087c01080f5156203e401e911301ca2ee41868b2b224103e607a803d020103d602580ad2266087c5aa80e0815b006c02580ad01fe039c0a281fd1afa00bc02786ed177903760288223044a05d423580dd002205340258083017e039c0af80f50b121c143aa874081eb083415e83f10e821c443a9812c815b00440a680f501fa369c120804b000602b408186ed225a458488e916309a6457c03f8ed501f200c48a740f98d9e05d40288453041e3ff407c86748207012c12080ad002205346d38003227a44946be913f09a644ec367832300a2083c11180bf0e2619cc7fa80f98d66219a05fc21b064e058a041c07f017e09142db8082815b44dc3768110801b013c558400980a2019402580e70012255c1c381848013012c024805100ca039c06e8225001a000c004864301f230ac22880ad02de0654081400981ba05d4235846d0006044c093816f00120a0414181028013000c00481fb04ba1fcc1588062824f18d4318845081bb05d4235846d00062c0406e411b82ae4452088c01b22ad042e0e18281071d02de14080c4813b027405b40fd804243fa07ac04b03ba0084230911c81cb43ac071911c81c344e4032913481af44cc8a086ed00ca4512025cda702d203b407a884701c203d4076819901ea03b4085804b05d603b401d845e8097039407680110076035c7b98111029a052c0b9912309ce448407e804b1562447c067807c822303b401d815a81af00ec06b80ed0222056c0b94111a24203ee2e3811b097a2f1a06dc0db222d03d606b821f01da0604100911681cb035c10f80ed014d036e0168f0481af03b40728169223a000c004802d00763c2c91980ab2452076c92040a982c20082045c08b029a474a053c181222d0226044921c813f124c024812f0245027601b80d6813703a403291bc8103487410f921680b70fec1f5850880a706447028e070aae30248de892d2416014c91b40258302420a00dc0250102006c975805b0042344c11383230139016e02d809981e201940a14081810203c403286d48103159c032841b004232f457e8c0708760464517405b80ca016a036c0311d1501560769218803b015400e86d100da177c07d815280db03d406d823901da01b40c780db02da007407d86d10102084404d8021024e31bc066809f071606bc16d82e90456198404c8c410d921a7c053409f80da063c06d816d003a03ec36886010ade044c26c86350f59007604d81270292063c03680db05da01540c7806d01b631bc108812701360084133809f06ea03b400e84b102e604442dd89af0c8602a426c401d8152063c03680db003a06b420840a98422026c0108c6f031e01b406d809f076e049c076837504ce191c4d785bb0bbe05cc08884b101520a32088c7cd03cd029e03e819b014d026e0d7818f003a036c195810d01360db43df40fb810214bc36840a7a41e490478592332486029c91f40a9831e01b400e80a905c21b4202fc17300f603ec857805f236e172c05c832b021a02f409d405f80be484425c807b0dda481c63792130362067c8ba9215022221d207dc1730972155c97885c70dda45d4903921318122c140f6821702b9017e03d80fb02ba09040b9805f0366482207dc0fb1e0200b488941b3a426067c05041b1a226092440f41af81b606b6036801483572c0423141a9830244820d3c2030249067e5a7826d06d502ee05c80ba82e7060488d416b806e01f200ac01502fa004a04fc173013e05aa0c5c18b2475066e376841d083e481c90d921909d2488c15389c28327064c91884eb2471064e27684e9247906463769218831712dc920417d82fa03b403e841d02850606019803900f905f6033802082d300840b4833b068a0c0410582ff000622040fd4169863a00820a3c943184e141c32281c9183103763dc8653034d032e0658ea88187123c21d407d818601f481740c3828e06040558e9e80fb01f4120903280fb05f481a886f02fa40d40c58fdf02d2037463780c306ea01f4803902b019a171c3bd90388317062c0be90350aae087c6a98d5706060c7406690391b06014c803892d2055062e0be90350aae0e648038d83207106060168ff082ff215c076817d80ca051a078c06501da03c4010814681e303b4032814700ce019405bc0f1016e3fe20bac1cf0041018e00f832302fe018a09ed23704ee3e6a04ec09d0279059e0188ed282cb007c2694161804e0c8c18e83410b860d149a0415d804246da0adc691088606820abd11900ca1bb488e4155857601220a8d119005a3c1a0a5c03115fd01560368054828f40c401d8ff0828700dc019911882532be491940778126040409a807702473c0c015902c80ef488c02480770246485a03bc0490d2a01dc23c81b109ea13ec089880d00ca487410f812902963e5c8588557244209dc2628c1127461b3c1838cd7243d04d60808b472431048e23c819a823f0194044923a8217446401990308203205c3768b7281db013c075c02f0199016e027802f049a03b2017c241005e016c085804900ca1bb412b402f8216016c024802f00b600e47664069859a07da02dc05b0d260e5c075831d06064d0443e800900060fa4034827d194503ae18b82811a49018e00f812280b7018c075805b01770c7464e8cd7023e02ec0a3875503421cc438c8315154a040411b8b208263)))) (q (q (ReplayFast.packedGroup 6 0x4a24033927b0bc61374245818d143a1b3c0994055803a00bc604805502d23e6a02ac02901360904017816902e645ec91b80b901f642ca014c00d005e48cc0338f370056419a00ec00d003a419c0068075003b007c020801d00ce1bb4109401d801a09040178173246648dc00e90b30052025c912401d805e00748bd8055042a489202ac00d005e09040b992330b8e015491a92371592024c7834055801a0904017805502ca05cc9199225246e00a485980b903210156006801f005e0154269923280ab007c0b286ed00aa04e406e80fd00ad026e01780872416003404392630dda05a4925409780860642049c00d246600440c8408781da004a039c013242100962ab802480df00b408d406d804208a413781830416321c0d08531067e0d1c0c3832705c607d4039406983fa004c0108405052201ba032c30706ea0312022c07f004100f606380e2806b023c071401b9d9a44f48998ff5019244da006c1bb010e0034032807c801b006c00680448037006c01a8087048200bc0228b9100120c740f18069012635d42738375007a48b404b8f98807b011401e806c8127205c904803d1f2901a6022922f007a3e8201ac02f010e00d402280a500d208f40df4069810e024c034803481270114052802f003e009c7cb803d242d021e0108035021e046405a4065806e011601a804500ca14e442b80a501c204dc10c407383de0692022c0b701da019488c82eb006601ca01ac01b01ae029401a80730a7200cc070403590ae029401a80ed01ae01940599235247248dc0438f9b008a01ca043c0ed010e01cc004806524720a9c91b86cf0a72026c13680cf1682139404984b1095100d605280d700ca205c03980c1006a482a060c06501ae205c0528857249502460769222807f00fc03e403d814a030401e8857010b00ec010913d00623b3431f8c5f22760a5c22c8090807b00f404288570076205c0529124816f021c052c0f10066030405280b700ce00c401b8e9a8183019403040b780ca3fe405b80650042019c17940b7806a055a059c06501da4892052c06501330084030c061154d021e0328054810b205c0524077807635f2039c06502fe413a029c64b03a1004e0398053016e004a039c007269101be1128c5d03e5014e010801382d6004a021c027008100567818af5243d004e52592370086029c04c9233002a42cc1208173049a004c8de8077010e24b47cd917b097a014a009c693246e010c053841b013248cc00a90b3048205cc01382611f3612f4029917b00e6004a029c24102e6171c0bc8875105e20d43c687b3010a053c059807c808700548598099246609040b992370053155c6c1805322f5005612081730182489400a84b7246d00561208173020245ec04c80c1244a00a47cd806f002a0542014d23310ea20bc40c85c7176e2f5c2a98029237a008c19585cb04ce03ca014c07b0f9e1e3491b813d16ae00a40f4817700860c1c24e80d08203040404c92330dda0e5490c4101813248cc18f81908183026491980c10321000e00181a6802b000c00a40ff8006049207ec0030261021e001808681f3000c11040f580060422002c003000903ce00185f081d3000c55040a38006028a073c00326790106001804081c7000c3df40dd8006324206ac00302290346001811c8027000c00940c580060c0a056c003027d024e0c98ba48103038c99d405b87fa016a030c03502850166017817280971e4c0794039848205ca008c00303fd0026125800380061bb4049400381da00e40258003243e018405680092511000e03080110096000c3d080590076015202cc00300b1018601c8093043e14e40258003250203b4040805989a6008201cc0110096024c29c8061018a087c8ea80390102019c016805880c302b406280390cce012c06880d5237248640b980610096024c29c81bd01cd035600480d10096090494340d18022012c068802101aa002604985390011034601c804b243200e4025801101a2077a062c0390096077401080ad2432012c0498539007207740108081002202ac0ef4093818a024a06ac06704310316008803301e1029603288468127029406e8039018a004404980e9042a48a406a803b01e9031602580dd00724872052c0dd0096024c052921d005e476a052c0dd0126031405680f501aa02940089229015634da049c0ad01ba012c027921d2466035404940f5a3de00bc91940a5805e0292062c04b01ce037485b802f173d029605291e6816f1c2405b81fb064e1c2406240dd815a0374010801100ce2b92072c03100ce3cb206ec0210022019c004802d01c90026010804b0106039c00480dc81cb012c79180d51e59038e0a085ad089d0026028822502160022052c02f014a006c12681d8814b024c052801b061a038c03281dd009600e40109179245a2cac09a9208815b00ec00840a581260194008804b003600ec93d409383ba008401c922903ba0084008802d00763c2c0559232807300e4008c093015a00bc0089117014a019c14d40d7806e03c2008c093005e251c04980a50062019c06b80930006134c05280111dae11641348ed909ce326a06bc0a5012609040338166814b0294049804b005e046c0338ed100563fe2052c04b01ea02b406a80d681270394056804b01ae039407a821f014a013c0ab804b0125039601080ad01ca) (ReplayFast.packedGroup 5 0x334003824100b1001e0668009000e00bc376800f002701dc00e400f887e02f40378f02801302e40038c09005e0c7400480c506ea0094001810725e210b42e3881d23023dfc96b8b78800f00bc0038173001e0034001802f063a002460480b9248203147ce917f216e0dd406f400f801a00bc0c5802f02e6003c00e800d005e05cc009881d00623c2c00b882b015e48fa00bc68b02fa0682009c00d000600bc96b8833093612642dd84e5001e007496592430d161d841c086cb06ea02c2007c00d005e0222003c02f0d2201f4606800e8007021c001802f000e00e4376803702d200e4376800300ce0be2001c003033a0572003c013000e00bc00b80390dda01b49034017801a001c05d8012800f000c003808a8027000c0098023002e0b1c0ae4013800603ac001815d0032007c009803902d21bb414340138006057401c801300e642bc7808f950aae0a6441186ed240e30249099175098a012a01cc00d032d004e006801300ba00340018013239e00bc033920e8027004c00191c9005e482437681692491004e20d80030116004c37680432249004e01980390dda004a01cc027005e1bb401bc041240d00a602882250446009c4ab80531116170a00ac12700b60702009c1692079003e01b801c80070774010804f000306a40018001014d000e00182010039000e21f80608003015c0ee826d0072000c000824102e6003c5e68837002500060018c6f000600e41368b0500020c1c0b984b7004a4e8a001c029007209b400186ed1f2e055401f8173096e05ec00a403f83ba015201cc00d007248740148241023d00e600680031f3a00e40b980ad01a500e61368013106e32cc00e8121007d004e3eb87ed03d20194128400380f6011c01c824102e6004c001809e802700340098070808f004c023805f108d011e26281dd002607b4023878f25ae21946cb8b57049e2b1c39386a3052e1b340268e370b6622b43cd8094809b0dd418382f1018a23fc048404783ba004c0f6804d008d017e009805f24290136439877f10e21e4426281dd103a10b42a9801303da1f4c0f48307085207946cb8ac704b62d5c026837502ee34b406290b11e06005c06840478fa607a40f28355098a207421486a3008e0b4a02fc00d0026483c0c4805e80e3017c907403980e200a400e80ff106e096401c4071803a1314009819f048205cc14580a100e5015e00981812225015603880f5004203da014c00d003a2be400e86ed168d007604c801d0136090401780290dda015494392191f6601b4944928b097a015c20d813301de413a02bc01d00521bb402a8fb304824a1c94584bd013609c4017921900da)) (q (ReplayFast.packedGroup 4 0x362005c41b014500263768ade800f001c0058020800f021c0038021002a020c08b8008801f008457e8067001e00b47ff4009810e05d4235846d0042009c07c8029142e01e40d5816e800f008403f80a9000e2bdc00e4007803a1bb4010803100fe003456d4005819a001c00280670139001600880cd000e00240b48003001a00140338017142e303c19f806d028e250c32a8d030aee1c1c37c80bf0e8e088c1048297011a0be437680d8802f002c0b4806700321bb400b4019801a019c749802b1ebd0046066800701ce019c008806b0dda00340654011800e033403380e7001a00cc015830f05f1003e006899a80170d1c031400599d6003c3768005010e008c086832b0646089c01e4005800a002c07480490021002e0028ca7003a00ec00d400580460014011801f0032019c005401f803a068c00180850039005e746802b1eb1003e0338023001e007400b8019001703a4040800a803310340344017801e007407481550023008c2e5832b064600d2007c00d0656300c56f400b810e008c2e5832b01aa023c01e4009819a001c00481690016003c00e800d051d003e00680e48017001c0b4800b0dda09e2005c0cd000e019c0b486ed1e3900260b4800d001209045d84009848249f2003c007019a00340179229001600bc00880da800f) (q (ReplayFast.packedGroup 3 0x344c3b287110e1a2bcc31e86f5018500260108003116a0c9c0138007041a2b640c283f102ea11ac0148711025604b43798b010e81000e0108009003a303c0438007041a000c0b84009801a0114010804300122bda001c021000607ac003820a80070084005931908a6300c003802706460a24133820d056a004400186ed0042010c0ac40038006001c1068297049e1f9c4318021161e010c590820f1806003c66f8015005a00ac80040158dda0412007c021000e2c3c0218c03001e00ac58b40118006001c1068297049e1f9c4318021161e010c590820f1806004400a8cdf0652003a00ac00d22c600b47a44011801a) (ReplayFast.packedGroup 2 0x1da00140008002800b00840ee8003800e033400280030dda010c00980050006001c37680cd005e010c0558122800f0034066802f000a000c094800d019a00bc00280030156034a001c00d001200840018ad9116a0c9c0c28007161e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34065 : (runProg 6 (evenMask 217) (s34065,get4 s34065 0) p34065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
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
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h71 h75 h114 h115 h118 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s34065 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R (R Z7063 u71 71) u75 75) u118 118),(R u65 Z20 65)⟩,⟨(R u3 Z942 3),Z4506,Z7548,(R u3 Z942 3)⟩,⟨(R u96 Z1646 96),Z5389,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z6407,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z263,Z3827,(R Z7174 u75 75),Z263⟩,⟨Z1126,Z4732,Z7691,Z1126⟩,⟨Z1859,Z5749,Z1859,Z1859⟩,⟨(R (R Z2675 u114 114) u115 115),Z6660,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z492,Z4082,(R Z7308 u75 75),Z492⟩,⟨(R Z1304 u121 121),Z4971,(R Z1304 u121 121),(R Z1304 u121 121)⟩,⟨Z2024,Z5987,Z2024,Z2024⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6806,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z680,Z4288,(R Z7418 u118 118),Z680⟩,⟨(R Z1490 u61 61),Z5203,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R Z2214 u59 59),(R Z6154 u71 71),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3331,Z6934,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7087 u71 71),(R u65 Z68 65)⟩,⟨Z1015,Z4560,(R Z7583 u118 118),Z1015⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5469,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),Z6460,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z291,Z3866,Z7204,Z291⟩,⟨Z1161,Z4761,Z7737,Z1161⟩,⟨Z1900,Z5792,Z1900,Z1900⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6736 u71 71),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u3 Z517 3),Z4142,(R (R Z7327 u75 75) u118 118),(R u3 Z517 3)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨(R u48 Z2050 48),Z6016,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z6831,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z723,Z4338,Z7454,Z723⟩,⟨(R u32 Z1520 32),Z5242,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),(R Z6244 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3417,Z6967,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3684,(R Z7109 u71 71),(R u3 Z146 3)⟩,⟨Z1037,Z4604,(R Z7613 u118 118),Z1037⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨(R u48 Z2471 48),Z6518,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z353,Z3978,Z7229,Z353⟩,⟨Z1201,Z4808,Z7799,Z1201⟩,⟨Z1941,Z5833,Z1941,Z1941⟩,⟨Z2829,Z6758,Z2829,Z2829⟩⟩,⟨⟨(R Z616 u75 75),Z4198,(R Z7353 u75 75),(R Z616 u75 75)⟩,⟨Z1397,Z5116,Z1397,Z1397⟩,⟨(R (R Z2105 u9 9) u33 33),Z6080,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z6857,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4390,Z7494,(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1558 96),Z5284,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,(R (R Z6276 u75 75) u118 118),Z2306,Z2306⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z187,Z3763,(R (R Z7132 u71 71) u118 118),Z187⟩,⟨Z1091,Z4674,Z7652,Z1091⟩,⟨Z1832,Z5582,Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6585,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,Z7261,(R u65 Z449 65)⟩,⟨(R u96 Z1241 96),Z4897,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1975 u118 118),Z5872,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2866,Z6783,Z2866,Z2866⟩⟩,⟨⟨Z653,Z4238,(R (R Z7378 u75 75) u118 118),Z653⟩,⟨(R u96 Z1440 96),Z5156,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2165 122),(R Z6128 u71 71),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u125 (R u123 Z3248 123) 125),(R (R Z6896 u71 71) u118 118),(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4440,Z7518,(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1599 96),Z5317,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z6324,Z2343,Z2343⟩,⟨Z3512,(R Z7041 u71 71),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7070 u71 71),(R u65 Z28 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4518,Z7568,(R (R Z985 u67 67) u115 115)⟩,⟨(R u96 Z1650 96),Z5409,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6416,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3831,(R Z7179 u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨Z1138,Z4737,Z7699,Z1138⟩,⟨Z1866,Z5759,Z1866,Z1866⟩,⟨(R Z2679 u115 115),Z6717,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z500,Z4098,(R Z7312 u75 75),Z500⟩,⟨Z1309,Z5050,Z1309,Z1309⟩,⟨(R Z2028 u71 71),Z5994,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u123 Z3044 123),Z6810,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z694,Z4302,Z7425,Z694⟩,⟨(R u125 Z1501 125),Z5217,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u123 Z2227 123),Z6186,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3656,(R Z7091 u71 71),Z87⟩,⟨Z1019,Z4568,Z7590,Z1019⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5473,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6470,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z295,Z3875,Z7209,Z295⟩,⟨Z1167,Z4767,(R Z7749 u118 118),Z1167⟩,⟨Z1918,Z5798,Z1918,Z1918⟩,⟨Z2795,(R Z6741 u71 71),Z2795,Z2795⟩⟩,⟨⟨Z522,Z4154,(R Z7334 u75 75),Z522⟩,⟨(R u122 Z1352 122),Z5071,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2065 112),Z6036,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u125 Z3133 125),Z6835,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z737,Z4350,Z7461,Z737⟩,⟨(R u32 Z1530 32),Z5259,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),(R Z6252 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3433,Z6974,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R (R Z7113 u71 71) u118 118),Z158⟩,⟨Z1041,Z4618,Z7633,Z1041⟩,⟨(R (R Z1786 u33 33) u51 51),Z5538,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6535,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z378,Z3990,Z7234,Z378⟩,⟨(R u32 Z1210 32),Z4827,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1950,Z5849,Z1950,Z1950⟩,⟨(R Z2836 u115 115),(R Z6765 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z622,Z4206,(R (R Z7357 u75 75) u118 118),Z622⟩,⟨(R Z1407 u75 75),Z5131,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2122,(R (R Z6106 u71 71) u75 75),Z2122,Z2122⟩,⟨(R (R Z3179 u58 58) u61 61),Z6865,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4402,Z7502,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1570,Z5293,Z1570,Z1570⟩,⟨(R Z2318 u61 61),Z6298,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3464,Z7002,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3799,(R (R Z7140 u71 71) u118 118),(R Z191 u67 67)⟩,⟨Z1099,Z4686,Z7660,Z1099⟩,⟨Z1844,Z5586,Z1844,Z1844⟩,⟨Z2645,Z6604,Z2645,Z2645⟩⟩,⟨⟨Z459,Z4046,(R Z7293 u75 75),Z459⟩,⟨(R u96 Z1247 96),Z4904,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z5895,Z1990,Z1990⟩,⟨Z2891,Z6787,Z2891,Z2891⟩⟩,⟨⟨Z660,Z4250,Z7401,Z660⟩,⟨(R u96 Z1451 96),Z5163,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,(R Z6136 u71 71),Z2171,Z2171⟩,⟨Z3264,Z6905,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4450,Z7525,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1603 96),Z5324,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R Z6332 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3521,(R (R Z7048 u71 71) u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7074 u71 71),(R u65 Z32 65)⟩,⟨Z990,Z4534,Z7572,Z990⟩,⟨(R u96 Z1654 96),Z5422,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6425,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z282,Z3854,(R (R Z7183 u75 75) u118 118),Z282⟩,⟨(R Z1145 u118 118),Z4750,(R Z7707 u118 118),(R Z1145 u118 118)⟩,⟨Z1870,Z5767,Z1870,Z1870⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6722,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z504,Z4114,(R Z7316 u75 75),Z504⟩,⟨(R Z1333 u58 58),Z5055,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2035 48),Z6002,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z6818,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z704,Z4314,Z7434,Z704⟩,⟨(R u125 Z1507 125),Z5224,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3378,(R Z6954 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3663,(R Z7098 u71 71),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1024,Z4578,Z7597,Z1024⟩,⟨Z1753,Z5478,Z1753,Z1753⟩,⟨(R u112 Z2434 112),Z6478,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z299,Z3879,Z7216,Z299⟩,⟨Z1185,Z4779,Z7776,Z1185⟩,⟨Z1924,Z5810,Z1924,Z1924⟩,⟨(R (R Z2808 u51 51) u53 53),Z6749,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z569,Z4170,(R Z7339 u75 75),Z569⟩,⟨Z1362,Z5091,Z1362,Z1362⟩,⟨(R u112 Z2073 112),Z6044,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u125 Z3140 125),(R Z6843 u118 118),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z741,Z4366,(R Z7469 u118 118),Z741⟩,⟨(R u32 Z1534 32),Z5263,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R Z6260 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3439,Z6982,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z3739,(R Z7120 u71 71),Z179⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4634,Z7637,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5555,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z6548,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z398,Z4006,Z7241,Z398⟩,⟨(R u32 Z1218 32),Z4860,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1957,Z5862,Z1957,Z1957⟩,⟨Z2843,(R Z6770 u75 75),Z2843,Z2843⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4218,(R Z7364 u75 75),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1419 32),Z5141,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2135 u121 121),(R Z6114 u71 71),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R Z3184 u58 58),(R (R Z6885 u71 71) u75 75),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4418,Z7506,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1575 32),Z5304,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 Z2331 125),Z6306,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3816,(R Z7148 u71 71),(R u65 Z227 65)⟩,⟨Z1105,Z4702,Z7667,Z1105⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨(R (R Z2649 u50 50) u51 51),Z6616,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z478,Z4062,(R Z7297 u75 75),Z478⟩,⟨(R u57 Z1261 57),Z4920,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2001,Z5956,Z2001,Z2001⟩,⟨(R u122 Z2984 122),Z6794,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z668,Z4264,(R Z7406 u118 118),Z668⟩,⟨(R u96 Z1458 96),Z5177,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2179 122),(R Z6142 u71 71),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6912 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z926,Z4466,Z7533,Z926⟩,⟨(R u96 Z1607 96),Z5368,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z6356,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3528,(R (R Z7055 u71 71) u75 75),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7083 u71 71),(R u65 Z64 65)⟩,⟨Z999,Z4550,Z7579,Z999⟩,⟨(R u96 Z1658 96),Z5430,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6436,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z287,Z3861,Z7193,Z287⟩,⟨Z1149,Z4756,Z7714,Z1149⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5785,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2749,Z6727,Z2749,Z2749⟩⟩,⟨⟨Z508,Z4126,(R Z7323 u75 75),Z508⟩,⟨(R u122 Z1340 122),Z5060,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u48 Z2044 48),Z6008,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3075 u58 58) u59 59),Z6823,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z715,Z4330,Z7444,Z715⟩,⟨(R u125 Z1511 125),Z5232,(R u125 Z1511 125),(R u125 Z1511 125)⟩,⟨(R u48 Z2249 48),Z6218,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3394,Z6961,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3670,(R (R Z7102 u71 71) u118 118),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1029,Z4590,Z7601,Z1029⟩,⟨(R Z1761 u114 114),Z5493,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2458 48),Z6510,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z308,Z3884,Z7221,Z308⟩,⟨Z1196,Z4800,Z7783,Z1196⟩,⟨Z1931,Z5815,Z1931,Z1931⟩,⟨Z2821,Z6753,Z2821,Z2821⟩⟩,⟨⟨Z591,Z4182,(R Z7346 u75 75),Z591⟩,⟨(R Z1383 u59 59),Z5101,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2083,Z6062,Z2083,Z2083⟩,⟨(R u125 Z3147 125),Z6850,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z749,Z4378,Z7490,Z749⟩,⟨(R u96 Z1548 96),Z5267,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R Z6268 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z183,Z3759,(R Z7124 u71 71),Z183⟩,⟨Z1072,Z4658,Z7645,Z1072⟩,⟨Z1821,Z5563,Z1821,Z1821⟩,⟨(R u112 Z2483 112),Z6578,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z405,Z4016,Z7251,Z405⟩,⟨(R u96 Z1232 96),Z4875,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1971 u118 118),Z5868,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2861,(R (R Z6774 u75 75) u118 118),Z2861,Z2861⟩⟩,⟨⟨Z648,Z4226,(R Z7371 u75 75),Z648⟩,⟨(R u32 Z1426 32),Z5146,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2151,(R Z6120 u71 71),Z2151,Z2151⟩,⟨(R (R Z3232 u59 59) u61 61),(R Z6890 u71 71),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4432,Z7514,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1579 32),Z5308,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u125 Z2338 125),Z6316,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3496,(R Z7027 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3823,(R (R Z7158 u71 71) u118 118),(R Z244 u71 71)⟩,⟨Z1115,Z4720,(R Z7678 u118 118),Z1115⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨Z2671,(R Z6636 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z486,Z4070,(R Z7301 u75 75),Z486⟩,⟨Z1283,Z4932,Z1283,Z1283⟩,⟨Z2009,Z5970,Z2009,Z2009⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6798,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z676,Z4276,Z7413,Z676⟩,⟨Z1474,Z5186,Z1474,Z1474⟩,⟨Z2189,(R Z6148 u71 71),Z2189,Z2189⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6923 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z933 u114 114),Z4482,(R Z7541 u118 118),(R Z933 u114 114)⟩,⟨(R u32 Z1642 32),Z5374,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z6388,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3559,(R (R Z7059 u71 71) u75 75),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7064 u71 71) u75 75),(R u65 Z21 65)⟩,⟨(R u3 Z944 3),Z4510,Z7553,(R u3 Z944 3)⟩,⟨(R u96 Z1647 96),Z5393,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z6412,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z267,Z3828,(R Z7175 u75 75),Z267⟩,⟨Z1127,Z4733,(R Z7692 u118 118),Z1127⟩,⟨Z1860,Z5752,Z1860,Z1860⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6674 u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z495,Z4086,(R Z7309 u75 75),Z495⟩,⟨(R Z1305 u121 121),Z5007,(R Z1305 u121 121),(R Z1305 u121 121)⟩,⟨(R Z2025 u71 71),Z5988,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u123 Z3031 123),Z6807,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z689,Z4290,Z7419,Z689⟩,⟨Z1497,Z5208,Z1497,Z1497⟩,⟨Z2217,(R Z6156 u71 71),Z2217,Z2217⟩,⟨Z3333,(R Z6941 u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7088 u71 71),(R u65 Z69 65)⟩,⟨Z1016,Z4562,Z7584,Z1016⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6462,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z292,Z3868,Z7206,Z292⟩,⟨Z1162,Z4762,Z7741,Z1162⟩,⟨Z1901,Z5793,Z1901,Z1901⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6737 u71 71),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z518,Z4146,(R Z7328 u75 75),Z518⟩,⟨(R u122 Z1348 122),Z5068,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2058 112),(R Z6030 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z6832,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z724,Z4342,Z7455,Z724⟩,⟨(R u32 Z1521 32),Z5247,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R Z6245 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3418,Z6971,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3688,(R Z7110 u71 71),(R u3 Z148 3)⟩,⟨Z1038,Z4606,Z7614,Z1038⟩,⟨(R u3 Z1772 3),Z5506,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2472 112),Z6520,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z354,Z3982,Z7230,Z354⟩,⟨(R u32 Z1203 32),Z4812,Z7804,(R u32 Z1203 32)⟩,⟨Z1942,Z5834,Z1942,Z1942⟩,⟨Z2833,(R Z6759 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z617,Z4200,(R Z7354 u75 75),Z617⟩,⟨(R u123 Z1399 123),Z5118,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2110,(R Z6084 u118 118),Z2110,Z2110⟩,⟨(R u125 (R Z3156 u121 121) 125),Z6859,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z777,Z4392,Z7495,Z777⟩,⟨(R u96 Z1559 96),Z5287,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,(R Z6278 u75 75),Z2308,Z2308⟩,⟨Z3460,Z6995,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3764,(R Z7133 u71 71),(R Z188 u67 67)⟩,⟨Z1093,Z4676,Z7653,Z1093⟩,⟨Z1834,Z5583,Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z6586,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,Z7265,(R u65 Z450 65)⟩,⟨(R u96 Z1242 96),Z4900,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1976 u118 118),Z5874,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2872,Z6784,Z2872,Z2872⟩⟩,⟨⟨Z654,Z4240,(R Z7379 u75 75),Z654⟩,⟨(R u96 Z1444 96),Z5157,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2168 122),(R Z6130 u71 71),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u125 (R u123 Z3249 123) 125),(R Z6897 u71 71),(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4442,Z7522,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z5318,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,Z6326,Z2348,Z2348⟩,⟨Z3515,(R Z7044 u71 71),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7071 u71 71),(R u65 Z29 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4520,Z7569,(R (R Z986 u67 67) u115 115)⟩,⟨(R u96 Z1651 96),Z5413,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z6420,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z276,Z3832,(R Z7180 u75 75),Z276⟩,⟨Z1142,Z4740,(R Z7700 u118 118),Z1142⟩,⟨Z1867,Z5760,Z1867,Z1867⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6718,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z501,Z4102,(R Z7313 u75 75),Z501⟩,⟨Z1312,Z5051,Z1312,Z1312⟩,⟨(R Z2029 u71 71),Z5996,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z6811,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z695,Z4306,Z7426,Z695⟩,⟨(R u125 Z1502 125),Z5220,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u123 Z2229 123),Z6188,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3341,Z6950,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3658,(R Z7095 u71 71),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1021,Z4570,Z7591,Z1021⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5474,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6472,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z296,Z3876,(R Z7210 u118 118),Z296⟩,⟨Z1169,Z4769,Z7750,Z1169⟩,⟨Z1920,Z5800,Z1920,Z1920⟩,⟨Z2796,(R Z6742 u71 71),Z2796,Z2796⟩⟩,⟨⟨Z531,Z4158,(R Z7335 u75 75),Z531⟩,⟨(R u122 Z1353 122),Z5072,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2067 112),(R Z6038 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u125 Z3134 125),Z6840,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z738,Z4354,Z7462,Z738⟩,⟨(R u32 Z1531 32),Z5260,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6254 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3434,Z6975,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R Z7114 u71 71),Z159⟩,⟨Z1042,Z4620,Z7634,Z1042⟩,⟨Z1796,Z5543,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6536,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z379,Z3994,Z7238,Z379⟩,⟨(R u32 Z1212 32),Z4850,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1951,Z5852,Z1951,Z1951⟩,⟨(R Z2839 u115 115),(R Z6766 u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z628,Z4210,(R Z7358 u75 75),Z628⟩,⟨Z1413,Z5133,Z1413,Z1413⟩,⟨(R Z2130 u121 121),(R (R Z6108 u71 71) u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z6869 u118 118),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4406,Z7503,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1572,Z5294,Z1572,Z1572⟩,⟨(R Z2319 u61 61),Z6300,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3465,Z7003,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3810,(R Z7141 u71 71),(R Z192 u67 67)⟩,⟨Z1101,Z4690,Z7661,Z1101⟩,⟨Z1845,Z5603,Z1845,Z1845⟩,⟨Z2646,Z6606,Z2646,Z2646⟩⟩,⟨⟨Z471,Z4050,(R Z7294 u75 75),Z471⟩,⟨Z1254,Z4910,Z1254,Z1254⟩,⟨Z1993,Z5930,Z1993,Z1993⟩,⟨(R Z2892 u118 118),(R Z6788 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z665,Z4254,Z7402,Z665⟩,⟨(R u96 Z1452 96),Z5164,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2172 122),(R Z6138 u71 71),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6906,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z4454,(R Z7526 u118 118),Z920⟩,⟨(R u96 Z1604 96),Z5332,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z6334,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3522,(R Z7049 u71 71),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3618,(R Z7075 u71 71),(R (R u65 Z34 65) u67 67)⟩,⟨Z991,Z4536,(R Z7573 u118 118),Z991⟩,⟨(R u96 Z1655 96),Z5423,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6428,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z283,Z3858,(R Z7184 u75 75),Z283⟩,⟨(R Z1146 u118 118),Z4751,Z7708,(R Z1146 u118 118)⟩,⟨Z1871,Z5779,Z1871,Z1871⟩,⟨(R u125 (R u113 Z2725 113) 125),Z6724,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z505,Z4118,(R Z7320 u75 75),Z505⟩,⟨Z1335,Z5056,Z1335,Z1335⟩,⟨(R u48 Z2038 48),Z6004,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,Z6819,Z3052,Z3052⟩⟩,⟨⟨Z706,Z4318,Z7435,Z706⟩,⟨(R u125 Z1508 125),Z5225,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2243 48),Z6208,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3380,Z6955,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3665,(R Z7099 u71 71),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1025,Z4582,Z7598,Z1025⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨(R u112 Z2435 112),Z6480,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3880,Z7218,(R u3 Z305 3)⟩,⟨Z1187,Z4780,(R Z7777 u118 118),Z1187⟩,⟨Z1927,Z5811,Z1927,Z1927⟩,⟨(R (R Z2810 u51 51) u53 53),Z6750,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z574,Z4172,(R Z7343 u75 75),Z574⟩,⟨Z1363,Z5093,Z1363,Z1363⟩,⟨(R u112 Z2074 112),Z6048,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 Z3141 125),Z6844,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z742,Z4368,Z7470,Z742⟩,⟨(R u32 Z1535 32),Z5264,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6262 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3446,Z6983,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z180,Z3741,(R Z7121 u71 71),Z180⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4642,(R Z7638 u118 118),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1818,Z5556,Z1818,Z1818⟩,⟨(R u112 Z2480 112),(R Z6552 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z401 u71 71),Z4010,Z7244,(R Z401 u71 71)⟩,⟨(R u32 Z1219 32),Z4861,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,Z5863,Z1959,Z1959⟩,⟨Z2844,(R Z6771 u75 75),Z2844,Z2844⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4220,(R (R Z7365 u75 75) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1420 32),Z5143,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,(R Z6117 u71 71),Z2136,Z2136⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z6887 u71 71),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4422,Z7508,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1576 32),Z5305,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u125 Z2333 125),Z6308,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3491,Z7016,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3817,(R Z7152 u71 71),(R u65 Z237 65)⟩,⟨Z1108,Z4710,(R Z7668 u118 118),Z1108⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),Z6630,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4064,(R Z7298 u75 75),(R (R Z481 u2 2) u9 9)⟩,⟨(R u57 Z1267 57),Z4923,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2002,(R Z5958 u71 71),Z2002,Z2002⟩,⟨(R u122 Z2985 122),Z6795,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z669,Z4266,Z7407,Z669⟩,⟨Z1463,Z5183,Z1463,Z1463⟩,⟨(R u122 Z2181 122),(R Z6143 u71 71),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6919 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z930,Z4468,(R Z7534 u118 118),Z930⟩,⟨(R u96 Z1608 96),Z5369,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z6372,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3531,(R (R Z7056 u71 71) u75 75),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7084 u71 71),(R u65 Z65 65)⟩,⟨Z1005,Z4554,Z7580,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z6450,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z288,Z3862,Z7194,Z288⟩,⟨Z1151,Z4757,Z7733,Z1151⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5786,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R (R Z6732 u71 71) u75 75),Z2750,Z2750⟩⟩,⟨⟨Z509,Z4130,(R Z7324 u75 75),Z509⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨(R u48 Z2045 48),(R Z6010 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3077 u59 59),Z6825,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z719,Z4332,Z7445,Z719⟩,⟨(R u125 Z1512 125),Z5233,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u48 Z2253 48),Z6220,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3395,Z6962,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3672,(R Z7103 u71 71),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1030,Z4594,Z7605,Z1030⟩,⟨(R Z1762 u114 114),Z5499,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2461 48),Z6512,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3885,Z7223,Z309⟩,⟨(R Z1197 u71 71),Z4802,(R Z7787 u118 118),(R Z1197 u71 71)⟩,⟨Z1932,Z5816,Z1932,Z1932⟩,⟨Z2822,Z6755,Z2822,Z2822⟩⟩,⟨⟨Z605,Z4186,(R Z7347 u75 75),Z605⟩,⟨Z1388,Z5108,Z1388,Z1388⟩,⟨Z2084,Z6064,Z2084,Z2084⟩,⟨(R u125 Z3151 125),(R Z6851 u118 118),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4382,Z7491,(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1549 96),Z5269,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z6270 u75 75),Z2295,Z2295⟩,⟨Z3454,(R Z6987 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z184,Z3760,(R Z7128 u71 71),Z184⟩,⟨Z1077,Z4662,Z7646,Z1077⟩,⟨Z1822,Z5564,Z1822,Z1822⟩,⟨(R u112 Z2484 112),Z6580,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z437 65),Z4018,(R Z7252 u118 118),(R u65 Z437 65)⟩,⟨(R u96 Z1235 96),Z4878,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1972,Z5869,Z1972,Z1972⟩,⟨Z2862,(R Z6775 u75 75),Z2862,Z2862⟩⟩,⟨⟨Z650,Z4230,(R (R Z7372 u75 75) u118 118),Z650⟩,⟨(R u32 Z1430 32),Z5147,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2154,(R Z6124 u71 71),Z2154,Z2154⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z6892 u71 71),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4434,Z7515,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1580 32),Z5309,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨Z3500,(R (R Z7037 u71 71) u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z247,Z3824,(R Z7159 u71 71),Z247⟩,⟨Z1119,Z4722,Z7688,Z1119⟩,⟨Z1854,Z5744,Z1854,Z1854⟩,⟨Z2672,Z6638,Z2672,Z2672⟩⟩,⟨⟨Z488,Z4074,(R (R Z7302 u75 75) u118 118),Z488⟩,⟨Z1286,Z4945,Z1286,Z1286⟩,⟨Z2014,Z5977,Z2014,Z2014⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6799,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z677,Z4278,Z7414,Z677⟩,⟨Z1480,Z5189,Z1480,Z1480⟩,⟨Z2193,(R (R Z6150 u71 71) u118 118),Z2193,Z2193⟩,⟨Z3320,(R Z6924 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R Z934 u114 114),Z4490,Z7542,(R Z934 u114 114)⟩,⟨(R u96 Z1643 96),Z5377,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z6402,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3564,(R (R Z7060 u71 71) u75 75),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7068 u71 71),(R u65 Z22 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4514,(R Z7557 u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5394,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z6413,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3829,(R Z7176 u75 75),(R (R Z269 u2 2) u5 5)⟩,⟨Z1129,Z4734,Z7693,Z1129⟩,⟨Z1863,Z5757,Z1863,Z1863⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6676 u118 118),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z497,Z4090,(R Z7310 u75 75),Z497⟩,⟨(R Z1306 u121 121),Z5028,(R Z1306 u121 121),(R Z1306 u121 121)⟩,⟨(R Z2026 u71 71),Z5990,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R u123 Z3032 123),Z6808,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z692,Z4294,Z7423,Z692⟩,⟨(R u125 Z1499 125),Z5211,(R u125 Z1499 125),(R u125 Z1499 125)⟩,⟨(R u123 Z2218 123),Z6174,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3335,Z6942,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7089 u71 71),(R u65 Z70 65)⟩,⟨Z1017,Z4564,Z7588,Z1017⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z6464,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z293,Z3873,Z7207,Z293⟩,⟨Z1163,Z4763,(R Z7743 u118 118),Z1163⟩,⟨Z1906,Z5794,Z1906,Z1906⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6738 u71 71),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z519,Z4148,(R Z7332 u75 75),Z519⟩,⟨(R u122 Z1349 122),Z5069,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2061 112),(R Z6032 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3092 122),Z6833,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z735,Z4344,(R Z7456 u118 118),Z735⟩,⟨(R u32 Z1522 32),Z5253,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),(R Z6246 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3420,Z6972,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3701,(R Z7111 u71 71),(R u3 Z150 3)⟩,⟨Z1039,Z4610,Z7619,Z1039⟩,⟨(R u3 Z1774 3),Z5507,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2473 112),Z6533,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z374,Z3984,Z7231,Z374⟩,⟨(R u32 Z1206 32),Z4816,(R Z7808 u118 118),(R u32 Z1206 32)⟩,⟨Z1943,Z5836,Z1943,Z1943⟩,⟨(R Z2834 u115 115),Z6760,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z618,Z4202,(R Z7355 u75 75),Z618⟩,⟨(R u123 Z1401 123),Z5122,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2113,Z6088,Z2113,Z2113⟩,⟨(R u125 (R Z3157 u121 121) 125),Z6863,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4394,Z7497,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5288,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,(R Z6280 u75 75),Z2310,Z2310⟩,⟨Z3462,(R Z6996 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3794,(R Z7137 u71 71),(R Z189 u67 67)⟩,⟨Z1094,Z4678,(R Z7655 u118 118),Z1094⟩,⟨Z1840,Z5584,Z1840,Z1840⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6588,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R Z7267 u118 118),(R u65 Z452 65)⟩,⟨(R u96 Z1244 96),Z4901,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,(R Z5883 u71 71),Z1977,Z1977⟩,⟨(R Z2887 u118 118),Z6785,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z656,Z4242,(R (R Z7383 u75 75) u118 118),Z656⟩,⟨(R u96 Z1445 96),Z5158,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2169,(R Z6132 u71 71),Z2169,Z2169⟩,⟨(R u125 (R u123 Z3250 123) 125),Z6903,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4444,Z7523,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1601 96),Z5320,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z6328,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3517,(R Z7045 u71 71),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7072 u71 71),(R u65 Z30 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4522,Z7570,(R (R Z988 u67 67) u115 115)⟩,⟨(R u96 Z1652 96),Z5414,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2399,Z6421,Z2399,Z2399⟩⟩,⟨⟨Z277,Z3837,(R Z7181 u75 75),Z277⟩,⟨(R Z1143 u118 118),Z4743,Z7701,(R Z1143 u118 118)⟩,⟨Z1868,Z5764,Z1868,Z1868⟩,⟨(R u113 Z2719 113),Z6720,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z4106,(R Z7314 u75 75),Z502⟩,⟨Z1315,Z5053,Z1315,Z1315⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z6812,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z697,Z4310,Z7427,Z697⟩,⟨(R u125 Z1505 125),Z5221,(R u125 Z1505 125),(R u125 Z1505 125)⟩,⟨(R u123 Z2232 123),Z6192,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3372,Z6951,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3660,(R Z7096 u71 71),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1022,Z4574,(R Z7592 u118 118),Z1022⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5476,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6474 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z297,Z3877,Z7211,Z297⟩,⟨Z1175,Z4773,Z7769,Z1175⟩,⟨Z1922,Z5807,Z1922,Z1922⟩,⟨Z2797,(R (R Z6743 u71 71) u118 118),Z2797,Z2797⟩⟩,⟨⟨Z565,Z4162,(R Z7336 u75 75),Z565⟩,⟨Z1354,Z5083,Z1354,Z1354⟩,⟨(R u112 Z2070 112),(R Z6040 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u125 Z3135 125),Z6841,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z739,Z4358,(R Z7463 u118 118),Z739⟩,⟨(R u32 Z1532 32),Z5261,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6256 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3436,(R Z6977 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z160,Z3716,(R Z7118 u71 71),Z160⟩,⟨Z1044,Z4622,Z7635,Z1044⟩,⟨(R (R Z1814 u67 67) u115 115),Z5547,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),Z6540,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z391,Z3998,Z7239,Z391⟩,⟨(R u32 Z1215 32),Z4851,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨Z2840,(R Z6768 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z634,Z4212,(R Z7362 u75 75),Z634⟩,⟨(R u32 Z1414 32),Z5138,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2133 u121 121),(R Z6110 u71 71),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z3181 u58 58) u61 61),Z6870,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4410,Z7504,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2327 125),Z6302,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3467,(R Z7004 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3811,(R Z7145 u71 71),(R u65 Z225 65)⟩,⟨Z1102,Z4694,(R Z7662 u118 118),Z1102⟩,⟨Z1846,Z5624,Z1846,Z1846⟩,⟨Z2647,Z6608,Z2647,Z2647⟩⟩,⟨⟨Z472,Z4054,(R Z7295 u75 75),Z472⟩,⟨Z1255,Z4914,Z1255,Z1255⟩,⟨Z1996,(R Z5934 u118 118),Z1996,Z1996⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6789,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z666,Z4258,Z7403,Z666⟩,⟨(R u96 Z1456 96),Z5173,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2176 122),(R Z6140 u71 71),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6907,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z921,Z4458,Z7531,Z921⟩,⟨(R u96 Z1605 96),Z5336,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z6336,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3524,(R (R Z7053 u71 71) u75 75),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3619,(R (R Z7077 u71 71) u118 118),(R u65 Z62 65)⟩,⟨Z992,Z4538,Z7574,Z992⟩,⟨(R u96 Z1656 96),Z5427,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R Z6432 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z284,Z3859,Z7188,Z284⟩,⟨(R Z1147 u118 118),Z4753,Z7712,(R Z1147 u118 118)⟩,⟨Z1873,Z5783,Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z6725,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z506,Z4122,(R Z7321 u75 75),Z506⟩,⟨(R u122 Z1337 122),Z5058,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R u48 Z2039 48),Z6005,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3073 u58 58) u59 59),Z6820,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z707,Z4322,Z7436,Z707⟩,⟨Z1509,Z5230,Z1509,Z1509⟩,⟨(R u48 Z2247 48),Z6212,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3392,Z6959,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3666,(R Z7100 u71 71),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1027,Z4586,Z7599,Z1027⟩,⟨(R Z1759 u114 114),Z5484,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2436 112),Z6504,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3881,Z7219,(R u3 Z306 3)⟩,⟨Z1192,Z4782,Z7778,Z1192⟩,⟨Z1929,Z5813,Z1929,Z1929⟩,⟨Z2815,Z6751,Z2815,Z2815⟩⟩,⟨⟨Z588,Z4174,(R Z7344 u75 75),Z588⟩,⟨Z1371,Z5097,Z1371,Z1371⟩,⟨(R u112 Z2076 112),Z6054,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 Z3145 125),Z6848,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z747,Z4370,(R Z7479 u118 118),Z747⟩,⟨(R u96 Z1546 96),Z5265,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),(R Z6264 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3447,Z6984,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z181,Z3756,(R Z7122 u71 71),Z181⟩,⟨Z1070,Z4646,Z7639,Z1070⟩,⟨Z1819,Z5558,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z6556,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z403 u71 71),Z4012,Z7248,(R Z403 u71 71)⟩,⟨(R u32 Z1221 32),Z4865,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,⟨Z2852,(R Z6772 u75 75),Z2852,Z2852⟩⟩,⟨⟨Z645,Z4222,(R Z7366 u75 75),Z645⟩,⟨(R u32 Z1424 32),Z5144,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,(R Z6118 u71 71),Z2141,Z2141⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z6888 u71 71),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,Z7512,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1577 32),Z5306,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u125 Z2335 125),Z6310,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3493,(R Z7017 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3818,(R (R Z7153 u71 71) u118 118),(R u65 Z238 65)⟩,⟨Z1113,Z4714,Z7669,Z1113⟩,⟨Z1851,Z5724,Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),Z6632,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4066,(R Z7299 u75 75),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4926,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2004,Z5963,Z2004,Z2004⟩,⟨(R u122 Z2988 122),Z6796,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z670,Z4270,Z7411,Z670⟩,⟨Z1466,Z5184,Z1466,Z1466⟩,⟨(R u122 Z2182 122),(R Z6144 u71 71),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6921 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z931 u114 114),Z4474,Z7535,(R Z931 u114 114)⟩,⟨(R u32 Z1628 32),Z5370,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z6380,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3533,(R (R Z7057 u71 71) u75 75),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7085 u71 71),(R u65 Z66 65)⟩,⟨Z1010,Z4556,Z7581,Z1010⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z6452,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z289,Z3863,Z7202,Z289⟩,⟨Z1159,Z4759,Z7734,Z1159⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5787,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z6734 u71 71),Z2754,Z2754⟩⟩,⟨⟨Z510,Z4134,(R Z7325 u75 75),Z510⟩,⟨(R u122 Z1342 122),Z5065,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u48 Z2047 48),(R Z6012 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3078 u58 58),Z6829,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z720,Z4334,(R Z7448 u118 118),Z720⟩,⟨Z1513,Z5234,Z1513,Z1513⟩,⟨(R u48 Z2254 48),(R Z6238 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3397,Z6964,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3677,(R Z7107 u71 71),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1031,Z4598,Z7608,Z1031⟩,⟨(R Z1763 u114 114),Z5501,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2466 48),(R Z6514 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z310,Z3886,Z7227,Z310⟩,⟨(R Z1198 u71 71),Z4804,Z7797,(R Z1198 u71 71)⟩,⟨Z1934,Z5828,Z1934,Z1934⟩,⟨Z2823,Z6756,Z2823,Z2823⟩⟩,⟨⟨(R Z612 u75 75),Z4190,(R (R Z7348 u75 75) u118 118),(R Z612 u75 75)⟩,⟨(R u123 Z1390 123),Z5110,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z6852,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z773 u75 75),Z4384,Z7492,(R Z773 u75 75)⟩,⟨(R u96 Z1556 96),Z5272,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2300,(R Z6272 u75 75),Z2300,Z2300⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z185,Z3761,(R Z7129 u71 71),Z185⟩,⟨Z1089,Z4666,(R Z7647 u118 118),Z1089⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R u112 Z2485 112),(R Z6582 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z440 65),Z4022,Z7258,(R u65 Z440 65)⟩,⟨(R u96 Z1236 96),Z4879,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1973 u118 118),Z5870,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2864,Z6779,Z2864,Z2864⟩⟩,⟨⟨Z651,Z4234,(R Z7373 u75 75),Z651⟩,⟨(R u32 Z1431 32),Z5152,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u58 58),(R Z6126 u71 71),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z6893 u71 71),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z883,Z4436,Z7516,Z883⟩,⟨(R u32 Z1581 32),Z5310,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u125 Z2340 125),Z6320,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3509,(R Z7039 u71 71),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z261,Z3825,(R (R Z7163 u71 71) u118 118),Z261⟩,⟨Z1121,Z4726,Z7689,Z1121⟩,⟨Z1856,Z5745,Z1856,Z1856⟩,⟨Z2673,Z6640,Z2673,Z2673⟩⟩,⟨⟨Z489,Z4078,(R Z7303 u75 75),Z489⟩,⟨Z1292,Z4957,Z1292,Z1292⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6800,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z678,Z4280,Z7415,Z678⟩,⟨Z1483,Z5191,Z1483,Z1483⟩,⟨Z2202,(R (R Z6152 u71 71) u118 118),Z2202,Z2202⟩,⟨Z3322,(R (R Z6927 u75 75) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z936,Z4498,Z7546,Z936⟩,⟨(R u96 Z1644 96),Z5380,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6404,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3566,(R (R Z7061 u71 71) u75 75),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7069 u71 71),(R u65 Z23 65)⟩,⟨Z967,Z4516,Z7567,Z967⟩,⟨(R u96 Z1649 96),Z5408,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6415,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3830,(R Z7177 u75 75),(R (R Z270 u2 2) u5 5)⟩,⟨Z1133,Z4736,Z7697,Z1133⟩,⟨Z1865,Z5758,Z1865,Z1865⟩,⟨(R (R Z2678 u114 114) u115 115),Z6714,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z498,Z4094,(R Z7311 u75 75),Z498⟩,⟨Z1307,Z5047,Z1307,Z1307⟩,⟨(R Z2027 u71 71),Z5992,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u123 Z3035 123),Z6809,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z693,Z4298,Z7424,Z693⟩,⟨Z1500,Z5213,Z1500,Z1500⟩,⟨(R u123 Z2223 123),Z6176,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3337,Z6948,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R (R Z7090 u71 71) u118 118),(R u65 Z71 65)⟩,⟨Z1018,Z4566,Z7589,Z1018⟩,⟨(R (R Z1733 u33 33) u50 50),Z5472,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6468,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z294,Z3874,Z7208,Z294⟩,⟨Z1164,Z4766,Z7748,Z1164⟩,⟨Z1907,Z5795,Z1907,Z1907⟩,⟨Z2787,(R Z6739 u71 71),Z2787,Z2787⟩⟩,⟨⟨(R u3 Z520 3),Z4150,(R Z7333 u75 75),(R u3 Z520 3)⟩,⟨(R u122 Z1351 122),Z5070,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2064 112),Z6035,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z3094 122),(R Z6834 u118 118),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z736,Z4346,Z7457,Z736⟩,⟨(R u32 Z1523 32),Z5258,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),(R Z6248 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3432,Z6973,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3703,(R Z7112 u71 71),(R u3 Z151 3)⟩,⟨Z1040,Z4614,(R Z7623 u118 118),Z1040⟩,⟨(R u3 Z1783 3),Z5508,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2474 112),Z6534,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z377,Z3986,(R Z7233 u118 118),Z377⟩,⟨(R u32 Z1209 32),Z4825,Z7819,(R u32 Z1209 32)⟩,⟨Z1946,Z5837,Z1946,Z1946⟩,⟨(R Z2835 u115 115),(R Z6764 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z621,Z4204,(R Z7356 u75 75),Z621⟩,⟨(R u123 Z1404 123),Z5127,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2116,(R Z6102 u71 71),Z2116,Z2116⟩,⟨Z3158,(R Z6864 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4398,Z7501,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5290,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6294,Z2313,Z2313⟩,⟨Z3463,Z7001,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3795,(R Z7138 u71 71),(R Z190 u67 67)⟩,⟨Z1095,Z4682,Z7656,Z1095⟩,⟨Z1843,Z5585,Z1843,Z1843⟩,⟨Z2628,Z6602,Z2628,Z2628⟩⟩,⟨⟨(R Z455 u75 75),Z4042,Z7274,(R Z455 u75 75)⟩,⟨(R u96 Z1245 96),Z4903,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1989,Z5887,Z1989,Z1989⟩,⟨(R Z2890 u118 118),Z6786,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z657,Z4246,Z7400,Z657⟩,⟨(R u96 Z1450 96),Z5160,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2170 122),(R Z6134 u71 71),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u125 Z3252 125),Z6904,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4446,Z7524,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1602 96),Z5323,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R Z6330 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3519,(R Z7046 u71 71),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7073 u71 71),(R u65 Z31 65)⟩,⟨Z989,Z4530,Z7571,Z989⟩,⟨(R u96 Z1653 96),Z5417,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6424,Z2401,Z2401⟩⟩,⟨⟨Z281,Z3841,(R Z7182 u75 75),Z281⟩,⟨(R Z1144 u118 118),Z4746,Z7705,(R Z1144 u118 118)⟩,⟨Z1869,Z5765,Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z6721,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,Z4110,(R (R Z7315 u75 75) u118 118),Z503⟩,⟨Z1324,Z5054,Z1324,Z1324⟩,⟨(R u48 Z2032 48),Z6000,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z6814,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z702,Z4312,(R Z7429 u118 118),Z702⟩,⟨Z1506,Z5222,Z1506,Z1506⟩,⟨(R Z2237 u75 75),Z6202,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3375,Z6952,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3661,(R Z7097 u71 71),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1023,Z4576,Z7593,Z1023⟩,⟨Z1749,Z5477,Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R Z6476 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z298,Z3878,Z7215,Z298⟩,⟨Z1181,Z4774,(R Z7771 u118 118),Z1181⟩,⟨Z1923,Z5809,Z1923,Z1923⟩,⟨Z2807,(R Z6748 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z567,Z4166,(R (R Z7338 u75 75) u118 118),Z567⟩,⟨Z1360,Z5087,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z6042,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u125 Z3139 125),Z6842,(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z740,Z4362,Z7468,Z740⟩,⟨(R u32 Z1533 32),Z5262,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z6258 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3437,Z6978,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3733,(R Z7119 u71 71),Z161⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4630,Z7636,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5551,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z6546,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z392,Z4002,Z7240,Z392⟩,⟨(R u32 Z1216 32),Z4854,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,Z5860,Z1955,Z1955⟩,⟨Z2841,(R Z6769 u75 75),Z2841,Z2841⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4214,(R Z7363 u75 75),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1418 32),Z5139,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2134 u121 121),(R Z6112 u71 71),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R Z3182 u61 61),(R Z6884 u71 71),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4414,Z7505,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1574 32),Z5303,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u125 Z2329 125),Z6304,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3488,Z7005,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3813,(R (R Z7147 u71 71) u118 118),(R u65 Z226 65)⟩,⟨Z1104,Z4698,Z7663,Z1104⟩,⟨Z1847,Z5649,Z1847,Z1847⟩,⟨Z2648,(R Z6612 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z475,Z4058,(R Z7296 u75 75),Z475⟩,⟨(R u57 Z1258 57),Z4916,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z1998,Z5955,Z1998,Z1998⟩,⟨(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61),Z6793,(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2916 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z667,Z4262,Z7404,Z667⟩,⟨(R u96 Z1457 96),Z5176,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2178 122),(R Z6141 u71 71),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6909,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z923,Z4462,Z7532,Z923⟩,⟨(R u96 Z1606 96),Z5363,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z6352,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3525,(R (R Z7054 u71 71) u75 75),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7082 u71 71),(R u65 Z63 65)⟩,⟨Z993,Z4546,Z7578,Z993⟩,⟨(R u96 Z1657 96),Z5429,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6433,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z285,Z3860,Z7189,Z285⟩,⟨Z1148,Z4755,(R Z7713 u118 118),Z1148⟩,⟨(R (R Z1892 u33 33) u53 53),Z5784,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2748,(R Z6726 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z507,Z4124,(R Z7322 u75 75),Z507⟩,⟨Z1338,Z5059,Z1338,Z1338⟩,⟨(R u48 Z2041 48),Z6006,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3074 u58 58) u59 59),Z6822,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z714,Z4326,Z7437,Z714⟩,⟨(R u125 Z1510 125),Z5231,(R u125 Z1510 125),(R u125 Z1510 125)⟩,⟨(R u48 Z2248 48),(R Z6216 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3393,Z6960,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3668,(R Z7101 u71 71),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1028,Z4588,(R Z7600 u118 118),Z1028⟩,⟨Z1760,Z5487,Z1760,Z1760⟩,⟨(R u112 Z2437 112),Z6508,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u3 Z307 3),Z3883,Z7220,(R u3 Z307 3)⟩,⟨(R Z1195 u71 71),Z4799,(R Z7782 u118 118),(R Z1195 u71 71)⟩,⟨Z1930,Z5814,Z1930,Z1930⟩,⟨Z2817,Z6752,Z2817,Z2817⟩⟩,⟨⟨Z590,Z4178,(R Z7345 u75 75),Z590⟩,⟨Z1374,Z5100,Z1374,Z1374⟩,⟨Z2079,Z6056,Z2079,Z2079⟩,⟨(R u125 Z3146 125),Z6849,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z748,Z4374,Z7489,Z748⟩,⟨(R u96 Z1547 96),Z5266,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z6266 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z182,Z3758,(R (R Z7123 u71 71) u118 118),Z182⟩,⟨Z1071,Z4650,Z7644,Z1071⟩,⟨Z1820,Z5562,Z1820,Z1820⟩,⟨(R u112 Z2482 112),Z6572,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z404 u71 71),Z4014,Z7249,(R Z404 u71 71)⟩,⟨(R u96 Z1229 96),Z4871,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1968,Z5865,Z1968,Z1968⟩,⟨Z2853,(R Z6773 u75 75),Z2853,Z2853⟩⟩,⟨⟨Z647,Z4224,(R Z7370 u75 75),Z647⟩,⟨(R u32 Z1425 32),Z5145,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2145,(R Z6119 u71 71),Z2145,Z2145⟩,⟨Z3211,(R Z6889 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4430,Z7513,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1578 32),Z5307,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u125 Z2337 125),Z6314,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3495,Z7018,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3821,(R Z7154 u71 71),(R u65 Z239 65)⟩,⟨Z1114,Z4718,Z7674,Z1114⟩,⟨Z1852,Z5733,Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6634 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4068,(R Z7300 u75 75),(R (R Z484 u2 2) u9 9)⟩,⟨Z1281,Z4929,Z1281,Z1281⟩,⟨Z2006,(R Z5966 u75 75),Z2006,Z2006⟩,⟨(R u122 Z2991 122),Z6797,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z671,Z4274,Z7412,Z671⟩,⟨Z1471,Z5185,Z1471,Z1471⟩,⟨Z2184,(R Z6146 u71 71),Z2184,Z2184⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6922 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z932 u114 114),Z4478,Z7539,(R Z932 u114 114)⟩,⟨(R u32 Z1632 32),Z5373,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2364 48),(R Z6384 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3536,(R (R Z7058 u71 71) u75 75),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7086 u71 71),(R u65 Z67 65)⟩,⟨Z1014,Z4558,Z7582,Z1014⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),Z6456,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z290,Z3864,Z7203,Z290⟩,⟨Z1160,Z4760,(R Z7736 u118 118),Z1160⟩,⟨Z1899,Z5788,Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6735 u71 71),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z511,Z4138,(R Z7326 u75 75),Z511⟩,⟨(R u122 Z1343 122),Z5066,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u48 Z2048 48),Z6014,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z6830,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z721,Z4336,Z7453,Z721⟩,⟨Z1519,Z5236,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z6242 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3399,(R Z6966 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7108 u71 71),Z141⟩,⟨Z1036,Z4602,Z7612,Z1036⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R Z6516 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z320,Z3974,Z7228,Z320⟩,⟨(R Z1200 u71 71),Z4806,(R Z7798 u118 118),(R Z1200 u71 71)⟩,⟨Z1937,Z5832,Z1937,Z1937⟩,⟨Z2827,Z6757,Z2827,Z2827⟩⟩,⟨⟨(R Z614 u75 75),Z4194,(R Z7349 u75 75),(R Z614 u75 75)⟩,⟨(R u123 Z1395 123),Z5114,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z6856,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z774 u71 71),Z4386,Z7493,(R Z774 u71 71)⟩,⟨(R u96 Z1557 96),Z5282,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2304,(R (R Z6274 u75 75) u118 118),Z2304,Z2304⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z186,Z3762,(R Z7130 u71 71),Z186⟩,⟨Z1090,Z4670,Z7648,Z1090⟩,⟨Z1830,Z5581,Z1830,Z1830⟩,⟨(R u112 Z2487 112),(R Z6584 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z441 65),Z4030,(R Z7260 u118 118),(R u65 Z441 65)⟩,⟨(R u96 Z1238 96),Z4894,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1974 u118 118),Z5871,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2865,Z6782,Z2865,Z2865⟩⟩,⟨⟨Z652,Z4236,(R Z7377 u75 75),Z652⟩,⟨(R u32 Z1432 32),Z5154,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u58 58),(R Z6127 u71 71),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3236 u59 59),(R Z6894 u71 71),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z894,Z4438,(R Z7517 u118 118),Z894⟩,⟨(R u32 Z1582 32),Z5312,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u125 Z2341 125),Z6322,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3510,(R Z7040 u71 71),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z262,Z3826,(R Z7173 u75 75),Z262⟩,⟨Z1122,Z4730,Z7690,Z1122⟩,⟨Z1857,Z5746,Z1857,Z1857⟩,⟨Z2674,(R Z6656 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z491,Z4080,(R Z7307 u75 75),Z491⟩,⟨(R Z1302 u121 121),Z4965,(R Z1302 u121 121),(R Z1302 u121 121)⟩,⟨Z2020,Z5985,Z2020,Z2020⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z6802,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z679,Z4282,Z7416,Z679⟩,⟨(R Z1489 u61 61),Z5192,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2207,(R Z6153 u71 71),Z2207,Z2207⟩,⟨Z3328,Z6933,Z3328,Z3328⟩⟩,⟨⟨Z941,Z4502,(R Z7547 u118 118),Z941⟩,⟨(R u96 Z1645 96),Z5381,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z6405,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3572,(R (R Z7062 u71 71) u75 75),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34065 ok34065)
