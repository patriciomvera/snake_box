import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s19055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896134300734210031662) (lf 57349) (lf 57349)) (node (lf 12416524441) (lf 738665108095483912) (lf 12416524441) (lf 12416524441)) (lf 1990891) (lf 5756068777307456864272)) (node (node (lf 82209907429036952849055752) (lf 8855419053356566134862) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1736904) (lf 14093533196) (lf 1736904) (lf 1736904)) (lf 68727597867093) (lf 8043492068447412797464)) (node (node (lf 6375596047) (lf 141298250317838) (lf 6375596047) (lf 6375596047)) (node (lf 1728595) (lf 747687703063347236) (lf 1728595) (lf 1728595)) (lf 2105597) (lf 9298086838244058185752)) (node (node (lf 34637770743823) (lf 141301337702442) (lf 34637770743823) (lf 34637770743823)) (node (lf 16711885001) (lf 115462009143366) (lf 16711885001) (lf 16711885001)) (lf 3350935) (lf 783718702595293224))) (node (node (node (lf 4764852231) (lf 7822320306140008218676) (lf 4764852231) (lf 4764852231)) (node (lf 4094009373) (lf 9224110701968642834440) (lf 4094009373) (lf 4094009373)) (lf 66528037642313) (lf 7526983229984559317008)) (node (node (lf 117110136348821) (lf 1135043453995942008) (lf 117110136348821) (lf 117110136348821)) (node (lf 126458200178887) (lf 91266444738574) (lf 126458200178887) (lf 126458200178887)) (lf 2023543) (lf 9150341748868272947224)) (node (node (lf 99517413531813) (lf 747686058761961492) (lf 99517413531813) (lf 99517413531813)) (node (lf 1744981) (lf 9002902910864219226148) (lf 1744981) (lf 1744981)) (lf 3482023) (lf 7379454319987958022172)) (node (node (lf 11879702697) (lf 17248927854) (lf 11879702697) (lf 11879702697)) (node (lf 6241820749) (lf 15972810856) (lf 6241820749) (lf 6241820749)) (lf 3162443) (lf 7896044225443127574568))) (node (node (node (lf 79791760605869319544422404) (lf 1135007170112225334) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228309023) (lf 945830694042025992) (lf 4228309023) (lf 4228309023)) (lf 138554572898476) (lf 918813497277120528)) (node (node (lf 10256777044238889271302) (lf 945844441561317384) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 1495245659191222284) (lf 115454224449550) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 113643749955258445145505848) (lf 8043564126041450856472)) (node (node (lf 1384489) (lf 1107974028952256532) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 945847188192903206) (lf 1761367) (lf 1761367)) (lf 3522833) (lf 7600977378459460927516)) (node (node (lf 134702859460773) (lf 130852689133642) (lf 134702859460773) (lf 134702859460773)) (lf 6376087639) (lf 3318163) (lf 9150548923247225389096))) (node (node (node (lf 9887797121270329483268) (lf 9150539933640156676168) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1564849) (lf 81370839941132) (lf 1564849) (lf 1564849)) (lf 1974385) (lf 7895909108658213191704)) (node (node (lf 1794205) (lf 1318924) (lf 1794205) (lf 1794205)) (node (lf 1071978771065200838) (lf 1098959680723828756) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1130536563082215610) (lf 819738703521300504)) (node (node (lf 163831125213227) (lf 945847192018108454) (lf 163831125213227) (lf 163831125213227)) (node (lf 1108007568621101266) (lf 108856617779242) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211559) (lf 7600833264370896437278)) (node (node (lf 1107989974287311014) (lf 1108016361022341230) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1827033) (lf 3252619) (lf 9297969756748374245422)))) (node (node (node (node (lf 872488965) (lf 927837189206294574) (lf 872488965) (lf 872488965)) (node (lf 1414197357364871227) (lf 74773770125320) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 958501) (lf 7526956208386795044880)) (node (node (lf 936845490254913672) (lf 1135020364251758670) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12027664488512367419398) (lf 16509747212) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8389566517) (lf 711652312464211992)) (node (node (lf 1318945) (lf 1318926) (lf 1318945) (lf 1318945)) (node (lf 1522263958689046546) (lf 11006197796) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3187075) (lf 8043744270026546003992)) (node (node (lf 131403519221927) (lf 141303619682346) (lf 131403519221927) (lf 131403519221927)) (node (lf 67626072694859) (lf 135253218738246) (lf 67626072694859) (lf 67626072694859)) (lf 3506497) (lf 7822230227550390878248))) (node (node (node (lf 1122313) (lf 1080962875072053300) (lf 1122313) (lf 1122313)) (node (lf 12685107373) (lf 9127149576) (lf 12685107373) (lf 12685107373)) (lf 1958123) (lf 756683910691487760)) (node (node (lf 116560313417877) (lf 17247830049) (lf 116560313417877) (lf 116560313417877)) (node (lf 99135754527527676485877768) (lf 4966400014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826975031351) (lf 7379472332187444281368)) (node (node (lf 1368103) (lf 17248190484) (lf 1368103) (lf 1368103)) (node (lf 14564368595) (lf 11140677670) (lf 14564368595) (lf 14564368595)) (lf 3178761) (lf 7600833263271384809500)) (node (node (lf 16174686381) (lf 17249026170) (lf 16174686381) (lf 16174686381)) (node (lf 6241755165) (lf 134156391448686) (lf 6241755165) (lf 6241755165)) (lf 3293515) (lf 7600959370658021179432))) (node (node (node (lf 92369178460297) (lf 9150485882748046737466) (lf 92369178460297) (lf 92369178460297)) (node (lf 12819325111) (lf 9076870015751124008968) (lf 12819325111) (lf 12819325111)) (lf 62129856700463) (lf 1080943083862753296)) (node (node (lf 5972893717) (lf 1071945231127920648) (lf 5972893717) (lf 5972893717)) (node (lf 44535523139655) (lf 1098993765584617486) (lf 44535523139655) (lf 44535523139655)) (lf 1153058410315055288) (lf 6715425574329711493144)) (node (node (lf 57727112241161) (lf 90170758856740) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839151175) (lf 1098969576328986662) (lf 5839151175) (lf 5839151175)) (lf 3277079) (lf 1116978477951549468)) (node (node (lf 1098981675520925844) (lf 141303753916490) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8523604047) (lf 3514795) (lf 1116985075021316136))) (node (node (node (lf 43433863553039) (lf 8855419050058031251528) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548465) (lf 11006148620) (lf 1548465) (lf 1548465)) (lf 16175194321) (lf 702645113209454616)) (node (node (lf 1794235) (lf 115459526115340) (lf 1794235) (lf 1794235)) (node (lf 7583965257) (lf 9932963860) (lf 7583965257) (lf 7583965257)) (lf 16980599029) (lf 7600959361861928157208)) (node (node (lf 33538124898341) (lf 1071947981584711718) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120901719) (lf 1098987168514752554) (lf 8120901719) (lf 8120901719)) (lf 3326247) (lf 783713205037154334)) (node (node (lf 8120639543) (lf 1157562559563251828) (lf 8120639543) (lf 8120639543)) (lf 1810649) (lf 3449251) (lf 9150404811357684154414)))) (node (node (node (node (lf 2483134469) (lf 9150566940944269787182) (lf 2483134469) (lf 2483134469)) (node (lf 1548349) (lf 81372987424776) (lf 1548349) (lf 1548349)) (lf 16577781959) (lf 5829873768000938803216)) (node (node (lf 679955) (lf 1080981566769725526) (lf 679955) (lf 679955)) (node (lf 118211393167559) (lf 115455700910092) (lf 118211393167559) (lf 118211393167559)) (lf 139104933028021) (lf 6715371531134182948888)) (node (node (lf 1319071) (lf 115459526115342) (lf 1319071) (lf 1319071)) (node (lf 133605092925651) (lf 11006459940) (lf 133605092925651) (lf 133605092925651)) (lf 3252619) (lf 1116976278928293912)) (node (node (lf 130853696299174) (lf 17248600134) (lf 130853696299174) (lf 130853696299174)) (node (lf 16846151899) (lf 15972810826) (lf 16846151899) (lf 16846151899)) (lf 3227975) (lf 7600878305864728363048))) (node (node (node (lf 40133852209157) (lf 8043681236124437119030) (lf 40133852209157) (lf 40133852209157)) (node (lf 12685058205) (lf 108860778528776) (lf 12685058205) (lf 12685058205)) (lf 15772262573) (lf 7527055287578597376016)) (node (node (lf 3691241497) (lf 725160912994074632) (lf 3691241497) (lf 3691241497)) (node (lf 13490512009) (lf 606222) (lf 13490512009) (lf 13490512009)) (lf 1117028513516142806) (lf 8043555118842196099096)) (node (node (lf 1324087980348203014) (lf 945844442366623764) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14295916693) (lf 134151559610406) (lf 14295916693) (lf 14295916693)) (lf 3178765) (lf 783712105525526556)) (node (node (lf 1482805) (lf 1157540566243360838) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 137455463252086) (lf 16980353243) (lf 16980353243)) (lf 3490125) (lf 9298059825442386935848))) (node (node (node (lf 900812294652559497) (lf 8855419042361449857082) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819292319) (lf 6979436556) (lf 12819292319) (lf 12819292319)) (lf 1648386740299874350) (lf 6198808653873847435288)) (node (node (lf 972865490711117960) (lf 17247092748) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 43435743043599) (lf 90169885884436) (lf 43435743043599) (lf 43435743043599)) (lf 69827377979451) (lf 6863008534118911098904)) (node (node (lf 92919941079177) (lf 1157559255659610148) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311441748167) (lf 13288128554) (lf 119311441748167) (lf 119311441748167)) (lf 3490073) (lf 6641584558137745408030)) (node (node (lf 7986470967) (lf 1157555960211685458) (lf 7986470967) (lf 7986470967)) (lf 14967070879) (lf 3285391) (lf 7379535393577343860780))) (node (node (node (lf 9961593105863934074886) (lf 9298276015816687157320) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1515681) (lf 1098969576328445964) (lf 1515681) (lf 1515681)) (lf 16846332147) (lf 6641539518842936737816)) (node (node (lf 10478020867438799912972) (lf 130852689133580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16174948559) (lf 137448886583316) (lf 16174948559) (lf 16174948559)) (lf 69827243729007) (lf 9150485864056349065240)) (node (node (lf 11068316686594672459788) (lf 1157562554328760358) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8120901657) (lf 130849266286634) (lf 8120901657) (lf 8120901657)) (lf 3326251) (lf 1116979577463177246)) (node (node (lf 8120639513) (lf 9126903816) (lf 8120639513) (lf 8120639513)) (lf 1777873) (lf 3219847) (lf 837765196658720814)))) (node (node (node (node (lf 2617319431) (lf 9298276001523035996206) (lf 2617319431) (lf 2617319431)) (node (lf 8389107771) (lf 8781316786604770230280) (lf 8389107771) (lf 8389107771)) (lf 7584161865) (lf 702640715162943504)) (node (node (lf 83417800140907063963435012) (lf 9298276025712291807322) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1035945575865450695) (lf 9932275726) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1135043461982863540) (lf 7600815246673852039192)) (node (node (lf 1351717) (lf 141303619682318) (lf 1351717) (lf 1351717)) (node (lf 119861130461395) (lf 134151425392676) (lf 119861130461395) (lf 119861130461395)) (lf 3326211) (lf 7526983236581629083676)) (node (node (lf 3288702993) (lf 17248698450) (lf 3288702993) (lf 3288702993)) (node (lf 6241869909) (lf 14093713490) (lf 6241869909) (lf 6241869909)) (lf 3424585) (lf 9150404808059149271080))) (node (node (node (lf 40134926082057) (lf 954863185017077814) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564735) (lf 130851011411976) (lf 1564735) (lf 1564735)) (lf 138554573144268) (lf 7896026197850478526480)) (node (node (lf 5838725139) (lf 88519813185544) (lf 5838725139) (lf 5838725139)) (node (lf 181424653697099) (lf 16375513102) (lf 181424653697099) (lf 181424653697099)) (lf 1117028512710705334) (lf 7379481339386699038744)) (node (node (lf 100067236446375) (lf 1071945231933227028) (lf 100067236446375) (lf 100067236446375)) (node (lf 16443482325) (lf 891803992664358950) (lf 16443482325) (lf 16443482325)) (lf 3244303) (lf 7379535384781250838556)) (node (node (lf 93091568025198314593222676) (lf 1157560357452955718) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832803997) (lf 1098993765584617546) (lf 14832803997) (lf 14832803997)) (lf 3342675) (lf 9150512894450206359592))) (node (node (node (lf 42333143965709) (lf 1116994970625966138) (lf 42333143965709) (lf 42333143965709)) (node (lf 466993) (lf 9932275724) (lf 466993) (lf 466993)) (lf 1080995317913796782) (lf 6862891440528599253016)) (node (node (lf 1302685) (lf 90170758299660) (lf 1302685) (lf 1302685)) (node (lf 131406606491847) (lf 747678908983590932) (lf 131406606491847) (lf 131406606491847)) (lf 1135045111048913114) (lf 7896026202248525037592)) (node (node (lf 828759099802173576) (lf 17248337958) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 135804116164807) (lf 15972810794) (lf 135804116164807) (lf 135804116164807)) (lf 3473693) (lf 7822176178857304195102)) (node (node (lf 104465954168998) (lf 141303619682408) (lf 104465954168998) (lf 104465954168998)) (lf 778329) (lf 3441009) (lf 7600977387255553949740))) (node (node (node (lf 26939175854089) (lf 1117004866230616140) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105505) (lf 134148203560972) (lf 2105505) (lf 2105505)) (lf 16846315731) (lf 7526983234382605828120)) (node (node (lf 85837127663781805736230924) (lf 137449758998540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16174948553) (lf 9002956945263654748180) (lf 16174948553) (lf 16174948553)) (lf 1056895) (lf 7822347312344609701912)) (node (node (lf 1433647) (lf 141300532297770) (lf 1433647) (lf 1433647)) (node (lf 14564384921) (lf 135247849914410) (lf 14564384921) (lf 14564384921)) (lf 3506477) (lf 6641611585233067819048)) (node (node (lf 16711622839) (lf 1071931485486940168) (lf 16711622839) (lf 16711622839)) (lf 1712289) (lf 3441021) (lf 9150485876150976970798))))) (node (node (node (node (node (lf 155653) (lf 8855364992568851546158) (lf 155653) (lf 155653)) (node (lf 16711622825) (lf 747672307484442632) (lf 16711622825) (lf 16711622825)) (lf 16242262246) (lf 5829855753602429288464)) (node (node (lf 96767761850504) (lf 9150666037728258162766) (lf 96767761850504) (lf 96767761850504)) (node (lf 1736908) (lf 851980) (lf 1736908) (lf 1736908)) (lf 68727597867061) (lf 8855148807692109463576)) (node (node (lf 10551960982613844549646) (lf 91270269943822) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 50033618231379) (lf 747687705076613156) (lf 50033618231379) (lf 50033618231379)) (lf 2105593) (lf 927825094578389016)) (node (node (lf 61027123585067) (lf 17247830058) (lf 61027123585067) (lf 61027123585067)) (node (lf 14564270233) (lf 13288407110) (lf 14564270233) (lf 14564270233)) (lf 3375425) (lf 6715425583125804515368))) (node (node (node (lf 319495) (lf 7896107282434980642868) (lf 319495) (lf 319495)) (node (lf 8389107757) (lf 91268592222216) (lf 8389107757) (lf 8389107757)) (lf 66528037642281) (lf 7600770206279531741200)) (node (node (lf 98966516727957) (lf 88519813898248) (lf 98966516727957) (lf 98966516727957)) (node (lf 1646665) (lf 1098969576328445966) (lf 1646665) (lf 1646665)) (lf 69827109511255) (lf 9297915701458217795608)) (node (node (lf 11544101029) (lf 88520618491924) (lf 11544101029) (lf 11544101029)) (node (lf 64327135158293) (lf 1125990074984235044) (lf 64327135158293) (lf 64327135158293)) (lf 3514795) (lf 7600815248872875294748)) (node (node (lf 16174686383) (lf 17248977012) (lf 16174686383) (lf 16174686383)) (node (lf 8389369941) (lf 16375513192) (lf 8389369941) (lf 8389369941)) (lf 3195211) (lf 8043618178033072422952))) (node (node (node (lf 110511187435657) (lf 7822320309438543102010) (lf 110511187435657) (lf 110511187435657)) (node (lf 8523341879) (lf 945830695518486536) (lf 8523341879) (lf 8523341879)) (lf 1957999) (lf 7896134284241535614992)) (node (node (lf 1253401) (lf 1157540562082611208) (lf 1253401) (lf 1253401)) (node (lf 1712333) (lf 6979928078) (lf 1712333) (lf 1712333)) (lf 113643749955257345633878072) (lf 9150368770466037219352)) (node (node (lf 31338833174565) (lf 1157562553120800788) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973401683) (lf 9002956955159259398182) (lf 5973401683) (lf 5973401683)) (lf 3277077) (lf 927827293601644572)) (node (node (lf 134702322458773) (lf 141303216980042) (lf 134702322458773) (lf 134702322458773)) (lf 6376087631) (lf 3375457) (lf 9298140890235679752232))) (node (node (node (lf 9887797121271134789636) (lf 8043744296414825070664) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1564833) (lf 1071938082556772364) (lf 1564833) (lf 1564833)) (lf 13577380161132323012656) (lf 8043483061248158040088)) (node (node (lf 14698373277) (lf 2105356) (lf 14698373277) (lf 14698373277)) (node (lf 7583965263) (lf 108861583835156) (lf 7583965263) (lf 7583965263)) (lf 114852675792889672658288700) (lf 7379535382582227583000)) (node (node (lf 163831125229611) (lf 1157540564095877158) (lf 163831125229611) (lf 163831125229611)) (node (lf 1108007568621101254) (lf 945864778902454314) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3227943) (lf 7379481342685233922078)) (node (node (lf 135252682399910) (lf 1157560360137310318) (lf 135252682399910) (lf 135252682399910)) (lf 1827025) (lf 3277175) (lf 7600878309163263246382)))) (node (node (node (node (lf 1409359877) (lf 9150548926545760272430) (lf 1409359877) (lf 1409359877)) (node (lf 16845873339) (lf 1071931485486956552) (lf 16845873339) (lf 16845873339)) (lf 16577847527) (lf 7600743184681767469072)) (node (node (lf 936845490254913672) (lf 1080980467258097748) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1468216364308684806) (lf 16778215436) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 136905641320629) (lf 6346436649659320827928)) (node (node (lf 270365) (lf 2105358) (lf 270365) (lf 270365)) (node (lf 1522266157712302098) (lf 891802890870800420) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3195139) (lf 9150548914451132366872)) (node (node (lf 131404458746023) (lf 141303753916458) (lf 131404458746023) (lf 131404458746023)) (node (lf 12765696389844770185298) (lf 137452242026566) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3522881) (lf 7896017203845363302440))) (node (node (node (lf 13745036271621) (lf 1135006070600597556) (lf 13745036271621) (lf 13745036271621)) (node (lf 12685107357) (lf 74771757088776) (lf 12685107357) (lf 12685107357)) (lf 2056427) (lf 6420241635954756255760)) (node (node (lf 954862087519273109) (lf 88519812939784) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12101532535098593320968) (lf 115454224187406) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1684415537923153974) (lf 7527046284777389129752)) (node (node (lf 30239724216359) (lf 891801246838079508) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832804051) (lf 115459861659686) (lf 14832804051) (lf 14832804051)) (lf 3211529) (lf 7379481341585722294300)) (node (node (lf 11879653521) (lf 108862456283206) (lf 11879653521) (lf 11879653521)) (node (lf 8389369885) (lf 135255903092846) (lf 8389369885) (lf 8389369885)) (lf 3342667) (lf 7822320299542938452008))) (node (node (node (lf 109961364504713) (lf 9298059835337991585850) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819325103) (lf 81365202747404) (lf 12819325103) (lf 12819325103)) (lf 69826438094895) (lf 1116971880881782800)) (node (node (lf 84628054252200188107194376) (lf 1157555955245629448) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 44535523139599) (lf 130849266532366) (lf 44535523139599) (lf 44535523139599)) (lf 1153058410180837560) (lf 7379508360984463310872)) (node (node (lf 57727112224777) (lf 141298250874916) (lf 57727112224777) (lf 57727112224777)) (node (lf 7986667603) (lf 1107976775717945382) (lf 7986667603) (lf 7986667603)) (lf 3408153) (lf 1134992876461064220)) (node (node (lf 9002857885867424645268) (lf 141304022384714) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6375989279) (lf 3539297) (lf 1134999473530830888))) (node (node (node (lf 43433863536647) (lf 9150566955237920948296) (lf 43433863536647) (lf 43433863536647)) (node (lf 1548449) (lf 91262283989004) (lf 1548449) (lf 1548449)) (lf 16175194289) (lf 6198817661073102192664)) (node (node (lf 119859250970780) (lf 141301337702412) (lf 119859250970780) (lf 119859250970780)) (node (lf 7583965201) (lf 130851816718356) (lf 7583965201) (lf 7583965201)) (lf 16980599005) (lf 7822320290746845429784)) (node (node (lf 24741897609229) (lf 1157555957258895398) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901717) (lf 1107994367903711274) (lf 8120901717) (lf 8120901717)) (lf 3195179) (lf 7600977379558972555294)) (node (node (lf 8120639541) (lf 74767730311176) (lf 8120639541) (lf 8120639541)) (lf 1810641) (lf 3473785) (lf 9297978763947629002798)))) (node (node (node (node (lf 2483200005) (lf 981880384734838830) (lf 2483200005) (lf 2483200005)) (node (lf 4094124085) (lf 666607516607741960) (lf 4094124085) (lf 4094124085)) (lf 16577781927) (lf 6420169578360718196752)) (node (node (lf 1220629) (lf 1117010363788755030) (lf 1220629) (lf 1220629)) (node (lf 127007486189767) (lf 1098993765584617484) (lf 127007486189767) (lf 127007486189767)) (lf 136905641074869) (lf 6862945483724127797272)) (node (node (lf 1319069) (lf 17247830030) (lf 1319069) (lf 1319069)) (node (lf 133605361361107) (lf 115459727441956) (lf 133605361361107) (lf 133605361361107)) (lf 3260675) (lf 1134990677437808664)) (node (node (lf 130854635831471) (lf 1318986) (lf 130854635831471) (lf 130854635831471)) (node (lf 16846119123) (lf 16375513162) (lf 16846119123) (lf 16846119123)) (lf 3293511) (lf 7822239234749645635624))) (node (node (node (lf 22541666230281) (lf 900819989488533558) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091061) (lf 9127411720) (lf 16980091061) (lf 16980091061)) (lf 16980517069) (lf 8855220860888101011472)) (node (node (lf 5838725145) (lf 1157506477221642248) (lf 5838725145) (lf 5838725145)) (node (lf 14027399305) (lf 14093533198) (lf 14027399305) (lf 14027399305)) (lf 1117028513516142774) (lf 6641611576436974796824)) (node (node (lf 100617059377319) (lf 1157540562887917588) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704470319253) (lf 135251071254566) (lf 134704470319253) (lf 134704470319253)) (lf 3244301) (lf 7379517370382741323804)) (node (node (lf 64325524299813) (lf 141300532576326) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853149) (lf 108858631077958) (lf 14832853149) (lf 14832853149)) (lf 3195219) (lf 900812292907139112))) (node (node (node (lf 15944059559941) (lf 9150566947541339553850) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819226783) (lf 738671705165299724) (lf 12819226783) (lf 12819226783)) (lf 132507191861423) (lf 6346382606463792283672)) (node (node (lf 972878685320454292) (lf 88520618311692) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 61028197556239) (lf 9076536755975767752724) (lf 61028197556239) (lf 61028197556239)) (lf 68727731871803) (lf 7379517368183718068248)) (node (node (lf 97318121808009) (lf 91270269976614) (lf 97318121808009) (lf 97318121808009)) (node (lf 135804250415303) (lf 606250) (lf 135804250415303) (lf 135804250415303)) (lf 3375389) (lf 6715371534432717832222)) (node (node (lf 7986405415) (lf 1098993768604794962) (lf 7986405415) (lf 7986405415)) (lf 14967038159) (lf 3309935) (lf 7822320301741961707564))) (node (node (node (lf 9961593105864873598982) (lf 1117002667207360584) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2105529) (lf 344076) (lf 2105529) (lf 2105529)) (lf 16443662547) (lf 6715326495137909162008)) (node (node (lf 10478164982626875768844) (lf 141303216979980) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14027432137) (lf 945837291111792660) (lf 14027432137) (lf 14027432137)) (lf 115457138711704186634616894) (lf 9298059816646293913624)) (node (node (lf 11879686309) (lf 1318954) (lf 11879686309) (lf 11879686309)) (node (lf 14564384981) (lf 135247849668650) (lf 14564384981) (lf 14564384981)) (lf 3391789) (lf 1134993975972691998)) (node (node (lf 12416639157) (lf 74771756843016) (lf 12416639157) (lf 12416639157)) (lf 2105561) (lf 3375485) (lf 7600959373956556062766)))) (node (node (node (node (lf 4764803079) (lf 1116988373556199470) (lf 4764803079) (lf 4764803079)) (node (lf 4094074925) (lf 9002677715489687502856) (lf 4094074925) (lf 4094074925)) (lf 7584161833) (lf 6198817656675055681552)) (node (node (lf 99516339658901) (lf 1117012562812010586) (lf 99516339658901) (lf 99516339658901)) (node (lf 117661570236615) (lf 1071938082556772366) (lf 117661570236615) (lf 117661570236615)) (lf 1117027414004367540) (lf 7822176175558769311768)) (node (node (lf 3020234789) (lf 135250735710222) (lf 3020234789) (lf 3020234789)) (node (lf 133055269994707) (lf 135250937036836) (lf 133055269994707) (lf 133055269994707)) (lf 3350935) (lf 7600770212876601507868)) (node (node (lf 7583703081) (lf 1319016) (lf 7583703081) (lf 7583703081)) (node (lf 6241869901) (lf 130855977467986) (lf 6241869901) (lf 6241869901)) (lf 3457353) (lf 819747499614322728))) (node (node (node (lf 79790579942186610048679940) (lf 963870384271835190) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228341815) (lf 134149546344456) (lf 4228341815) (lf 4228341815)) (lf 138554573144236) (lf 819734305474789392)) (node (node (lf 5838921759) (lf 10805641224) (lf 5838921759) (lf 5838921759)) (node (lf 181425459003467) (lf 16509747214) (lf 181425459003467) (lf 181425459003467)) (lf 1112522164304265398) (lf 7600842268271616311320)) (node (node (lf 126455515512999) (lf 1157555956050935828) (lf 126455515512999) (lf 126455515512999)) (node (lf 14832803989) (lf 9002902911963730853926) (lf 14832803989) (lf 14832803989)) (lf 3293455) (lf 837755301054070812)) (node (node (lf 101716973625493) (lf 115459526115402) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353229) (lf 130849266532426) (lf 16980353229) (lf 16980353229)) (lf 3391829) (lf 7896161319033439420456))) (node (node (node (lf 42334217707533) (lf 7896134315027861192776) (lf 42334217707533) (lf 42334217707533)) (node (lf 96718788214909369626001440) (lf 891794094777597964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1080995317913600174) (lf 7379400274593406222360)) (node (node (lf 12550660253) (lf 141298250317836) (lf 12550660253) (lf 12550660253)) (node (lf 1071978771065200838) (lf 9932455956) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1135045111048913082) (lf 8043600154838469885976)) (node (node (lf 828759099802157192) (lf 1157533967026012198) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 135804653068487) (lf 16375513130) (lf 135804653068487) (lf 135804653068487)) (lf 3490077) (lf 7895963155152276619294)) (node (node (lf 1107989974287311014) (lf 141303753916520) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1056861) (lf 3457393) (lf 1080958477025542188))) (node (node (node (lf 44531361898505) (lf 1135019264740130892) (lf 44531361898505) (lf 44531361898505)) (node (lf 9445588753034933305504) (lf 135247849406476) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1126035163149394130) (lf 7600770210677578252312)) (node (node (lf 14832345237) (lf 88520618311694) (lf 14832345237) (lf 14832345237)) (node (lf 14027399313) (lf 1107966880113295380) (lf 14027399313) (lf 14027399313)) (lf 1056893) (lf 7896134288639582126104)) (node (node (lf 61026184060971) (lf 10805133354) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564368585) (lf 137447141605418) (lf 14564368585) (lf 14564368585)) (lf 3391797) (lf 7379481348182792060968)) (node (node (lf 12416622761) (lf 1098953083653816328) (lf 12416622761) (lf 12416622761)) (lf 9445732885817342951584) (lf 3506557) (lf 9298059828740921819182))))) (node (node (node (node (node (lf 155655) (lf 9150512897748741242926) (lf 155655) (lf 155655)) (node (lf 16711622809) (lf 9126920200) (lf 16711622809) (lf 16711622809)) (lf 958569) (lf 6198790635077291409424)) (node (node (lf 114359947894920) (lf 9298239990318203011150) (lf 114359947894920) (lf 114359947894920)) (node (lf 1630279) (lf 15972810764) (lf 1630279) (lf 1630279)) (lf 8121131061) (lf 9150296712871999160344)) (node (node (lf 14966841503) (lf 10804871182) (lf 14966841503) (lf 14966841503)) (node (lf 1522266157846528083) (lf 9002758795676143108132) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105585) (lf 7896161310237346398232)) (node (node (lf 61026049810447) (lf 130852689133610) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711884953) (lf 130855172161606) (lf 16711884953) (lf 16711884953)) (lf 3408193) (lf 7379508369780556333096))) (node (node (node (lf 581639) (lf 8043681235024925491252) (lf 581639) (lf 581639)) (node (lf 8389107741) (lf 747672311913824264) (lf 8389107741) (lf 8389107741)) (lf 62129453998121) (lf 7895918111459421437968)) (node (node (lf 116558702772373) (lf 10805583884) (lf 116558702772373) (lf 116558702772373)) (node (lf 57729259986953) (lf 344078) (lf 57729259986953) (lf 57729259986953)) (lf 69827109511223) (lf 756688308737998872)) (node (node (lf 12080971941) (lf 141297176625172) (lf 12080971941) (lf 12080971941)) (node (lf 12544200349672429731860) (lf 11140415526) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3547567) (lf 756690507761254428)) (node (node (lf 11879686313) (lf 16510099574) (lf 11879686313) (lf 11879686313)) (node (lf 6241820701) (lf 16509747304) (lf 6241820701) (lf 6241820701)) (lf 3244363) (lf 9297996775047603634216))) (node (node (node (lf 110512261177481) (lf 7896107285733515526202) (lf 110512261177481) (lf 110512261177481)) (node (lf 8523341871) (lf 8781596009781667708936) (lf 8523341871) (lf 8523341871)) (lf 69826572574799) (lf 9298086833846011674640)) (node (node (lf 1677893641) (lf 88519813693448) (lf 1677893641) (lf 1677893641)) (node (lf 1810637) (lf 135247849668622) (lf 1810637) (lf 1810637)) (lf 136905775554777) (lf 9297942723055982067736)) (node (node (lf 22542605918217) (lf 747687708901818404) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376054867) (lf 9076743931454231822374) (lf 6376054867) (lf 6376054867)) (lf 3211543) (lf 963856090620674076)) (node (node (lf 846777897163456660) (lf 141303619682378) (lf 846777897163456660) (lf 846777897163456660)) (lf 8523604059) (lf 3408225) (lf 981877086199955496))) (node (node (node (lf 25840603766799) (lf 9298122893429356281928) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105535) (lf 1098959680723648524) (lf 2105535) (lf 2105535)) (lf 111225898279995991730552880) (lf 8855139800492854706200)) (node (node (lf 1532063) (lf 108862456250380) (lf 1532063) (lf 1532063)) (node (lf 5436448841) (lf 9932718100) (lf 5436448841) (lf 5436448841)) (lf 14020102025499227422780) (lf 7600896311467144855576)) (node (node (lf 1417261) (lf 91270270484518) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 108858631045162) (lf 1777753) (lf 1777753)) (lf 3260711) (lf 7600842271570151194654)) (node (node (lf 1515577) (lf 1157562559160598638) (lf 1515577) (lf 1515577)) (lf 2105567) (lf 3408249) (lf 7822239238048180518958)))) (node (node (node (node (lf 2483101701) (lf 963865986225324078) (lf 2483101701) (lf 2483101701)) (node (lf 16845889723) (lf 6124985639985762959368) (lf 16845889723) (lf 16845889723)) (lf 16040911047) (lf 7895891089861657165840)) (node (node (lf 172051) (lf 1117009264277127252) (lf 172051) (lf 172051)) (node (lf 1468220762355195910) (lf 6979928076) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 134706483601589) (lf 6420223625954293252120)) (node (node (lf 270361) (lf 108862456250382) (lf 270361) (lf 270361)) (node (lf 1522266157846519826) (lf 1125990074983727140) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3219847) (lf 963853891597418520)) (node (node (lf 104465417232550) (lf 141304022384682) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832853203) (lf 14093533258) (lf 14832853203) (lf 14832853203)) (lf 3547567) (lf 8043591156435308150824))) (node (node (node (lf 22541129293829) (lf 7822320307239519846454) (lf 22541129293829) (lf 22541129293829)) (node (lf 16980091067) (lf 1098953083654062088) (lf 16980091067) (lf 16980091067)) (lf 16846282987) (lf 7600833256674315042832)) (node (node (lf 2080579603) (lf 141296371073032) (lf 2080579603) (lf 2080579603)) (node (lf 14027399367) (lf 135247849406478) (lf 14027399367) (lf 14027399367)) (lf 136905775538359) (lf 7600833261072361553944)) (node (node (lf 1324083581899038726) (lf 1157533965818052628) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 121510330785941) (lf 11140923430) (lf 121510330785941) (lf 121510330785941)) (lf 3227913) (lf 7527055294175667142684)) (node (node (lf 16174686377) (lf 141300532330566) (lf 16174686377) (lf 16174686377)) (node (lf 14832853205) (lf 135256305746036) (lf 14832853205) (lf 14832853205)) (lf 3391821) (lf 7896107275837910876200))) (node (node (node (lf 109962438246537) (lf 900822188511789114) (lf 109962438246537) (lf 109962438246537)) (node (lf 12819325087) (lf 90162369511436) (lf 12819325087) (lf 12819325087)) (lf 1648386740367253550) (lf 1134986279391297552)) (node (node (lf 119307280490633) (lf 1157559253780561928) (lf 119307280490633) (lf 119307280490633)) (node (lf 52232104534087) (lf 135247849914382) (lf 52232104534087) (lf 52232104534087)) (lf 2056315) (lf 7600869289869380583448)) (node (node (lf 97318121824421) (lf 1157555957124677668) (lf 97318121824421) (lf 97318121824421)) (node (lf 7986733143) (lf 1125991174495862822) (lf 7986733143) (lf 7986733143)) (lf 3424537) (lf 6346436652957855711262)) (node (node (lf 1499191) (lf 115459526295634) (lf 1499191) (lf 1499191)) (lf 14967070935) (lf 3211631) (lf 7527055302971760164908))) (node (node (node (lf 43433863667727) (lf 9298239987019668127816) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105533) (lf 11140382732) (lf 2105533) (lf 2105533)) (lf 1153054011731607728) (lf 6346391613663047041048)) (node (node (lf 1286173) (lf 10805379084) (lf 1286173) (lf 1286173)) (node (lf 14027448525) (lf 134150351650836) (lf 14027448525) (lf 14027448525)) (lf 16980598973) (lf 7896107267041817853976)) (node (node (lf 33538124898317) (lf 1157559255793827878) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973385241) (lf 1126008766681628714) (lf 5973385241) (lf 5973385241)) (lf 3244331) (lf 7896134291938117009438)) (node (node (lf 3825541145) (lf 747672307484426248) (lf 3825541145) (lf 3825541145)) (lf 2105565) (lf 3506553) (lf 819750798149206062)))) (node (node (node (node (lf 1006706695) (lf 9150666020136072118318) (lf 1006706695) (lf 1006706695)) (node (lf 4094124077) (lf 7748299118475156291592) (lf 4094124077) (lf 4094124077)) (lf 15503777959) (lf 7600761199080276983824)) (node (node (lf 29139004497941) (lf 1135024762298269782) (lf 29139004497941) (lf 29139004497941)) (node (lf 127008023060679) (lf 1108016358136594444) (lf 127008023060679) (lf 127008023060679)) (lf 139104664330421) (lf 7379454317788934766616)) (node (node (lf 1319065) (lf 130852689133582) (lf 1319065) (lf 1319065)) (node (lf 133605361377491) (lf 11006705700) (lf 133605361377491) (lf 133605361377491)) (lf 3293443) (lf 6198817663272125448220)) (node (node (lf 1071961176731410598) (lf 2105418) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1126021967399051474) (lf 16509747274) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3342663) (lf 7896026211044618059816))) (node (node (node (lf 40133852274697) (lf 918834387998048310) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992669) (lf 115457848393736) (lf 12684992669) (lf 12684992669)) (lf 16174915757) (lf 783705508455759888)) (node (node (lf 5838921753) (lf 738678858701897736) (lf 5838921753) (lf 5838921753)) (node (lf 972891882211819656) (lf 851982) (lf 972891882211819656) (lf 972891882211819656)) (lf 1117028513516011702) (lf 6715398552731947221016)) (node (node (lf 127005338443943) (lf 88520618999828) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443449557) (lf 137450094542886) (lf 16443449557) (lf 16443449557)) (lf 3293453) (lf 7896026204447548293148)) (node (node (lf 64324987297813) (lf 1071965573770756166) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804045) (lf 1071965570348154950) (lf 14832804045) (lf 14832804045)) (lf 3227987) (lf 918826691416653864))) (node (node (node (lf 42332338626565) (lf 9298239979323086733370) (lf 42332338626565) (lf 42332338626565)) (node (lf 499769) (lf 747678904554258444) (lf 499769) (lf 499769)) (lf 131407411798191) (lf 6420169582758764707864)) (node (node (lf 972878685320454280) (lf 81372517662732) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 61028197523471) (lf 747678904822841364) (lf 61028197523471) (lf 61028197523471)) (lf 69827243499579) (lf 7600878297068635340824)) (node (node (lf 101716168319113) (lf 141298384584742) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609976631495) (lf 14093533226) (lf 122609976631495) (lf 122609976631495)) (lf 3391773) (lf 6862945487022662680606)) (node (node (lf 135802102669479) (lf 1157560358258262098) (lf 135802102669479) (lf 135802102669479)) (lf 14967038111) (lf 3342703) (lf 7896107278036934131756))) (node (node (node (lf 1187857) (lf 1135017065716875336) (lf 1187857) (lf 1187857)) (node (lf 1450145) (lf 108856349114380) (lf 1450145) (lf 1450145)) (lf 16846348531) (lf 6862900447727854010392)) (node (node (lf 10478164998020239958036) (lf 141303619682316) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16174948557) (lf 81370840383508) (lf 16174948557) (lf 16174948557)) (lf 115457138711701987074490430) (lf 900803496814116888)) (node (node (lf 12684992677) (lf 2105386) (lf 12684992677) (lf 12684992677)) (node (lf 14564384969) (lf 115455700910122) (lf 14564384969) (lf 14564384969)) (lf 3440941) (lf 7379472340983537303592)) (node (node (lf 12416639145) (lf 945830694041518088) (lf 12416639145) (lf 12416639145)) (lf 1777825) (lf 3391869) (lf 7822320302841473335342)))) (node (node (node (node (lf 122887) (lf 1135002772065714222) (lf 122887) (lf 122887)) (node (lf 4094074909) (lf 9076464691784659927048) (lf 4094074909) (lf 4094074909)) (lf 8121032777) (lf 6346391609265000529936)) (node (node (lf 117108525703317) (lf 1117024657439916144) (lf 117108525703317) (lf 117108525703317)) (node (lf 126457663258823) (lf 11006148622) (lf 126457663258823) (lf 126457663258823)) (lf 1135041812513849524) (lf 7895963151853741735960)) (node (node (lf 2751766533) (lf 141304022384654) (lf 2751766533) (lf 2751766533)) (node (lf 133055538430163) (lf 137449960325156) (lf 133055538430163) (lf 133055538430163)) (lf 3416479) (lf 7895918118056491204636)) (node (node (lf 7583703057) (lf 2105448) (lf 7583703057) (lf 7583703057)) (node (lf 8389369947) (lf 134154512400466) (lf 8389369947) (lf 8389369947)) (lf 3490121) (lf 7379535391378320605224))) (node (node (node (lf 79791760533807327459983364) (lf 1080963974583681078) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228341791) (lf 891787499989942280) (lf 4228341791) (lf 4228341791)) (lf 131957100478636) (lf 7600977371862391160848)) (node (node (lf 10256632915856673882118) (lf 88519813447688) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 181425459019851) (lf 16778215438) (lf 181425459019851) (lf 181425459019851)) (lf 113643749955258445950943288) (lf 7822203197156533583896)) (node (node (lf 126456052383911) (lf 1098966829697499156) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443416725) (lf 9076689888258703278118) (lf 16443416725) (lf 16443416725)) (lf 3440913) (lf 9150485866255372320796)) (node (node (lf 134702591025317) (lf 141301337702474) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832738461) (lf 1071972167417921618) (lf 14832738461) (lf 14832738461)) (lf 3424597) (lf 954855488435683368))) (node (node (node (lf 42333143932933) (lf 8855365006862502707272) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564861) (lf 81368826675212) (lf 1564861) (lf 1564861)) (lf 1080995317645164718) (lf 7526974227183351070744)) (node (node (lf 14698143901) (lf 91270269943820) (lf 14698143901) (lf 14698143901)) (node (lf 122059751022790) (lf 891794094777778196) (lf 122059751022790) (lf 122059751022790)) (lf 1135045110511911098) (lf 9150404799263056248856)) (node (node (lf 32438747504683) (lf 91270270238758) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571270) (lf 16509747242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359007) (lf 9150341752166807830558)) (node (node (lf 135252682408119) (lf 141304022384744) (lf 135252682408119) (lf 135252682408119)) (lf 106390194915959185433296928) (lf 3482023) (lf 1135001672554086444))) (node (node (node (lf 44531361882121) (lf 8855401038958056620110) (lf 44531361882121) (lf 44531361882121)) (node (lf 14295867593) (lf 13288128524) (lf 14295867593) (lf 14295867593)) (lf 2007157) (lf 7822131139562495524888)) (node (node (lf 990895282853224596) (lf 141297176444942) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 16174948497) (lf 91270471270436) (lf 16174948497) (lf 16174948497)) (lf 1056889) (lf 8043708241229526974488)) (node (node (lf 25841409253391) (lf 17247584298) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885013) (lf 1126035154961088554) (lf 16711885013) (lf 16711885013)) (lf 3424565) (lf 7600842277067709333544)) (node (node (lf 12416622745) (lf 1107960283042775048) (lf 12416622745) (lf 12416622745)) (lf 1925351) (lf 3359103) (lf 900815591442022446))))) (node (node (node (node (node (lf 141838207991812) (lf 9298086850338686091310) (lf 141838207991812) (lf 141838207991812)) (node (lf 1531963) (lf 891787497707782152) (lf 1531963) (lf 1531963)) (lf 860197) (lf 6346364587667236257808)) (node (node (lf 114361021759633) (lf 1117005965742243918) (lf 114361021759633) (lf 114361021759633)) (node (lf 1468220762757857351) (lf 16375513100) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66528305913909) (lf 9297870665461944008728)) (node (node (lf 122058542678175) (lf 17247322126) (lf 122058542678175) (lf 122058542678175)) (node (lf 12470404365078758055954) (lf 9224119724561060380708) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 3162371) (lf 954846692342661144)) (node (node (lf 61026049777679) (lf 141303216980010) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794139) (lf 134153707094086) (lf 1794139) (lf 1794139)) (lf 3473729) (lf 7600869298665473605672))) (node (node (node (lf 4765048839) (lf 918833288486420532) (lf 4765048839) (lf 4765048839)) (node (lf 12685107381) (lf 9002758780282980319240) (lf 12685107381) (lf 12685107381)) (lf 66527500509225) (lf 711647914417700880)) (node (node (lf 116560313385109) (lf 108862456733766) (lf 116560313385109) (lf 116560313385109)) (node (lf 12101532535098593321030) (lf 108856349114382) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 66528440148023) (lf 6420241640352802766872)) (node (node (lf 12081004709) (lf 10805739540) (lf 12081004709) (lf 12081004709)) (node (lf 12544308438262711230484) (lf 108862791794726) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3383707) (lf 7379472334386467536924)) (node (node (lf 11879686289) (lf 17248993398) (lf 11879686289) (lf 11879686289)) (node (lf 8389369933) (lf 16778215528) (lf 8389369933) (lf 8389369933)) (lf 3260747) (lf 837761898123837480))) (node (node (node (lf 110512261243017) (lf 8043681238323460374586) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341855) (lf 9002956938666584981512) (lf 8523341855) (lf 8523341855)) (lf 69826572574767) (lf 927820696531877904)) (node (node (lf 3825410069) (lf 141296371826696) (lf 3825410069) (lf 3825410069)) (node (lf 1695823) (lf 115455700910094) (lf 1695823) (lf 1695823)) (lf 1153058410315284696) (lf 783709906502271000)) (node (node (lf 57727112241189) (lf 90170758610980) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426781003847) (lf 1071947978162110502) (lf 65426781003847) (lf 65426781003847)) (lf 3227927) (lf 1080949680932519964)) (node (node (lf 1098981675520925860) (lf 135250735710282) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6376087583) (lf 3440993) (lf 1080956278002286632))) (node (node (node (lf 43432789811215) (lf 963880279876485192) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548473) (lf 1107966880112607244) (lf 1548473) (lf 1548473)) (lf 13577380161131920359472) (lf 9150287705672744402968)) (node (node (lf 1794207) (lf 10805133324) (lf 1794207) (lf 1794207)) (node (lf 7583965261) (lf 115458653700116) (lf 7583965261) (lf 7583965261)) (lf 14020102025498824769596) (lf 7896044216647034552344)) (node (node (lf 26941055131661) (lf 141298385092646) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973401685) (lf 1071965570347876394) (lf 5973401685) (lf 5973401685)) (lf 3309863) (lf 8855220868584682405918)) (node (node (lf 3825655861) (lf 1157560360539963508) (lf 3825655861) (lf 3825655861)) (lf 1826977) (lf 3424633) (lf 7896026214343152943150)))) (node (node (node (node (lf 1409392645) (lf 8855419035764380090414) (lf 1409392645) (lf 1409392645)) (node (lf 137451705696443) (lf 666607514460258312) (lf 137451705696443) (lf 137451705696443)) (lf 16040911015) (lf 8043465042451602014224)) (node (node (lf 5570207763) (lf 1135023662786642004) (lf 5570207763) (lf 5570207763)) (node (lf 1468220762757849094) (lf 134148203823116) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 139104933028053) (lf 6641584554839210524696)) (node (node (lf 270353) (lf 10805133326) (lf 270353) (lf 270353)) (node (lf 120410953392339) (lf 108862657576996) (lf 120410953392339) (lf 120410953392339)) (lf 3227907) (lf 1080947481909264408)) (node (node (lf 1071961176731410598) (lf 13288874054) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 852042) (lf 14967070931) (lf 14967070931)) (lf 3211591) (lf 7379517376979811090472))) (node (node (node (lf 40133315338245) (lf 7896107283534492270646) (lf 40133315338245) (lf 40133315338245)) (node (lf 12685058221) (lf 1125974681820938248) (lf 12685058221) (lf 12685058221)) (lf 16980467885) (lf 7895981161854204739600)) (node (node (lf 5838675987) (lf 88519812956168) (lf 5838675987) (lf 5838675987)) (node (lf 14564270279) (lf 13288128526) (lf 14564270279) (lf 14564270279)) (lf 135805995245751) (lf 7895981166252251250712)) (node (node (lf 1324087979945549830) (lf 88520618754068) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 16443416787) (lf 130853024677926) (lf 16443416787) (lf 16443416787)) (lf 3326217) (lf 7600842270470639566876)) (node (node (lf 16174686353) (lf 945864784204152902) (lf 16174686353) (lf 16174686353)) (node (lf 14832853197) (lf 137455329034356) (lf 14832853197) (lf 14832853197)) (lf 3457357) (lf 9150485872852442087464))) (node (node (node (lf 109962438312073) (lf 8855364999165921312826) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819292335) (lf 114700) (lf 12819292335) (lf 12819292335)) (lf 1648379043718479918) (lf 5829873772398985314328)) (node (node (lf 828750302635262088) (lf 10804641804) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 61028197556295) (lf 137447141605390) (lf 61028197556295) (lf 61028197556295)) (lf 69827377979483) (lf 7896017195049270280216)) (node (node (lf 101716168335525) (lf 1098968479837356068) (lf 101716168335525) (lf 101716168335525)) (node (lf 7986667591) (lf 9003083055948826001446) (lf 7986667591) (lf 7986667591)) (lf 3473689) (lf 6420223629252828135454)) (node (node (lf 7986421815) (lf 141301337882706) (lf 7986421815) (lf 7986421815)) (lf 14967070927) (lf 3244399) (lf 819749698637578284))) (node (node (node (lf 9961593097067841052678) (lf 1080973870188331080) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1515697) (lf 91266444738572) (lf 1515697) (lf 1515697)) (lf 16577896691) (lf 6420178589958019465240)) (node (node (lf 51131384569877) (lf 17247830028) (lf 51131384569877) (lf 51131384569877)) (node (lf 14027448521) (lf 135249863294996) (lf 14027448521) (lf 14027448521)) (lf 9445872513900345000124) (lf 8043681219631762702360)) (node (node (lf 90671650296583557193433100) (lf 1157560355305472038) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8120901705) (lf 6979928106) (lf 8120901705) (lf 8120901705)) (lf 3309867) (lf 1080950780444147742)) (node (node (lf 8120639529) (lf 74769609359368) (lf 8120639529) (lf 8120639529)) (lf 1810593) (lf 3187075) (lf 7600896323561772761134)))) (node (node (node (node (lf 73735) (lf 9298239972726016966702) (lf 73735) (lf 73735)) (node (lf 4094124061) (lf 666607518621007880) (lf 4094124061) (lf 4094124061)) (lf 8121098345) (lf 7895909104260166680592)) (node (node (lf 46731190542357) (lf 9298239996915272777818) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023109831) (lf 738671705165299726) (lf 127008023109831) (lf 127008023109831)) (lf 1135043461982863572) (lf 7527028270378879615000)) (node (node (lf 1319057) (lf 141303216979982) (lf 1319057) (lf 1319057)) (node (lf 1089990970954121427) (lf 130852890460196) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3318163) (lf 6346391615862070296604)) (node (node (lf 130854635823270) (lf 14094180434) (lf 130854635823270) (lf 130854635823270)) (node (lf 1810525) (lf 16778215498) (lf 1810525) (lf 1810525)) (lf 3408201) (lf 8043600163634562908200))) (node (node (node (lf 40134926016521) (lf 8855392018564662329398) (lf 40134926016521) (lf 40134926016521)) (node (lf 16980091037) (lf 9127657480) (lf 16980091037) (lf 16980091037)) (lf 16980222125) (lf 7379517363785671557136)) (node (node (lf 3691241491) (lf 747686057956655112) (lf 3691241491) (lf 3691241491)) (node (lf 1486237360290627659) (lf 15972810766) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 9150697582724241866934) (lf 6862972505321892069400)) (node (node (lf 127005875314855) (lf 141297177133076) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564368533) (lf 7748524314949199642662) (lf 14564368533) (lf 14564368533)) (lf 3211535) (lf 819740902544556060)) (node (node (lf 11363464596172608667668) (lf 1157559257941311558) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16980353237) (lf 115455700910154) (lf 16980353237) (lf 16980353237)) (lf 3277139) (lf 7822347321140702724136))) (node (node (node (lf 24740957921293) (lf 9298276008120105762874) (lf 24740957921293) (lf 24740957921293)) (node (lf 499745) (lf 81366679191564) (lf 499745) (lf 499745)) (lf 1080995317913796814) (lf 6715317487938654404632)) (node (node (lf 7969822190145161560200) (lf 141297176444940) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 131405666967751) (lf 91269397528596) (lf 131405666967751) (lf 131405666967751)) (lf 139105067229371) (lf 7822239225953552613400)) (node (node (lf 828755251310133384) (lf 11141390374) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 135804653068499) (lf 852010) (lf 135804653068499) (lf 135804653068499)) (lf 3440925) (lf 7379454321087469649950)) (node (node (lf 135802505322663) (lf 141303216980072) (lf 135802505322663) (lf 135802505322663)) (lf 14966972575) (lf 3408241) (lf 9150485875051465343020))) (node (node (node (lf 9346855575561) (lf 1080976069211586636) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105521) (lf 4966400012) (lf 2105521) (lf 2105521)) (lf 16577880275) (lf 7379409281792660979736)) (node (node (lf 10478164998020239958028) (lf 141303753916428) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14027432081) (lf 945837292588253204) (lf 14027432081) (lf 14027432081)) (lf 2105473) (lf 7600977376260437671960)) (node (node (lf 103365905588388) (lf 108862456250410) (lf 103365905588388) (lf 103365905588388)) (node (lf 16711885015) (lf 1098993765584617514) (lf 16711885015) (lf 16711885015)) (lf 3457325) (lf 7600833269868454576168)) (node (node (lf 12416639129) (lf 74773770108936) (lf 12416639129) (lf 12416639129)) (lf 2105553) (lf 3416479) (lf 8855337970971087274030)))) (node (node (node (node (lf 2617368583) (lf 819754096684089396) (lf 2617368583) (lf 2617368583)) (node (lf 8389107765) (lf 90169080578056) (lf 8389107765) (lf 8389107765)) (lf 8121032745) (lf 7379409277394614468624)) (node (node (lf 117110136316053) (lf 1135039055949430896) (lf 117110136316053) (lf 117110136316053)) (node (lf 126458200129735) (lf 11140382734) (lf 126458200129735) (lf 126458200129735)) (lf 1135043461982617780) (lf 8043537104443686584344)) (node (node (lf 3020201989) (lf 738678859507204116) (lf 3020201989) (lf 3020201989)) (node (lf 133055538446547) (lf 891802893152731172) (lf 133055538446547) (lf 133055538446547)) (lf 3449251) (lf 6420223628153316507676)) (node (node (lf 11879702701) (lf 15973228654) (lf 11879702701) (lf 11879702701)) (node (lf 6241869853) (lf 135254024044626) (lf 6241869853) (lf 6241869853)) (lf 3539273) (lf 7822257249148155150376))) (node (node (node (lf 79791760605864921497911300) (lf 1116992771602710582) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228309039) (lf 9002902895471056437256) (lf 4228309039) (lf 4228309039)) (lf 138554170245292) (lf 7896125277042280857616)) (node (node (lf 10256777031044749737990) (lf 141296371580936) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 1679437) (lf 108858631045134) (lf 1679437) (lf 1679437)) (lf 113643749955258445950812216) (lf 7895990173451506008088)) (node (node (lf 126456052433063) (lf 1157559254585868308) (lf 126456052433063) (lf 126456052433063)) (node (lf 9003002018649834406036) (lf 91266445033510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490065) (lf 900805695837372444)) (node (node (lf 103915996881045) (lf 17247830090) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826911) (lf 9003083080138081812562) (lf 1826911) (lf 1826911)) (lf 3359067) (lf 8043744278822639026216))) (node (node (node (lf 42334217805837) (lf 927851482857455688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564857) (lf 945837291111350284) (lf 1564857) (lf 1564857)) (lf 1076488969238724782) (lf 7600761203478323494936)) (node (node (lf 1532061) (lf 10804871180) (lf 1532061) (lf 1532061)) (node (lf 130856783577295) (lf 81368826855444) (lf 130856783577295) (lf 130856783577295)) (lf 9298289549712696230074) (lf 9297978751853001097240)) (node (node (lf 163830319906859) (lf 141298384846886) (lf 163830319906859) (lf 163830319906859)) (node (lf 999917878962176198) (lf 16778215466) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162407) (lf 7527046288075924013086)) (node (node (lf 135252279746726) (lf 1157559260625666158) (lf 135252279746726) (lf 135252279746726)) (lf 1827037) (lf 3506545) (lf 9150395804158429397038))) (node (node (node (lf 82209907429036952849072136) (lf 963883578411368526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1671368) (lf 606220) (lf 1671368) (lf 1671368)) (lf 8389599349) (lf 7895918115857467949080)) (node (node (lf 4228112399) (lf 90170758299662) (lf 4228112399) (lf 4228112399)) (node (lf 8855378520966094717072) (lf 7305658340891777351716) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1056881) (lf 9150512885654113337368)) (node (node (lf 61026049810471) (lf 115459526115370) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564368537) (lf 13288161350) (lf 14564368537) (lf 14564368537)) (lf 3359035) (lf 9150368779262130241576)) (node (node (lf 16711622837) (lf 666607512983814152) (lf 16711622837) (lf 16711622837)) (lf 1990887) (lf 3383707) (lf 918829989951537198))))))
set_option maxRecDepth 524288 in
private def p19055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14742bf858504b607a435082090702135426883fb0d3e0ec435144b581ba094c128824d04ca098412e823901b600bc0158079021e002c0048029096a1f5c3ce825304a20934132826104721f4a3ebc65b0dea1b8c36984f9042e03c42a985550a4e14742bf858504b607a43788209099a135426886ef0de612441d884ee8fab11bc25947d3821e313c6298c51184e197c27c821701e2155428e858504b607a43e9815b0702132c0e18a588fa71bfc03486c2896b03741298251049a098406d802f005601e4087800b0012003425a87330f3b0f5c3ce47338e661bd23e8c2af05b91e76014879c89730bbc25c82b48f3b0bbc16e84b9852604fc0ac44b5821e313c613865f189a079c61840dd81b20372116c4b507fe12e206ec111020e0f541e883e507be0efc06d802b005a01ec087800b0012037411686510d4a1a7c34e84f9073e1c9c079869b0aa61554293851d0b7e17141ee834306d20e2c35084cd09aa133c24986930d46089c277422d801a002400580790056036c06e8111020e0f9461683d7021e1e740d0865f045a088462080f08f3b00a413d879d0f43002c3cfc00914b11e760df815a8f1b132c15a84c909161cfe20884ba845b1a9c03486ac81bb044408383d507a20efc06d802b005a01ec087800b00120034116878901ba1a3c32886a10d3e1a7410e873e8f1313e427e87108e7f0e7c0788369036d149629285ca81bb0034004800b01b6037239ec18d026a0a8415a422d8222041c1ea83d107ca0f7c1df810f01ba1a3c32886a50d3e1a7410e80f109f20e7c2a985550e4e149c28e869b0b7e17141a1838b099a135426786930d4608b439cc48f09dd0376088810707ca0372399c4f902dd1c8e09981d882df1b4c3658c690dc503760518c3f14a606940ba827a81b70444017802d00f201ec087800b0012003401480dd03ca097c13781fd040207dc102810707c20f441ea83d701a21c8c0b780db013a1ccc39c8c690f2e1e5439387928e731e843d187270f3d1cce3c687890e4e1e2a0b7c02d00160024006816f0e5706340c9840f02791c8e27c84fd0f910f0607981b787ba15542fb85c482df043c0b783c1043a03c42ab851f0afa06da1e0c72300d21c7a0b7c77900d21e1a06ec111019e2fb41b283e106fe0e0c1c28379020e08e4126825104a605bc06e809b0e561ccc1e084f909fa21ca1e0c73907320f044118c49105d1ce64128c4910611cce4308821105a13f4624472b909213f44218845108e1c9e1cc83c082df08e40b7879d0f5e1e3c390821709fa07a42bbcc2501e105be0548261047215dc39587330e7e1cf439c84f903d2056c0908727042a057412d816f0b0a17dc2b9457784c21f4407885550aae156428e851f0a4217142de857702b604843e983a5064a05c43ea87d709fa0d0a3e9c7d310861fd40ae816e8fa3097412a82170442210c42288490fa20e94623812108fa071a633c39707660ee4340867d07830f046334c69847631220e8c4fd037215ec28e85850bca096c0e884be98cf0d9c18183dd064a31962e285f70b75318e12586750472093c339868918c313e46244c5f87c20b722bac5010a061a1c34283a3044612041b5832702e216f42f485748b6308d4093815a8af30e9c0b882c10af217242d84c5d84b6302c62dc58318b317fc2fe45458be2151262bc4f70a02140c34486870d0a091462ac21f03d6312e2418c4a98a71ae403486e889531294254870a9893084c0f3825b189206da628c6c700d21c0a627c6b500d21b52626c6b300d21b3232fc65500d2197a625c1b904b631262bd85f70b09311e27e83270b7614742e285e507ba0d3425f4c45885610fa621c33d038d03e6336822104fa19e41d480f918831564290857702e130fe051812714a530f60d2822f0242236c46c827a98770694117812102ed30c610e8c30987304545f683f304f530de090815a986b11d42014c33824208bc0e34c3184760f6e1ed81b6985f10542014c2d845e069413d4c2b822a033a614c42b0805309e37280690d6d1d563aa82010ce930962ad825b0a461622611c40f0316117a610c6a318321ec260fc111022a19aa4aac97512e609ea4a9c95312aa09ea0ddc1bb183b053c09247638ec630643374c1b857e0aea60cc115070603525f6c11501a914de29b85f10b4515865f68560982f2fac2da4c1597de0c32609c40d08050d162f0853886870d141a183dc9823102c2014c0f8b1e14342d182b8981b000414544f589f20f2427a4c0b89f213d22edc4ff08ca161e12d85db0bba161a5eccbd9057530265ee856a980f070c09343db8af615f428e851f0b0a155c12d83db01f115262e88548980b14142808889088e22122c9c5c10b25300e15e8c0197b2058a5ffc17d02c515c615a82808a37146c2b84bfd8ade145e00385158a2e14525e8cbd105152fee28d856897f315a41478bf78a3616525fac5f10a6d2fce151827e97e30a3c5f7c58f17db17c42d94beb8bc216925f4c41710792f9e2e885b697cb05fc0af49e3803e061c09849b993c60b3c4dc4be38bde14c25f0c0070b4a2f7e2f0850e97bb2f0c0964bdb8952206a5ecc56f17af17042d44bd5857a2f4e1478bd19792168a5e7c50306b212c25e6c505101e204c22282bc979715bc0b14bc98be2163a5e3c5e10ad92f162b58bc38be215825e0c2cf051d) (ReplayFast.packedGroup 6 0xe760d084e3077e0bbc1ce8369078a044c29086d90e1613f463486e70456092c13d822d0e1a129447b452181761b7425c85210dc208b42a3c4a311ed1486089827b04961b8436884a304261b6c27ac3b30b7d12e60f584fd042208dc12d86df0b0a120c28e857b03710efe0d08113078a1b540f384f5077e1bfc27e8c690dca08ac13d850109721c0227ac24b0e06318437244e38d9a0da4247c6cf01760f14364439d85de068428184cb077e148426482b508de093c39f421780ca044c32f86b3042e0f841f483f30715085e1778065020203fc08782170d8613f40f583690d7e02ec104848f073a140436284b9843e312a1cec113073a0fea247c3b307721b0439386bc873b07ac27e83cf0d821b1c25182130d6e15dc0d286a7043605c612d85850a3a15cc0b8421383d613f4109436985de0a4415a421780ca040407f8113021e140c2658521099211f435f84a10e661b0436384f90e4e1af4247839d0d89055e014800d001601ec03c802b005e036406d821d021e19c40ab81790342318c1e28673042e0efc342421781b6044c06c802b00f2043c005800d0006000427e81eb18d2085c33a8073045614e413d85110a02151c34380bf043e120c1b481d0878b06840998158842f07ac27e811318d219d4115827b0a02141434486870d06090c252821f088a085c27a43bf8226140c2d8827a82af043c32f876302ae09361ba838106f619fc342867d09fa091639380e10d01055e3388c5705de044c290867f02ae091434284fd0499091626584c908fa128439986890d0213e41e282450e4e19f42478687073b087c1ce84cf052713cc27185fd0bfe17ca0abc2ef056a0a4c25c813f034a049c0ab424d849a319c1fd424d83d613f41df83cf0d021a2425182450ab215dc33a8213842613541264577822608ac124827a8ab309140f584fd034a06b433686830436111c62e452185de044c1e983fb07720ef4141423f867a029a10ec113019e306404e828081e3093c39140db81b609bc12f81e501b200ac0168079021e002c00480f1047e19ac328806501fe1a341e88577043a1a3c0f9872a87a313e4352423f84de097c0f281fd03ee0814395810f047e019407f87790e3e0f443bf423f8e2a1d443ae87530e9e087427e823f0aed03c606d826f04be079406c802b00f2002c004800d03f607d4100820301e21484529814f0319148608782090a42019411f864f0ce20f4434245218cde195435986c301fe0f4610e84fd0aed0f0603480670cdd03c606d820103f6028a06dc0d9005e00ac016807b021e002c004802901b603c434a87570e422fb4080836506fe0e143d587af074a13f41e040f181b60364015802d00f6043c0058009001a00a460c866b00ca019c346869901e2235c52988d3024a048c399822f033e03ac07cc24b04f503ce238840281e3306432880a504fa1a5c1d480f30ab214842d782c081b70364017802b00f2043c0058009001a036c07c86770cb6019407f81010d721e8446b88d511a603c412e83d081e30684078873d04f61aa4114818d026605ba3d0c65b01461cf412e82650496093c3eb473d81e230f435440f981f21e8226bc58f051903e626b826504c6036c06c802f005600a4052837b0e7a092c07583ad01f20bbc2dfc3cf07f503e606d80a501b2135c0148009005600bc2df873d049603ac1278c3b04ca098c03c800b001a043c3e883cd01f11f4619883ad06f6043c1fd82ad06be03e607c80670daa02ec37d40f981f2193a39ec37b04ca098c32f82ef0e7a03ac1e783ad07f51cf61bd8261049212e226bc4d70f411ce61bd833e8cbf197c1ed44d78b7e036c06c802f005600240068029014a1ce40d084d701d60eb439e83cf0fea06fc47088e304f51cf605281a10e7a056a3cec3cd07f51cf60d0818d026a064c1d6837b037e1e741988395085a100c23a836108ae0be439e44d7834200340048c3d04fa06340c98135044e083c216840309ae10fa39cc0a50cbe0f6c3e880eb075a0f3c3fa87d30e711fd646d88d907151ce61e783ad06f60cc439c83948fa3029411387d118861f4e13b82ef06f6070c0a684cb03b20ad41048291045a2a240e98a6c8fa3089c1bd879d0e72083a3cec3e507ce09ea39cc2ef05be0b74206842d080612e423a81dc87630f3c17783b08e670f3c2bf838a8cbf01a403387628b7f036c0058009014629622bfc3ad075e0a0a25ac24b049e1cca1edc67b00ca1aea1e8c24b049e1f5c39943b182b2062c16f41cf81761b52078c1a1044203c42a985550a4e14742fe8585031a064c09984430da61bd427c8c0b039e096a1c5c2ef0fa20fea104c67300ca1ad206dc02901b5037616e82df081a0a7a06dcbed07060dfc14040d9805e00ac016807900f6002c004800d0052036c06e80d904110936279821798b6096a104c11104be041c1ea83d107be0efc1398267021e082432886a50d3e1a7427c839f0e4e03cc34d85530aaa149c28e85bf0b8a0f741a1836907161a8426684cf0e721a8a104c11104be041c1eb83d507c60f840f2810f03f607d4104821701ca1cca10bc26f04be1cf2104c10f18a2197c6268c4f043a090c1ed40dd81b203741298251049a099411c80db022200bc015802d00f2043c0058009096a1a5432886a50d261a4434684f9042e01a407886990aa615541eb82ef0a4e)) (q (ReplayFast.packedGroup 6 0x4ea067c5030a02125c190833d065e24ec4e8807b811e01e61c4830a805b00bc015802d00f201ec087800b001a00a406c80db0226033c13980f101f219ac34a80ff0202019c34c83d1026a05c41f083e9071504d6177827302260ee41bd83fb042e0f4c34f86a50d3a02ec34881f903e61a8434784a30426037c34940f981e2043c0fd81f5040604d407c80ff0202019c0ab86f109fa037c0b74157840607d40fd827303ca0824108821d02ae0a4c36c86cf0e160dac24381d104361abc137826704be079a10ec20303ea07ec137826704be079436686d50dfe1be41b5848703a2086c0f386ac8423044c1a080bb05261b5436486dd06d6121c62384fd072e09341e7838a8413080c0fa81fb06f6082410883690db21b3c38584fd18d2037c3734211840607d40fd86cd0daa1bfc27e8c6901be1b92104c37b040607d40fd827301761b5436486dd05de085c36d86e10946084c06f86d081f3080c0fa81fb021e19c407c867283cf06340a78176839f044c07e413583ea03c41e0820907b604d403280bb0d721afc0abc37506d104d607881f50412080c0fd810f0ce203e634284fd18d2037c3aa40f184de099c0f28113021e07f410081f7040a03e40808067026a1e143c787af01761eb41bc80d1013a1eac1b5848703a2086c0788774826b08140fb820103fa09cc0f281130706034404e813505de085c0e781570f161f043dd87bf09fa0dac24383990485073e05d87970f061e4c3cc839906d6121c623413584de099c0f287b90f0e1e443db836b090e074410d80f10eed03e610281f7040207f4137826703ca044c3ab87510ea61d741c180d1013a1d641b5848703a2086c3a680f1824a05da067c0db01b200bc015802d00f201ec087800b0012003401480f1019e19ac34a806501fe0404033868d0d3203e409a84f70a02140c61086a1039e091434d413587a20efc34d817106ea1a7439380e10d3d03e634780f909ee14042818c2118aa1a8207cc68f0d2a0bbc08983d1026a1a6c0b8836507c20dd41c0869d0d4202ec0f584870d22311c12783a301f21a8a0b8c69b05de085c0ab869f0e4e1a7209ac69506f604d20abc2ef02260f4c0ab41358d1e1a54177811307720fec1e986a50d3a13e405d8691049e04d413d819f0d16086c0f386a103d605c20f3c3b9022603f419e84ca826b1a541088235046e1a2c610857904fa1a5a067c113021e033c5f68c19013602741b283e107e20fcc1c283790eae1e143d587af0f5a0194033848703d602ec3bd87a9188e1e3c1d1824f0f6203e611b827b05be06240ec40f181b6044c06c802f005601e403d810f001600240068029043a03e433b806501fe040403386b90dd20684078823103ce09ec09a824b049e0d9437a86e30da602ec376837306ee1bac37884a50916038437741e789ee140428186f30de2235c05082450dd504d611881a1022609ec12786d301761bb41e9828102260ee41fd82ed04fd03c60d081130d9612d4078827b09ee140428186f318aa1bc2078c22b046e1bcc27d80f102dd03e6014800d0012002c03d8079005600bc06c80db043a044c08780f90462079c07f8101026a0d941f9837507020dec11c81a104f6092c127829305821b6438686e70952122c07087088583093c3c480e1049908e6032810f0d7e1b0c35e84fd0e4e0384360413580ce040407f810f047204d427b85010a06073c16083690dfe1c0437c824586d60912160c3c50a0608b416086d90e1a12a447b42c18a0602ec37085470db90a4e36b80bb0e09073e05088d6826b0684118811304f6092c12781350f12073c1b487030dca1b5437f84a5077e1be41b5848b0dfa0ecc1e683fb05e61bdc1d083dd0b8a14742d682c0839f08c408981a104f6092c12781350f12073c1778217077e093436c870b0e1a1b9c382870906d612a4245424d81761b5c39386da826b132c2498135099211f4248836909421c0438186e50df213ec149423982020194087865f06d21afc1df86bd06ce08e427b85010a061b14361824589020e8c121c3dd18ca0c9a11cc2ef042e1b0439384fb09fa1b1436184910995079e08783b1049a0f1433982390cf60da433f81e70d0a129c1ce867f0d0a13f417782170d021c9c1df867c84730f1433981a1047213dc28085030a0a1a2434386850d060f2412181e9094a111460585fd0a4e160c12d8223186e19b211cc3c50ce60684118811304f608e412586890cea0f2412284b90d0a12941df867d06d6123c245868107661e72245c4f9073213541ee848b09e512e627c84cb0926132423e84910cfa12843438293843213441d18292848b1a2427c867f077e091433e448f879213e417982f90cf21a0c1d0844507ba302c245cc590b8504d60d084cb091613240ac813509750ec6087865f049a0bbc1b4867f07621a1427e83bf0cfa1c9c340821704ca15d461e866c877f08c408983b9014203f21d8c2ef0a06132c2498217092219f4340868709f61c9a1cec22d11ed085e08984f483cf0bbc281878c82af0a0c1de83fa81f300a40068009001601ec03c802b005e036406d821d021e055c07f810100ce085c1ce836507e60dd41c0837b091e073c1e281a102260ec436c870b0e0a079c27e848718d20744373821101f10ec60d0811301761b7436b84fd09721c9c13d83b10db5073e37d83c5039d) (ReplayFast.packedGroup 6 0x254414809304e609b4121847d0391090e2ad85230bf61414280889f0756089427b84e681eb042c07a41e78a02141444f82250756042c27b83f304f209cc06982430126079a104c5030a0a22741b58501113e120411283ab02160fcc13c8273049a1c3c0698093041109361b5810b03e2025c07ac0cb049a03d2104c0f50aae147c2de832680a304841048050859b0cf424f42c98a061f52115c5030a0208aa133c5e90a99095e08680cb010215342f4853c84ab222c050882884871404282889f0a06227424084831116027c41441b782160f1c0db80f6847b10941b242238a0a140c2808497080210ea081c505020610841bc41038a0a0da443740e184ee09cc61b40df8846099a031c3210a060fdc13c82770502018c06f810d021e1c4432580430115037e281806306420a041d1809307ee0fcc1f2827301be0f641b3836d11261c441b1835f17da11dc021831d0c96039c07080e90ee21d2442c82dd047a089407a88870aa6019c293855d0205037e28180630a0a22741d184f707ee0f9406f8223048609541ee424380c6140c1fb83e504ae226c07387710796090a12bc50307ee0f941e1824284ab0b8c121c2dd110d088e1d180930a0613dc1f983ed07ca171428e85bb0bea0c942728301099a0e5444d830306be224a06fc503044a08643a480df10b1018e190828105460e6415f83a30126140c28084f707ee0fcc1f2827304ca12041b583270b7616f428e851f0a9617142f285f909ce095412b8225044612fc25082b50052032c031849708e60d7416484a704850b263a2809d0e19018e27b89b7138a23d416482b90b42168c284850d0a62163c606806285930b2416683dc87330c84141439782a204921c5c27304ca07621bcc4270f8d0da621187b2813b140c280809d0136127a1b2c037118d00e62828503113a1c3c3e3886f084e00e446342c1867a0a0a153c27304ca0772133c033118d090e0ee81b8846f140c43c850510ee14042208243187608dc3da42438a02140c43c887b07ee09e413b882704b2120c47a824302e20494133815101162334320829380ee2462133c9df131209dc132818f12da05fc3ff42438a021414121844084b3141428185010932100421c41c784e609b40e3424d8aaa17dc2a5424384ee09b40bb421f89860aac2f585dd0b35086e0dc80b1043e086a11cc2a30501087e28283e504f2099417481070edd086e28283f707ca09e413b82650436041c3b7819d010e189a10dc3e504f2099408385050a0613dc3b7877108420aac23385990bd21762104c09f0411074609081ca837306e4281883f0a0a140421c82430436141428081b908720744281883f10820934049821f0902120c41c881f013e028413e86e10e6e20cc08683ab044a08e428e855501e908e6282883d05d2140c41f81f109ee0fcc1f285970bca0a9c260834f09420d8441d421f83a2140c41f8505107a140442084f707ee09e413b821f0e6e0eac112824509ce09640f781f10bea1e6c370851d0bae119c17482eb106618ec023808a843f0934049850503a2140c41f883d09ee099c26185e50bce17b428e851f0a4617d42ec8551043e1b8408680cb005208e431d819d05d6119a10fc501108213dc04e809b1072207c1d1821f09cd099e0f881eb0dc2026c40f424d84360fb413c826d049a099c07e873684cf0744281883f0a0a20f4280884109ee0fcc13c82730756089427382450bea09640f781f10a3a1e6c37085d701ae119c02382e910650936281883f0a0221041f983ed08fa120419f8838848b08941d584c309ce17942fb85f484870dac1b7883904fa20ca11cc3f704f209dc045421b8a02140c10d822b88e60cbc24b421b8a0620fc28081d11082085e23f89d883a3140c41f850517d106e6281850104e609b420081b903a2085c0e2849883a3140c41f8501108211fc0e881b90802140c41f8505107a140442084f707da09e413680fd0e6e0eac11284e70bea14742eb8211092e08ac13e8441106a0484173879b0336108c233421184da09cc0e441d183721004281883f0a02210440f8499090608420dcc503107e140442084f70126074408c821b103e049c241821f03d610c40dc88350afa0e9c28f85f909cd086e0e8821b0a0620fc282883d0a0221044d18481107208ac13e844102421e6c11bc423133908ae281883f0a0a20f4419821d8842267210dc40103cb140c28081c30931074620085030a02074419e849683a307440498503107e140442083f704f209dc1398481090620e440f809f01421b8439b810d03e20dc41d5822501ea155428e854b019600a40f242178a0620fc280884104e609b40e5881f0906268a109c45d07fa116a108c26d07da09e407e8737127e09cc10486e1012a072440f420987e609e413980d283a3262447a827704da07444a841e781ea156c29185fb09cd0796045863b0066056c3cd41d182ee05ac3e740cf819e05c62828501085210e20b7c30d02af001c2db85d10a2504d620682a081f300fc2af80f18bde14a206dc56917ee0a32067c9c3019e036c046893a81b70a0c198809113a1033e2828501087210ac4f28401130e11040b2815f0ada14442da80cf0a1e036c1418321066201e44e840db93be1404282843907fa24ec204894d11e6003c003827704ca245c0c9801f002a25ac46580d982a2))) (q (q (ReplayFast.packedGroup 6 0x9cc1f980d70e26046401c83ed04da03f4077874b012e0254447882b00fa015c02c87dd10f6048413e81d080fb140428188a1007209cc13288ad010200cc43a87cb04fa30f403e40a787ee029c1f982b50a020fdc13b8279014e02243268503114200e443a84211226231c03b88ee81df235c459807711f902061b882eb033a043c210803501020aac2a0858d0b3d029e2808503114200e401481e90842108c43a87cb03de011c02287130c9a04340f8837105d6029c04082570a7e15042e4858d0b12172c28083e504ca09e40838773012613dc1f6826d11a203f407f81010e96096c07783dc814f140401c8503114207a4210887508461f2c022864d008e1c4c0f7802904f20fb413680a702a2065422181c7012603f43a58057012a1f74090882a838f00e417585010a062284389837103e2043427b80cb0aa217242ef8462814f00e42808503114207a4210887508461f2c022864d008e1c4c02181cb125208440e380a68423140413b826d04fa21ec02d81770fb9072e021850104f20fb4139826d012603f40e5874b012a20aa104c0870c9906d649b81cb036a20aa0f7c0390a02066c0ce87cb008a19320cac3f707ca09dc132819483d314041f283f7122607a44d9419585c206540f341ed832a20720f4c9bf05ba0b4444441e78a02222401c881d089214044448505103a084c034891680c7172429f404384da018c1f6827901fa1404031847d0a06228401c84f704f20fcc139804310ea07a401481e703e2034c38941e98072140428188a1084224dc13c83f304e6035c46380c50e25010e280874b07ee0fcc02180510569010e28085031142010c0f781f10f96011c3894043856200a4115806308fa140428188a1007213dc1f983e500861c4c1b881ed08461f2c022864d033a0bac10484bf09420d7444a821110f609f44478097126607a4496421182160ea402c80810a8216342e5834d07b9082601c82eb033a140428188a106e2042c2f385ed0bd2172429e85510102032c02c809710f609f444741ed8a02140c45080430e260dc4158822b0216018c23e803909ee0fcc1f28937139e130c04b85e7111e17a413e85c710f60b9c1d4834306be2252021c2b1005208ac085847d0a02140c450803909ee010c023864d0f9606741758423139e26cc0f489db097a11bc2f384970bd209f429e887b00b202020f4c50107e60f94250834706ba22520f3c2e908420dbc10f41d18f9608f443a412b856209fa081c5c90ab503d6237840281c30ac402740df84e6034c02540ab884607bc04ec58708cd022e01c850310b2108c3d340518072141428083f707da0f9413c827704da0994043806301fa014411b82e704b2110461d843902e20ff421582df0326083c09d838b0372022c087819d013a0164471409d8072140c28087490e961cec39287430e6207a410c823b084611242ed408b8072140c32586290c6a108c095896680a309e41fb8277010e1414281850107e60f94115808b04fa027421d805109320ffc2378361053d02761fb83e507fa10a416f829c80a309dc13681771876014404e81031339027601c850310e6192c11e87c881170fb4115826d04f2018c07e847d0a0614041f983e504e6099424f82230502125c61d82b108e2035c1ca820f01160274450888d0c961f2438883ab044a0db404b803303da03d204ec27904e60fcc06b80390a0213dc06f837103e2027432680ab0c51037e01c850109ee1c1c352871306d607bc055c4230489027601c850101be1f143de87cb0f4e134c04b8942811700e428187490e4a186406f866880c7140c280827704da0cf4070849e807314141fb83ed04f209dc13680390e8e03f404580ab013a018c04381378562012a031c26d07da09e428280390e8e03f40558501113e0cf4031888a815702ac4d140ed88561372045c0ab01da022c47a40ed8a0a00e43a3826d07da09e407e85010a060b3428280390e8e09b41f6827901fa09dc05080e1838605dc111408b8a0a0fdc13b8279011619240558293119902ae13683ed04f2141401c874701fa140444f8503113a1204241825480fb1414280844080731404282889f0a0622741fb827904ee09cc1368265026e022c61c86490e1e00e411b8059115a031401988d70f8e0b0447a8483105230ec22040398a06141444e827704ca09b4139813718721c3c0f8837107ee09e404586490a02227c11283ab00fa02ac2408483111620a413e886f007200d445680f500ae024c0e887da815701f41fb850504ee09941368273026e30e438782790116192407688cd11ea031401a803300ae24fc43787c70fb609f407080aa80fb0fdc2818505113a09dc132826d04e604dc61c870f03e20dc413c808b0c92140444f82250756042c27b83f307ca11f411584e70bea14742e285e5097e12841b0889106960d3447588c300fa0f7209bc5010a0a227c11283ab0a06227427b83f307ca09cc13280290412222c0f3870f06e207c4108847d048608dc13e886f065e086c27382450bea040c28e85e5097e12841b081e1112204dc1a5834f053e26c2121c3f704ee09e4282810b0a02227c1d58225048603dc02c80870c9108462808505113e0eac112802903ce1c3c281889d06e207c407a80951052024c10842438a0a00a40f3870f0a02227c1d582250a0622741b881f101ea) (ReplayFast.packedGroup 6 0xa2a260c38718350f4604683d0897f0edc26f44bd865e0a0a25cc479063d12d600b800b064912a61678c0f1781129615e8c1706150c8e191830889470b8c2b744a182ae0c2224ac1d3004604c2248c51b02bd123e158828089170ab414e44838906169a016c02d00e1121e0c2815e89072f9c1844287859e0a1a236c17d003e04c2233c02705191196140827f06e60ed41fd446385460c84140445d870e0aea22dc17d02bd0c1614183210609112e0a08122889315bc0af442780420b445e982b881830314005801701821524192442580160ea21eec40f07b310b4079420b84160f621edc1bd18390f66106827a837f06fc0934189881e06240a6813a87a3002c28b43cb86820b1c15043c986e60a021d8c01500ee002417083b100c10f1e216840d01e50f1616382b884870ae40f7c2a30485072e012828c836f07bc1d3419b80420b4414740ab833602aa086c44b0395042e1cf81b681ef042c07b40cb821a032a1d4c58107510f062c0852e877f170429a43b38ba2150a1d8c5e10a650eae2f8852a84b7162412d40078a0e001a1d4c519000d0e9e285800680ff043c03f40978a02025a06dc11701b5026e08b809a874b07ec61943a382b63012042c1170109020e08b8082810f045c04341078222041a1d0c50508d9035e08a80d681a3045406840d3822a034a1cec50309950e6628184c886f3140c263436f8a0213ba164c07b05910db612d83dd0a4a162a1b5c30b057e0e620cbc3470712065c0028369857a0d9e60b830c832f0d1c1c48bd48323064413081968087009c021436593920d1c4de434d88f2100a1a1c02117a90c9e18a8402864b144c003430380721414280884f09a22212174c07700e10b9e20289a285c7170429d42e18a1e001a166c149025d0aae2e885e285531414281877d100a108c401425784ae262a13cc96f12b60d1c4b1425793020d1c4bc4255979215aa126c5030072226c21187c4848b14142808039112e13444284243857e09fa07ec50501f908f6280886710c6133c432423b8bc2173a11bcbe10579087e00385150acd086e27885e10b9e11420dac505036a20020f6c1ed12b10866062869484270d3c108c28f0413001c2c785f10a1507be2f884d683db074c4d341eb84ee0994139826d12a907a62808809100e079e26884cf18050796167899083a313c422840c38a06030a0e3c5050a06201440184210fe506d643f844710f9030e06181b5094a128c3f341b58a06030c0dc84a7101903fe2f885cc81cf279c11589d4819f0aec15f80ce81cb101411589a2806b1354269803481bf140c01c841b082e1f2203dc0ff07fa1414280843b00f6071c06f89c3121606144e581b504ee09e41fb808704ca064c0b2815f0ad617c42c780e703ca272427888090c6a074403380e50ed10796485807b038e037c4e18185036a09dc13281930a0a140c2098411137e257c4d6801f05aa0a2c40184211009074601a881309a61fc2073c9cb04ee09e41fb80870a0a14041f683e501d20e54073822b138a07440e5880709a21fba0e8c503006a11fc40d41cb888a18cc0338766838f0ff428285010876242c06f807b07fa1414280816508720afc0e382b90b5217042b7815f030a26820e3c90b01be0b4c4d041b587ee0f9406f82de836710144e2419597b205820adc44b089200e2080c6310c7a01b4310407b87fe0ff428285030a0209dc136843908760afc0bb897d01be261c48382d3057216942f085b501fe263408089890456125c0f28981064201ec4924101880a260a07fc3ff07fa140426d80e909b1037e1fe83f707ca037c20682dc81fb1fcc42f844710b903be039800717be14e206fc50504ee09941098457081e063206dc1a7010d035622782b917ae174a061c7e917b6202a053c2f3075e0fea04dc2fb010d025e24a83b709dd0256214845e811310dc141408188e60ccc18e407d93ae05fc4b3404381b604ba01bc411010100d601a80371202010c2048918806f00dc2808503114200e403e84230f9600d413b8273012a056a03ec04313b200d4204894a806f00d405382850a02140c450803910ea0ba4210836f006e0aa42cd85dd0a9e22a403e809301121c4c0f880ca81131404044882b006a00e428188a110ea108401b807d11520ba41b780a7050a0aa42cc85e90b8e13dc13c83e504ca027c04d8107111e1d2c3b98101074a0f72044c0370072140428188a110ea108401a88a9008627644a582e906de029c14282a90b3a17242c484f704f20fdc1f2827704ca07ac0d981070ee603fc043825b033a193203ec04313b2252c280827304da06d201bc50110ea00d413c83f704ee09cc01480890c9a00dc0ad87ca806b01f428083f704ee09e404b80890c9a029c1f983e504e6099406a81070e261dcc01a803310ea1f2c061829103ce02c4391884081871404059889480fb025c280827907e609cc06a8713007214041fb827704f2025c044864d033a01f404982650186071c2218193088614041fb827704f2022432683e505be079a04bc0950052029c14285010a06228401c84f704ee099443a82e908420dbc154859d0b92177c48980970c9a01340ce815108ca259c221818703d9025e13c83f704ee021a03ec50104f20fdc13b8209014e01f4158827900fa01d41f980de812b0ac4053408188ee2f3a03ec50104f2)) (q (ReplayFast.packedGroup 6 0x1460a88122807300dc01c80c300c500e61fb83e505b900d64ce803905ce00dc03d85030a0209dc136826508de0b24258849700a210a4215818f0266083c01a83ed07ca0c3c1ca405188de018201ac035135100e6028803912ea10ac01b81790a0a1404202843b0872059415f815f0ade2f5c15d838709b211c44d14039807226a2061c07b0a0a143a030c07b0805014601c89cb085601440d9403984da0994266806103d6083c01c40938852100a01cc4050071022e26482b8807300dc0bc807b0a0a140404589c513ce00e427889df0852115c0b882c700ff0afc15c843b0b56059424840398072105c03f408b899a0fb41f2822b01160e5401a8c3b0a06140412c827d093d022e2828501088209f4111407f899a0fb41f2807f01ca0e5201ac093011600d412640938a0a140c2808093006a133c42a885708461e92049c501048a024c21187c309a21e8a049c5030a022264268885280ff140c44d803510b1018e13b826503250186030840500fe0c04073806304562622031c4050186018c01b81791802024a03fc4050186018c26683ed07ca0e54065838900fd032e282850310d6105c434407f899a00dc0bc807b0a0209b4132820f13020a74426884b058e079a031c4cd0a020fb41f2826d04ca27141158395041e211c42684cf1095018626683f307da0f94202807f01861014031803702f2058c2b78bd70126018407383890579030e28185010186105c43884d110e5030e2828501007213444364093806e05e428285010186105c01c809310d9030e01b81790a06140443888730127133c27880ce80ff2714115839506ba08f41b289ac80c713341f983ed07ca2624115839506ba095c11e4061939201ec28282c70a1e26e2028c07b01e501160c3801f025900de01b806100c613c403f89a300a20112030c06100f6100c21589a8806f018403d8403085626a44d3804500c201ec201842b07da0f9401b8395132a0184022807b0a0612c41a080370a2626641c489a101220c342da8beb057a056c5e6406180c201fe202899c80c30184061838b08de11c403f8063012607b40dc4093935213c44b7817f0125030e03d813f08de0a9a030c06300fe056c2808505080210e415f843b008a01ec4e282b90b422f8c061896d027e032c47a8165057e0ac4466800900c1030e0bf898880ff030c03d807f027e09cc13280df08de077206fc04500f601fc09f80df0197032c14f40df8a021414200843911ea011421d8165057e0ac446680091312057c2b783bf00c30a4c03040c388fa1404282840100f601fc09d843b074a140c28080c3103212143f040c388fe140c24487de80ff140c03f881b0072011413b8273133a108c210878109c61ff203fc07f08ea11e423889a304e609940ed83f307ca037c1b080c281bf10144ed407f84e609940ec80630a021414022850307da0f9403f803708de08b44d189a901be205c2678395101d037e4d485030a02111406f8819100e0a4410e87fa81bf140c1f683e5099e11fc1ca881080ff1414281850107e60f940f687e90fd6269c27880c306c20c44115807f106e111c3f240cb895e0a9a049c98d09e2262a03fc48113d101f61e08594808b0fdc28983e505b601ec28285030a0209dc1368045137e26b44be89c300fa10ec0b2817700fe03644af817f004e057c2b58bc3025a107c20d881480ff26b44df83f707e622fc15a82a501f901f60228513138626fc1fb83e505b601f420e80fc80fb011403e8431137e09f411181b280fb0114200897d0a26270c4df89ad07ee0f9416d807b0a0a140c280844102ca09fc151807d0276257c0bf80270552057c28a856b17922f0c14681310682129c25889c880fb14142808441187609640d94045808a018e28989a0808b07941fb83f30a260f9416d81c701fa0ad403d85050a0209dc13681e9008a10ac21d8177080611e423a835d036a095c0bf80d904f101160f483f70a260f9416d8045131a260c281807f0072105c443404587ee144c1f282db03d20e8c1f981c701fa0ad4014818302f6061403e8045008e147c031807f8746141422384cf060603a4440407d82fe0e8c03d850507da0f9409d807d12e2101406f896d088e133c11583951101018e28184f707da09b401c88870c8e1c0c08782eb00fe07c41b8853d00c6099c12d80cb044a024c0e7874283d30fdc28983e505b614142818803100a105c28183f70a260f9416d88050a02201c03d81e8838f0fdc28983e505b601ec2818501054614741678519038e201c40281e9930607a44ee842b01e6085a28cc51913060614489451f931a061448e451d936614661fb851307ca0b6c20e451582b614142818815088a206a20ec5050a06106420e881502b6220a07ec50501fa056c3fb84450ff9144e03d85050a2310a422c450f8852115a286c1f90731021604380850356013a285c2af0501142623c83930639141e104828a89f70b3c15c44f997fa05821e8c01707a113d61c984b88897059422544f3845e067c13d44ef881a0a72273c42d03161162272cbfd02bd138e158815889bb0dfc06944c38042130a233c34708cd1096047842489af0bc414e44258032109226ac34b03a60302265c2f701b5132624885aa898f0b5c24540c1811a0302261c2d10485078e18b834105020a8c23341df83c6097c0ef42438486) (ReplayFast.packedGroup 6 0xe9421a831305050fbe14980fd05260f1c4848117022a04dc4ab83ef134a22ec4cd88e103a60244004814909c90fbe4e9840513990a4e1f3826b07de098c10783950749043648483e707f2110c16f810d082209c413583ef04c607642a6820f052612ec1d28359072915360868315882211d4614410d87f2110c13a83a102190a4e1f3826b07de098c10783a5072a0c54150410d84c60f9c221829307f20b7c13a818f04e2044408a81e1021a1aec3b280b10fc50a4e138826b04ea098c2a6410d84e2098c0f0811702220b4c08689c705261fb22a6c185030e254a2a5c2cf05a624320bbc27504d605da28cc4750a31151e0a581491289150e46c840711d9150619b833b01bd14fe1018423834a05621bfc26502b6108c09240d186fe0342129c1a1027e094c06741e7824a079c09341a1827a068409f453d8856136a294c37f0a5114ee1b983b701bd0ee61fe8438849b073c12683b9050514e60a9812289cb007c2728537803e145a29ac2c304fd14ce20a80d88a63069c23181ca8a5f05241528042849307cc124452b82fe04b2294c09f01a5149e0d68122836706cc20145258b4603fc0e842fd85fa0e82291c47306391486238849d092e0e040ff83988a3f103416c84568a3b11cc197831a8a3310b426c4515875a0dcc1e680de814f029c1404205870a08141cc40a78506029c18e451382fa061c5ac42e9868a0ba227fc1c30249127e005849e813b13fc04e42178016085a136c26f04d9096612c82828a1b11c42158c2e8a0b13a426c450389d23112280c40916b506f6274843a82ab06f40aa44f388e213ca27ec1d308d91266274843886fb12640aa837c843f087c4f144f79786278a279c4e90939139e00f83a886fb0df41cc42cd80320b3225ac4110969071e0e3812689cb159c097434d885a0d3206cc1e501b1067e0bf85170ace15bc0cf422d82fe067e0af844b0259036611680d902a2014409e8125033e093c0fd80ce89c7074c09744d783f600d210bc017042d13460e0812682f7127424b81ff02f501160a3801f0089124600f8490899f061c03944cd844e0722264c1d315dd011610f8044896b0d6c16c82a08923145c24844af85a60352256c01d094f061427244a5802e28221a9c353053d127e01282a5018a0524020439d829204b20fcc1f907390d0e1688342892716ac27d409b83962fbc0d3404f8092026c027404d854601d402644918ade116a244cbf1061112161a48c15039512061a3828c88ff2c540a48afc88cb009423243f387e60132223c447009111f6011817f09c911961a48bf1034d072e1a481ca88a70d1c14744479856034c1c1804c888b0d041fd443d85460b1c0da442383fe0e72124c249019d1086124824b0439028e08a81130145069e04881a6821f0d6418d403782a200da04ec10f013902ae27e80aa84db05441364083810609ce0f28272883f023425a43ed85da0fb207ec42d01f9107619e828082e30f340b8441b804e04b2200c40f09cd0da61be836887f7105415043f7882a0a7a0adc38102b50fce10080d287db0bbc13f43e5869e0a321e4c19f0319067655f8acb059e2b0a04ec19d05d602721dfc46f07150ef65e3845a874b044408980ea8747007411b40f5881603d21c5c40b01250dde23b8359063d0dd613a8263031a103c0c9436786ce0aea045c2d3030a022a143c2cf05020a0c15182bf181e0a1a1b8c3cd06bd035e0fe809f06fe035a1b7c185089d0da60ff849307390d9619a833901bd0cb601383a883d70b4c0c381ea86230a7c17782a080c7018c0b1430f885611c427484de86070ac414f42f9802a0b4c11b4259875e0a04179825883db092409381ed02490bc60a4894885cf044408a875701621a52019c117022a1e3c36980330c6d0b2603288ce83ef07dc09e41fb83f607cc09e42a98092013c17d80da854f1894058860c8527074c4ae427b80420b44108423382ea05cc06740978466025a13cc23109ae0e820d1c1a3037208c40da40898112127a13bc4131869069e1a483088107020c0a681a7024509ce207815100a203640c48125031609b401a4099818a0262136c03703fa049201bc049013600da133c26704da0b4c16a8b7e84db2e441688b8484cf2adc55782cf156109961c0837d050109661e680df06ea0f22053c3cd014d095e1c484a4849b0ef40e74245824e07ec091415582aa049211ec077007d08c617c83a0845f08cc0d9422d82a208ae091822f024908a61c4830c844b08c4093422380ca00ea10ec415027d085e062804084170e241b440a786ea029a0fac2d3057907c628684ad080507b60fa81e683d70af40f4c53700e5079e0d28229019d079608b811502a201220edc1170222045437d860d00ce19fa0e3c43b087a08cc1dd836e83730bc422981a3074106d620a829c83670ff421f843b03070bd41d0417b86ee0e620b8c373061e0d820adc203073903f623a8c1081530cb405480a503fa2fb201ac03509e5039e01a846481cb00d410540a7806a029a06fc03507f5033e01a827a8197008414540c38e3a02c43304043869e074c021407f8ea61e54059869080f70cc41414063894601ca030c2a305a2008401ccbd1057100de0a8804e806b26540f58061085200e401a82c7006e05e4282850100fe05c2030c039006a0fdc1f282de806b00d4151807b0539)))) (q (q (q (ReplayFast.packedGroup 6 0x44c13a8263031a056409180b500fe078420882a1058e055c019802b022e044408980af0166186c38a80c10e99055e32886050d161a3460f8057059103061d480570b5602fe15e88e68163045c08a805d803a15d409b890c805f044c08a802f0b060174486892b135e007405283210161017608b8115026e249c2ba8113022a029419080b1132d00be017898f00ba242204dc35909e901764b98115022e04dc2ba809b040e017204dc02b011a0e9c2a288bb018a02fc4c983a90b560af4036856880bb00ac0468115022e04dc2ba83a707560ea42d585b9006609d413183a5072622ec06280c1039a01744dd88e90aa201dc1ba818d0076050409e405d93260c1415d402f931e0a4c2a689270066045408b81370aea0a4c2a6808d005e243c16d805d11ce045408b8137117a153416d802b00ee18341d3835902e20eac11c803c80bb045c08981150cc6183c358805711cd00be1358263005e083c1d2402f811a00ac08a8117026e15d41d485ab00660a4c0ab80c501820a4c019802b022a045c09b8575075216ac0ab827504c60aec15e82bf058e01740c681db06b2076404d82f9005e240a0edc11702260454330860d0d5e076c02b88ce83b3103404a405d80ba0fec0b8828282af045408b813704ea098c45782bd058e0b4c46488ab081a15440c683fb08520c9a061c08d124d02c6015809102ae0c1a03fc0b100fd02d617888c5116a051c45b407f8222045403f40b1816202ec05a8c1e8163044408a869d01621d6a04dc96903a6278204cc02b013101761ac83fa80ab0a7414d841106c1014e49782d3127100be0e9891a80572384007802f005601542c2402f80ba238404d802f00a50176470800f0136000408b81150a9a017449a813703ca10142a38921127a0cbc25e8281057e0a8c2a9892f028200e402182cf12820efc49c409b8a86044c08a800f0022247c4a48405129e0cf4052405d87921392029c00f001222c40f28115022e04dc49583f507ce09c4131893106be0d2402e81d900a500be004802f04e2098c0ec81e5117500be08a854d00120fd41f38117117604dc1af805d005e014e08b81130e6a014c31c405d822e044408981150176030c02982a680630c8404d402b8056238445d8583022a045c09b83f507ce0d7c2c0802f822a045c09b85868057044408a8031005600bc33b4055801e002402a827d00ba160c2c3c98f0692265a02ec1170226045409b80a51161015608b81110226017430880550e31017608b811100ba014c31045858b0200240078117022604542c281371162029413e80330ad916161fa83e706be160e2a689268b03045c08881130c4a014c38e457d97c20ada2bdc05f0c0d15de08b8113022a15e4329805b0c0115b62bb856c8af3044c08a865d022e045435580570c1115de08b8111022615dc38c80570c4115de08b81110226017c02d86108aeb005c00e88ae8ae70d2c0b7456d822e0444089875f0e2e016430e455b803a045c089811500da019c2b4855b015a15b4303455d822e044c31e87d900ae1d02031c01d022604540b1856900c615ac0568bf500e215cc02d855c8ae7044c08a865300b21aaa296c01d022e044c08a852d07560d145e383a700de05842ad80ad0adb017c30045698a2e2f2a2afc1170222045403680690c05157602b865c8ab7045c08881150c4202b430445598852304a174c2e905c1155e009816e8aab008428b45538066048a097c0570e5d00c608b8111022a187c01886028093012401f40f981f204ba2a3c8e5001e24aa178c2f10a8e2592178c14505e105de30b862f00be18fa080c1170222044c0bb81010aa61f3402b872c8aa70194034876a8aa30e1c15d82bd058e05da182c2bf0609116622c895c89cb1394458454f84d6098c1d2831d08f2083a2a6c113022a0cc405244e58012234a1e4c00b001e22aa189c00f075105de08b811102ee0c4c1e4805f0c3a01b431543c9822e0444089861300da1842189c1110226016c03380590e2d05de09080590625048608b81130c5a017c30a40a388ee024a019c3f9079200cc051841302ee07941fa82b5086204821e4c033014613941ac83fb08620f22272c0330146104c2188c29052510c623b847505250f2601980a308260f9c1fc809305bd0b9e48788bd0762239a16dc8bd018a24ba0c7c40f0125048613f84310805028e0bb803303ca0fd41f3827107f2098c0ee8993117624244d280a3043a266c16e8363131e0ad415282d1069e216a051c1e5117625cc0b2817906ea057c09e856f02420f440518926821b002c024c3ab074d00ce4ab827104c607640c7828f02ee04344c9816504e2045c13a8115006604940a0815900960a8c024428f81fa0a4c10cc4770715012602481d313490126011812f0ace164c024804305160b4448d404992ee0f2448640338066045c08a812100920fd41fc82b5022a263c45d899b124e0a940a4821880670fd408b83f9022a028c0908049056a263c45d899b054a05241738032831f264c011810d02ca263c4b983e707f209d413182db031e267c0bf854b051d11661688902851f044408a815f0d761d942b58bc901660a3a1f7c3ef1356152c4da43ef85a20b544e043c988b62f1423643138222044c39780650e3506561038194821b04344cf8263079209ac20683ef0852100c23c820f08b2) (ReplayFast.packedGroup 6 0x262087c331021d042e198850882130ccc284410385a60e8a080cbe1057103de0d6823081cf056c1cc846f0939039623b8357063d037e113824b00a9037620a80ab827604f40928123049e02aa067c47f028a052c59640c9880e28da063c39109bd031616b805681870d5402b40c186720b1414140bf84d209bc0e440bd866200aa05dc41507f60c441e7805681730b4c29282bc816b0f4c13f82ed00b502c6239832f005502be1b9835c805700ac18d406185060a0415f8060814f2fe420d402b8056029a055c02b09ad0266015854080ff00ac29d407380561452036c02b049101a601581e680cf00ac129406580560d92031c02b0465017e015825880bb00ac0f64035805600d202dc02b01cd016601580e480af00ac06f40558056033a029c43f008706a4118403d87120d9a01dc091092a1584184403380420824065402f868e109a015c02b0226045402e80590066029419083a90b7200f40d3803d007600ac02e8059006615341d485ab005e0afc48882d1057100f6021803d131d010e01d802b00ba01641d485ab005e0afc1e2403d805e04540898033014a09f42a683f507ce015201dc02b00ba0164019854d075216e408a8113014a00bc13e832107ce0fe44dd81a7061226ac1a080dd053500ce02c805d006623840158117022a014c01e897b121e010c4d58137117a0b6c03b8607074e05ac1d58947007605042a9404380a600f4487897b00b20fe402e88e100560f9c089827504c60a1417082dd068a010c218838b032627041f78185095a04bc03840438056017402c83a90b2a0f9c1fc828505ba014c01e803307ea045c08a89c706c60d3c1f281db0546012c16d403d807a2414015805d00b20ea42d5802f057e0fd41f382bb05720e1c16382d305a226144bb842909de103409a827d080610c42a78360807b00ac02e8059075216ac28b856f005e00cc47082bf022e0444089811505760ae41c380eb040e05840b1816d02d6059c02d88ff024e154c0d8814100ae22bc09b81e50096152c486845905462454021803c80af01740158059074e0eac19283b311c2031404c80570075016e1e1811702220424089811505960b440c0806d00d2157c30880c7018a03241cf836d114e04dc451405380b200bc02e82bf005604440898923125e23ec1d485170b5615bc15d82b9070e0b1c168805301d624ac2148207081a058c0bc845e80b3030c2a6805a808310ac13b402f805e242201ec28f123500be017802b007a239402f804111d202441a4827b11cd010647288df114a017401583e7022e044408983f9022a153416e88e711a60b4404680410a2e0ea41c3856f0b5603ac15c82070ad20584032860b0c2a0164064822105ca042a02fc02f007a239446f88a500ba00ac1f381170222042408983f9022a017c2a6803305ba239c46982d1011a1dac3b080410c461c6c170819904420e6c1a280f700e619ec0818181018e096a02fc02f007a23941fa83e702220fe4474835f06920b7447382d10ed900f6017803c80b300ac05680b307521654144403d87ea0f9c1fc803305ba15b402c83ef00ce00f41478362807b15b405780b3022e044c0bb402f80ba00ac0888113050a00bc1c380eb040e24240318091015601fc019856d0056017404883a90b56145c2b7817900ca01b408080af016625cc0888113050a00bc1c380eb040e05844c9811702260ae402f803d0c2d02ae01580910a2e15bc0888113050a00bc1c380eb040e09c413188e711be0e2447c856917fe05e40c288dd11e2087407e81dc80c72424142802f070e044408980eb040e045408b813700ba00ac03188e911be22ac2a688d3011a031420f83a70ad215241d58179030a05f447888dd081a087409d81cd0282088c05e406392120a1401783870066044408980eb040e045408b813700ba00ac1f3827107f2098c2b680630a9a02ac45888b9011a156c2b4805902f205f416f828f116e077410e40ab8a9a0a140178387006615b44848111022603ac103805d005601dc05780ad018a248c0558568815f045c08a85790af615da055c909050a00bc1c3803302f20404088811301d609ac131820f007a13d2031c285005e0e1c019856d0222044c0758207022a045c09b805d00560f9c1fc897f118201dc2ad852d00b2018c16f817902fa10344b0813b02822fcc01f405d822e0454012805c80ff15a44b9405b8122265a02cc1130aba048402d80590e5100f6148827e805f02c4017898f068200ac08b8113022a04dc019807f07ee0fec163803d015e02cc020856d057e09f4052857d05b501060158be1017d00f61a0807f07f60b1c01981170222044c08a803d0c9e1a04301866d01d2015c33a88cf11be02fc0ae81e8807b0d0403f83fb058e0fdc1518033022a045c09b802b022602e405d80410c02181c1d483a70b560eac05f803d00be0adc45e404187ce0fe41fd82df058e0fdc1518115022e04dc01580ab02820a3c05a88ab017e01041e085aa816b045408b813704e2044c131815703ba195a055c3e707f20b7c16384150066045408b813707ea0424089813b027a048c0dc8455016a03040ab86630cd2194c33280e9048e0bac32c81f1042a02ac33341578056016402b857d05cd030645588ed0296236205ac0330056044c08a865101821a2a03fc0330682045408b813704e2)) (q (ReplayFast.packedGroup 6 0x168c05b84f68187073458a40a9834606e201fc255007e030c20a80a902f610140468aec8187095401f808d15d202a620a821302420444198807b055a02a406142c787fe02f2135c1210369095601f825507fe02f418b4255807e048418b81b5866201ec054850b04aa030e061826a807f06d420a803f058e05ec17c42c7807e2ad211ec405147500fe00e81b5082a001c078803f02f608f213ac405175d08f600380f1082a073406c84051476037405a8141054608f454341cd880a101c58c403f882a0ccc06e8121016a050451b82a3007e01dc54141a186b207341c381a0839b0d6411b82c7039a0dfc13a41b5965a1014598817b065e12f4140829503690d3e2038b2c840710142038b0481530fa4054412f804604ba087c477021d011e02384fe8403104410040e78406039a021c42b00850cce596841502f6050c58a40fb81f62c0a193c08d15b506e60dc838d02c503ee2048b48815303ec0544325811a2bba191c08d15e10c7e1e885d28633023452c4317811a2b5a188c0fd16350c3e0058a1e86130a1c175c32108c9065615f819483370594103819a83fb02441a482688397023c572407d80fa072a022c045037b004417540d5811e2ba2022c04505e9029e2158503037a0afc23080d4808b011420380a683370c3c2608502814f2e641c981710285011620380a701de2d5c23a838b17420b4c022808f15d20b640a140a781de101c053411b880a2d6a053c11b174a029c5ab412f83fa1252053c0a717060f1c0a1411b880e2e840978b56814f05f4168819b068e1644053811b07790c1e0478236860b11841b741e3857e11740f1430385a60ae217ecab505f3101455c4241881a0d32117c25b14b106365ab84fd1749047e2028bb8823b047c08e818c844308bc5c941698b222f1c243414388122e8a077c407171d02762028a82808b05fc00f849101de139c11083a7008a087c0b482410baa050c5fa836f013a01c217ac40715690bce2038b6481df007c0be80ee85e3101459042ed804e2fcc28342eb880e2a0a149c29302b905ae0b58be4834f008c0d342e7803e124408d822085cb101c5c142df803e088216dc40717310b6619e80a485af0cbc24742cb978614aa164c08f0aad00e619e841d05060a8c15f8038857b0b3c2448321050d07a601e81ef03d108a61a58228856f005c0d3429d871208da0b7c237053a05ba081c0910712040a159c01d034d01f603e8216825f008c048812f08fa2f0c08d852a854f0cb42494197859e065a0bdc17b0275086e10d85628113070c603833d01110a8620984b2853b0b1c222404783861074023823e85331044158829f03d60d6c02d429388c6119a134c4a108c606da01ac15100a200d409c413b84d212f4109813b054105ee1ac835506a20cbc0bd825500ad087e00f821e8523023c191428f879605ba025c3f30095093e1278a6e833b06741478bbb05a22ed2147c2d505a62eca02fc07300bd0a262038b5684f7101c5d34253881e094a13bc02108a507e625881f9097509d62088477096104d616c813480a7014c1dc427187be0f8419f426b850206d613582f304fa0abc0da831884d70ebc1da831884d30cbc239831684c7049c12284cc84b70cc4247417b88e605ec1dd84bc84b30fac1f8833f04ab0ab4140425388e6024a127c40514e1092619780a4848f11dc05e423985621072119ca29140a05f451141e182fa0782118c14d029e0152117c405171d089e2c885b50a61066e1a3819a84470b440cb416d866201820adc51d02da0d040ad422182fa2f741d3421589da10ea109c2af06a20a7a107c4a300e10826006801113e107fe01181fe84030abc1a941f7840207da0ffc01d002e280a0fecbc3025d07ee0c384ae83e310a402b82c308d210e20f6c41502430c0c15881eb02420a720f5c3ed091503e600c80f8829700940a541e98122121204bc097024d079e00f81ea83cb008c27141a3881a131a09ec42d0a3d04ee1d7813c81ef068c09d409782460a0c13f8097088210fc21480f683c300641ce41dd87a6117a053c027014d076e1e684d8835f06bc17e41c5838a2cf41a48b44838b0d2c1a78b3683530acc29a40a589e602940e2847109d2125c0ff81a883b304f40b84035849600d20e2c4e9038a148414041c588e213a424b84c5085610e416282c301c6015a0d4c42b09d211c40d4805909b5029621584e908e2136c23884e9092e10ac21d850305ea02941c281d902e102960e280a502e1071628184f308e213a424b842b0876089c0ff81c503b611ac02c41db85ea149c1d041d9875e07561c8805681c70e440b840a581c602920e6c41106b20a620dcc163036b0e3c02b41b183ae075402a41a7812215ca0d0c477063d06660fe8528831b05f422d801f181104ee20a813a808713a413f8503008610e20c0c3e307e20d7a0bbc00f13dd05c6238842b0a0905b6197852282cf070c60384ff0a7e126a06fc1a1027e07ec06f4163863e0c741aa832b00ad00ee1a5803a818b0b64062411187ee04440da40b587ee02d40da415d868e0c22055c3ff0155056e1c3834282af0fc462f414b811a084a0a2c05500c608bc093406d844e01b209ec3cf05da015a097c091074d04861e9805a822f0a9410b411187a60442065c48705aa09540654115882a04f2089c20102b1044613f828105da) (ReplayFast.packedGroup 6 0x12603b8048810b021458b422f803a005c503422d947e101451e4227881e0d3210dc2d90185031e2158471014a13a4063806484272da42028b64840b00940fe420385e62c2a0fdc3bf173907be0468ae6835f0fac1f8833e810b110c04240b9830a02e2042c191035e00440428b1f0022092417841af835e00ec0f741af83b22a7450f80151612061458882d3035e29a20d6c739050503de20a80f7035a09e20fbc50d018502160c8808503eb004458740cf802a06ba042c1911622033c0068084819f012c5874085810a07645848a1f15fa00641d380cf059502160f78415162207645898b1d143e0e2400b808483df064458741e3865e078c25e41b5804206d20f4c25703cf0c8403041df859e0a720edc09116250766589808f15a1074e1a48091071207a20c8cb171622064454e81d182b6030a0c8cb1103222c4a0e6c5950b56130a0e3c347057906d604881aa835f002417441ab86920af2038c18500ee01c40d0c34517ea16442d184c2820304040f7850683230b3c1a483088237002408d4187868e09a20bfc4730179057616a827682a70b541b74137978e089a095cbef02b90486047800f04d1046e00d82a5036d038603c83890642306c1414087802a02161478236807700440258b8d03da2ca4158828102420a64190840d172a2e4401d817f16a5012e0708121081a0ac413f82bf010e02140258ba1030e2ad2025c121081a0ac413f82bf0502101408d818700962ae208dc04b175102165ab8121081a0ac413f82bf0532021c0948b59010a064455282050a2607ec20b84190ff1038615880c30502012c09540878562038405a8087164903860f6811a810f048420682b104fe0afc14080b5009606a407081650246049c0a98199010e04da070c0e1080a2a840458b4681c32d3c0458aa280970ac411c833500960bdc043826f03561374070416f871205ba05cc389017106361da833503b213a403281db0535061e181801f17ae01d20bdcb99080e2c4a09dcb3f080e2c0208dc34f15f903ee10180fa8153046c5ab403f83ee2fb2008c03f00222ac201fc03f0152063201fc03f00222e54008813b02f6074c0c385630aca08ec1558513172e2e44278844d0956105c5c7417b80222ca420a817b044106360088220830f278c2368b7082c70234572410f821e002c00789f88287028c007824e8027004c005800f13e1004e3cf8a10801b004c508800d15a1004e009830e8023004409dc4790a120e4c194816302630ab429a410f94c6002450c40a394aa0024506409b966210145964081880a29e2008c011007f10441ac813b08ee0c6c19481f88023004401f82d70562096c090848f02560ff42068329009606bc26581c6807f026c01f8081014627ac0058a4a8147003c00489fe8023026c008803f04b6028c526800f152d004604d803f021e003400889ea821f28040048a4c8137043c04d82b1091e096c095832900960bdc04384cb0a71044613a8ba6821f00fc084810f13e2003c50880bd08e608f2087c0090016020452c4109946e002454140d181a227f40078a1c81a300240058a668127024c068800f13ee10144fd40d1942e101450d40938012002c04940b7849e002451384051449026e01f8111016e026c58b8b1d16360b4c0c3821b092902de0518afd082a05ec06140a3807e026e0098011045e0822049ca65080a298203ac5670ade08b201fc03f028601d404984110046026c046810f1531026e0bd81a0812700fc0118075012611e42ac8abb156e2ad40e9809b0ace145c0468a9902120be204dc13102fe2a92049c03f0252077c03a8093157a2aec55b84f103a60644552817f0fd9024e2068075012611cc17e407b880a2ad203ac07b013601ec0a180a3007e007c03a810b17560c9428b85670ade074203ac03f014601ec085842b08f230a40e980d1011a2bac23c801f05a6061c05b89e3070e159c2b184b9063a13641718bd704760d5414b829500fe01c4181844f00ea0afc23082fe81a3007c28b8567031902b60928423024d028e120807a810b0ac4095813705ee0212040c2c704d501ee051803f00f6050c0e68081011a0ddc1c380b7021e2baa040c01f034101ee0518143007e01ec2398213011a020405e8aea8103007c0c38081025a278c0a084ff0991020616985670ac62f5c11d81f508a20e1c040832509e20c8a03dc03f0426023403d81d309922eb412d8405036901ee109803f014604a40ef818d0ace0b8c5eb821f030e079c18180ad057e0a0c03d812b01a2064435a421f975210145d04213828600fc051801f0a2e159c2b7818d03a62eac0e8c22d16b9063600f8513026103e6248844b05bd028e20680a3015203e40a4cbad080a2e9207cc0a9007e103400f81d3024206342b38517011a06d42028aed150e28ec198807702920a0415180f8836b06d4574418d83a604a424a818d059a08ca0a1c03f0286011454e8143013607420f3c01f05a6133a0e8c1e7007e050c0228b1b162e07440858ad083cf09040a141d183a6023410f41438186050c0e6c41106b204ea0a1c14303730bd454e4143818611cc01f81110286101c58d8b1d162e13c4169818705ae02f42288a1f063e2b420a1c47317422e945d382d3030e0b5c05e81d1146e0c7c5744111818602a6239840d042602a2061c0c3039a050a05bc1f503ce))) (q (q (ReplayFast.packedGroup 6 0x130c55b40f9801e007c1df8b5d01f22aea0b3c0070352007c0aa830114e6008c0a4c0c7029214e402c4085803e02140588b80810b05dc007801f02ce009c1d481e3003e09245aa80851565078e0f1802316a9078e2d58595003e11cc0f14177803e02c454040a98162007a025c26f017e02b200fc0a90442007c0258006803f022400f82fc81e303c40bb8a0e834f02340d34177801605da10dc1e104362852069c3f101a508a62028acc835b06b413f421b83c2003c4fa41fb858a025a07ac00f01e9069e10d8af8834b003c10241298afe0e52072c12901c905f600589f681eb002c4f9407580aa018c29c4023804603d4045800f15c62bc457281d315cd008e0d280f90046009c0be8023004e069428b8075040a2e6c5cc840503f5008e0d28b8b17022dfc1c4808900462e141df81a71711008e011819e81ab03545cc422395ba003c53a4149835205cc02c80c6800f001c04580130446022c0088a35029228a407c8a048447001c04580131462081451a80b104150786005800914bd001e00380110116056c0f0421b880a2bda108caed080a2ba2107cb7f030e2e5200cc2cf00320a9a003c0070152078404581630116056c10781c3011a2bac10c83250a5e2ba2107c08d15c5078600380a90116001c00980f905f9006615f82ec800f022c003801102b6001c0f0801900222d540458adb09aa0c545ae4019800e07841e380190116004c28b8075041e0c545d541e1800e0044045815b000e07840088b550116004c00c83a90b7216ac5af80e116a5078600c80070116004c07c81e0841f004457584d5173507860088abd1566074455841df85a6033a0d2c08b02b505f65578ab3030e2aea07aca8b14fa2a040e98a7e81e3002c0048a56800f022c009816701ea09240ef80a50642092400c808b075216e40be8019000e03c40d241df814a0c840458b8115c610942dc817d86160e1c0b84167811602c40ad40f58116004c07a8a7301f2293a07ac0b10116004c00c80f516be2d445aa818716ba0efc5ac81df16a503d604580130032145c03a80f5173608145c240f58032022c009800701e20ea42dc8595085203d40b3817d05260696573849f173105f60d28b9e82cf022c5c08ae309aa2e220a4c08f142104be56d808f16a904a61f083cd03f1022e045810b0116011400181290116059c0f08315007602a40a4820904160bf4004817d025e076a105ca3b080a28da104c09d150d0786094808b02ce07840444201948e101452141e183c2022c02280030252059c17e41e18252022c022800302ce0784094808b008a000c0b3822083c3007c054416788e20cf4023816682ff1014516408b81160cc40bf80110112088403082fc8223080425a81a300ad042600680a881170424045800d03b504260458109022208220b5ca8d080a2a3a088c00d0222074c110408b811603be14480028117000c16d8003011603bc06182c1057e09ec0f084070b56146c5d0816b1505022e001842901860b0407a82bf01de09ec0f085a717ce101c0458ba48413003404441e9977a10145df41c3804e01d4167859317ae090a08fc11f176d044e5648405158d02265c18405170d003619e8c07083a13fc16081c3011210dc006410983d204a401d811303b600ec09481ff02120244202803b172628ec0fa8a86821300ec09481ff01222e3c08481d083eb00240e841e9825200ec089811083c30e2415d41db973a10145cc41a580120812096c0470227301c27f816f034a044a00fc17d003e07345fd851b025a112c22d41b3831e06ca0ecc01104b1012600480488107020c0434037806e021a0cdc025045d05be0e1823e81cf09b4043400d8702039a001ca9d0006003458940c9802a0742006c00d010e2bf2042c17d003e139c2b484910b56066a006c0c9161e05bc042821b001907461d485ab0b7203820b7c40d01860f64006cb1102de000c0ec803b001a00ec00f85370752159c2dc85ab03a20e245868a2103c22c8a0e8c36b057505be0e8803b02dd0746061801f05820afc04883a90b560aec1c48b1c83230b1419d82828193000c58980c300062c44064819105a2008401c81d8832306f458d412b801e07da064c0c3162203240c8842d01ea030a064c0c9077e0642064cb1d04462c6a001c1d103e90006001800102561202045c0910451021e064808b153a021c0e8c1d1162103260458a9d1626021c58882d10192000c0ed81e91639076e043808b153a2c440648003162606440de831081932c4c1048b1d03b60322104c19107ba030a064c0210191079e16881e683df11a415a41bd85a200840de41e78692082a0dec34703ce1222045c1bd0115056e04881ee81170bd404380c301de056c04582db077e0f74168802100720b44010820905a200841118389060e2bba104cbb115e20d1c04782108117022c16d82d10042101c01c8ba70712035411b408b880e2e840458b568397072c5c641f7874e0b845e48beb09850326168829c814f008416a8185041e121a043c0c9161e03240088b111626029c58e83890076287c20a8a9d02de0244043416f943e002453440c985ca0bd40fb801105b603240488015007608240b780ee819300ec06441f7814e09ea024c0150091029e05381f7161d029e0fb82e4811710ac1698185014e0594243808b0ad60afc07f83050931) (ReplayFast.packedGroup 6 0x9fa018c00107ba0224000802d07ba09c40d78073081e0364020842b0062020c16e8021184601fc06b803705a2082c0d0820900ee190c30580b300dd00de010802f971a072c009820e805b0a0c16282c30502000420780d9005a053c0a68059005e0ad40a48057027a10cc076402f800200b40a6814f00b20504285828105460a0c15f840f01b201041ee842b0062055c22b80950866062c07680e7070e056c01b82bb0b5600bc030822c805f005402483a900160784068802f14b500de0ad80a9146500b614182c30502103c06c80dd024610d415a81570a1d0016073820d0059000601b8105000a11c41ff80d90416006c055814f029a016400082bf030601f412e8067013209340e480eb024e0e1c0b2815b076205ac1688427046e0d240f04099800a02ac0a68001030601f40a78059006e0414238802d00670184110402d858602641c880c5014203b421b8126800300140558141006e0104082847107fe0364105828304fe0c841518221013a068416880c7006601240168001152500de01b800507fe0364238820a806f00142388037016a03741518141022602740638049150d031e0488b9c813b0274024840501222e62016c01501b62a540c282d3005902a6024816a80cf09741288066806f00142388088800b02a410680c7043e02a412e825f04c2083401b80e9085630bc00280c7019a1014044806103220514100419180c205145ba807115210336054825d04be0984106803701d210ac6178005018e02240c88a93040201c45bb40378856031c1cb803703520724066814909c106462158c2f000a06d4074414585a60baa074c0a9041a031c11040a9985202a4073807f017e051412280e9031b13ac21b81ac81d310ac26c80a901ce30a403f80bf028a0914074842b031a10dc26d418d835a0a0c1d684be82f7101459c4147801e27b2095c47901622cc405e80f9165202c40a3808d004204ac127407180360b3c03841778162004404441718162026a0b3c4051661055623880a50856059c02141498afe0752092c18503bd046627581ac81f7046407d411d968603062028b4080f702ec03d8105155d01ee03d8154817701ec55c805f810e105405a800d015203040f582af04ba108402b824d018a017c05d411380f62ae4018850d00090416082807b1572021c142841308de0f6c00680a9018209740eb81cf027e019c150824b04ca12ec1b880ea820b0a140188005157a2adc5598abb032e2ac2062c10501d501f60a7842b0462018c10a403185fa021c0898141018a00c420780d904a62abc55a8ab3140a01f454c4113810e02ac0c740e78376018c08e8122818b021c00682fc806b021c20780d9001a063c0dd80ab023a062c09f851103ae11a423d80950662055c2b840318852103c04380b501ba068c157814f0062064408e80c500ae062c0ee83fa8063021c0458ab9029200d42028030806b004455940319586021c20780d9141200c45678a51094a07d2018c0310a1a0bf2018c125000a0f7417e4005955e01040024019810e11c42748019072e039c13080350a7900160028113010e10ac054847109d209840b881b3070e010c0638ac100622aaa002c42b010e00141148ab9015211c4274826102e206cc1c38043018e2b14556803182ca0652002c17b010e00140bb8ab8800b10141a3818d064200c4151827f15860afc25484fb000a120a018c347006206362028287158505ee56582f9010e05de054820d018d059e13e82c30319056601383d882ab02c455c4149811a2a6203ec2a500f9051e55184051541049612482fc808b001c0228002815f02d4157808701ba053c20a8191023a062c062809480ff04940938175046101ce03980af00fe1462056c0ad009607240ac822a818f010c16180c6826b00a400580a281b729ec0248aac81a7111c15480d301b504761188063037d035606c8086806b01b401a40a987b6018c0918127038208c2045c0c107b610a420780b503460abc0c48057026a07740c5806309a20152013c0a9004e0216003801f1611009e042808b01520474013840b008a101c00f8b6f16f22dec1a383890591022e054808b028e052420380d48293001c5684147810a04740a480a90116001c568804501162bc4045814707122b920a3c34701160c342d98bc91786119c151827f057e00f457a814703c9052620580a90116001c57d840715a5047608e840d05c904760548007081a2c3a054c40f015203ec08e80a5067213a419a80e303e10476054840d081e047409dcb39080e2bfa08ec085023a103c09d81d3169904ee042811d0152103c20381d3160d0476054840f027503e62028ad881872ce42028b3a815310342078b27081e02a4096809a815302142078ad7034a29b2042c40f1656001c0bd40758232021a011c08d1421007e003800300ea008c203808b003e02c406a4075800e06e2011c11d05cd007e00380c28033055404240078032001c0458ae4800f03e400f808b00322b8c003815515b6070c0d48aeb077e02a4011847109d20294063837d0382083403a4019803203e601d8006810b018c2688074803300645bf801f004e2d4c53f800f010a023c0c3819f172a0efc5c8408581622e3200cc08500322d44180801f000e008c0aa81a902910066042808f004e059c0078019065a061c2ca85ab01f2)) (q (ReplayFast.packedGroup 6 0x1ec00d8061091a063a006c011002600ac0068087001e01440918141039600941a480208033005c209846f0031008610280f500b6284c08d8a5c803700440098087001e01440cd800d005a00ac00d8053021d006e0098087001e01440cd800d005a00ac0918141074e04041d582cf033a0b445058117153500660088013010e003c093802300a212ec259818104ca0da42b8400f801e00ac009c05f002d003e006802d001a021c00b83db0086004403d8021001e004c0138165001a006401a8a45021e061a00cc0050042021c2538487019615ac07f81530832016c0a88018801f00440098413004e0034014801b001e00b40088285001a0b841d48beb0b2a00bc01982cf1736061c5d5400f802200a40098413004e0594006821b0012002c08780d1001e292a009c07b001a035401c8013040900e6008800d02b603540b28023043600e40bc813e806b00440138413149100960088bb715e6012c520400d801a005e00280110046021c00b81ed01b20544028802b004e01ec09c816502f200640af813703d1005e043803500f6024c01f802b0002005c0128059049900fe0088021040a00fc0d381f6807f004408f4035802201ec0118209041600041108035022a02d401f81410546011a01ac005041201ec015803500e2087a019c28b054609fc15f82b9171e0a9451940258022021c02a80eb02520f341e783fa8047009405d8011004a021c06e8141016a0a8c0228023171a00cc53f4023800a00440228087004a008c06e80b502820a8c02f8209024a011e04e80c6808b021c012853300be082a011c011010e009406e814f029a1054000804d008e008c13c8045009211ea026ca85008a0822024c11103ae0132023c011004a021c06e8133028202d41518533082a14445cd8a39006702440244025804a021c1cb81f300a205440158043008e0aa404f803300f5010e043805102a2034a012c04300ba0044015802503fa076a02ec01100560094006802d00ba07dc0fe8b8c80bb004401281fd1565010e021820b00120822021c013001b00340434039800a1554224402d8022056a011c55901ed00660118004801f00140b4815c800b00445aa801116ae001401580ef000e006454f8021165210141688b3100722b5409781f7001e29aa00cc00500560064016805d15522b7c5b98021068e010a02ec02d000a00ac20980d501e20812021c12114ed0066021802d01de0014015807b002204bc01081f703ce06f407880d9082600645be4043805a0014015840500f62b8401081cd011e0c4c53c402d821203ba002c2890006001400ec07b000e2a7a002c005000e2ca400e8091080a2cc4000812d166a00ec01881d0800b02d429980dd05460504016801d012203c41d485b90b56010c002804914ad015606e814f029a1054210805501be01a2021ca2b01c200045174017882a005c0218106805b03740a080b5054614cc20a8091005a0174024817e80bb10540168080805701740158087027500ae53e8007164e00440318b7f170200ac06c827308262e145c48aaf000202e45c5406587120ada015ca3100222dfc5c0800900022e2c557801500560742031c01104262d845b1800d04462a9c0008b6d0712040c1598b67077e2daa02ec01f000e080a02bc0110239013e0038a22809b018c18a81fa807f04540a0821d02f2033c21e8048805700440488b808047029c02680ca8023008c058801100ba03ea011c075002301940bb8087009e019c23b802b06560ca4058841301ca015c161827f0546091c01282190002025c0ba8173036200fc1a0828d0b222f1c201842f02ca0bbc17d8013002201ec13381b70646008c193831902c6058403b834309a61912027c065009e021a033c06502ee02c41108067002601ec01282d103ee0c940a5821080cf05b403d4065810a05c202ec01f0a01016e02d817d14c1016e0078009142d00fe01f84b680b308d4112404f8162054405580bd005605441cb80bf0332013a02ac06d00b9014e10d81c701a1012e1528005811a0012022c08b010d010e12f80668083001c594403f83f20de201bc001166900b606c816f083a0e0c01f401787ae0f541fd4005802e043410b4001800a00040438045069d00160018001800e000400880b1005a2cc4002817a805b00041c9810b08f202c4215822709b213b42708263041a05cc03f80550462064c0f98138800b0004003812a8003001c000800505b2026a002c42b005a001423880a509d201941c884d88063028c09a8146800b00040028031000e2cc45948037004a056c00380c103562cba01bc02502b6001c59880fd049e071407c800f075216e41488b2a8063001c061402d87d60b0c0d681590085001609880050002001c0188037005a2a7a01bc42b008609fc08c8052805b0afc01680a501c60192016c03b0002001c056824f048a05940164031800a00ec0008007085603cc056804b049e09141d08165031a10e415f8a9f005b0c5c1d88a22800b00ec00083c703b202b412280050506142c1628435027a015a002c027078e0764138800500b60a7a002c3c7000200ec05681d9048a06340b2800702860dec0a480ed040e0c5c0ff84f91649000600083dd005a001405a80af01ba0abc0d181890e72053c0a48059076e03b2002c02d0002103c06c803101ce0cdc002840103de) (q (ReplayFast.packedGroup 3 0xac0058003001a0104003801b003a000a005c011002e000a002c003003e00ac01d8007001a0104002812d00322ccc5118ad7001600840328b3480430f1c0aa4005801a007c0038b310042008c000800480470044003800d01810016002800d000e2cd414183210056010401d809702ca024412b80790b6a16e45e3802302be0ea40358a9e8047003405b4021800e00345988041057e101402b8b4b012200041a5803d1669007e0068003000e006454f80410026001c006801b83ce00da00cc011002f00340038b2a8027001c00683170122001c006812d00ad003e00f8004801b021c00b80130056003c0938019001a) (ReplayFast.packedGroup 2 0x7800d069e0004009800280030004008800500060a64006804e800300440008003001a001c0b380090022001400182990822002c0068041000e04b4237803103a230a459a4009800600340038015153d000600280030532002c0068041000e2894537800900022cd40648a9e8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19055 : (runProg 6 (evenMask 217) (s19055,get4 s19055 0) p19055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h11 h25 h50 h66 h69 h75 h77 h89 h98 h116 h118 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s19055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5560,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1456 96),(R Z6734 u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2515 113),Z4733⟩,⟨⟨Z379,Z5828,Z379,Z379⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R (R Z6985 u25 25) u70 70) u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z2958,Z4932⟩,⟨⟨(R u11 Z742 11),(R Z6116 u71 71),(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z2083,(R Z7493 u101 101),Z2083,Z2083⟩,(R u112 (R u96 Z3306 96) 112),Z5034⟩,⟨⟨Z1162,(R Z6468 u85 85),Z1162,Z1162⟩,⟨(R u112 Z2285 112),(R (R Z7698 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3613,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5610,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1533 32),Z6805,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2645,Z4775⟩,⟨⟨Z504,(R Z5872 u127 127),Z504,Z504⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7101 u71 71) u116 116),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2999,Z4949⟩,⟨⟨Z920,Z6182,Z920,Z920⟩,⟨Z2136,Z7536,Z2136,Z2136⟩,Z3335,Z5078⟩,⟨⟨(R u96 Z1232 96),(R (R Z6520 u25 25) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7719 u25 25) u89 89) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3661,Z5367⟩⟩,⟨⟨⟨Z165,(R Z5707 u127 127),Z165,Z165⟩,⟨(R u32 Z1578 32),(R Z6856 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R Z2786 u114 114) 118),(R Z4875 u127 127)⟩,⟨⟨(R u11 Z536 11),Z6002,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z7145 u71 71) u101 101),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3077,Z4974⟩,⟨⟨Z989,Z6226,Z989,Z989⟩,⟨Z2189,(R Z7612 u116 116),Z2189,Z2189⟩,Z3399,Z5157⟩,⟨⟨Z1351,(R Z6614 u101 101),Z1351,Z1351⟩,(R u48 Z2402 48),Z3756,Z5405⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5771,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1645 96),(R (R Z6911 u70 70) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2840,Z4915⟩,⟨⟨(R u77 (R u69 Z653 69) 77),(R (R (R Z6058 u25 25) u70 70) u89 89),(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,⟨(R Z2028 u71 71),(R Z7235 u85 85),(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R Z3157 u127 127),(R Z5001 u127 127)⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6422,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2238 u75 75),(R (R Z7652 u85 85) u101 101),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3500,Z5214⟩,⟨⟨(R Z1411 u75 75),Z6694,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2473 112),Z3854,Z5519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5565 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z6742 u71 71) u116 116),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,(R u50 (R u49 Z2531 49) 50),Z4742⟩,⟨⟨(R Z404 u71 71),(R Z5837 u127 127),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R Z1787 u33 33),(R (R (R Z6990 u25 25) u70 70) u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u50 Z2964 50),(R Z4936 u127 127)⟩,⟨⟨Z777,(R (R (R Z6126 u25 25) u71 71) u89 89),Z777,Z777⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R (R Z7501 u25 25) u85 85) u89 89),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3318,Z5042⟩,⟨⟨Z1181,(R Z6484 u85 85),Z1181,Z1181⟩,⟨Z2312,(R (R Z7703 u25 25) u89 89),Z2312,Z2312⟩,Z3618,Z5345⟩⟩,⟨⟨⟨Z141,(R Z5649 u127 127),Z141,Z141⟩,⟨(R u96 Z1547 96),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u118 (R u113 Z2708 113) 118),(R Z4798 u127 127)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z5930 u116 116),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1843,(R (R (R Z7110 u71 71) u85 85) u101 101),Z1843,Z1843⟩,Z3018,Z4956⟩,⟨⟨Z936,(R (R Z6192 u25 25) u89 89),Z936,Z936⟩,⟨(R u98 Z2164 98),(R (R (R Z7580 u25 25) u89 89) u101 101),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3351,Z5094⟩,⟨⟨(R u96 Z1242 96),(R (R Z6532 u25 25) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2363 48),(R (R Z7727 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3668,Z5374⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5714,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1599 96),Z6879,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2797,(R Z4900 u127 127)⟩,⟨⟨(R u11 Z569 11),Z6014,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1978,(R Z7155 u71 71),Z1978,Z1978⟩,(R Z3103 u116 116),Z4979⟩,⟨⟨Z999,(R Z6378 u116 116),Z999,Z999⟩,⟨(R u11 Z2204 11),(R Z7620 u116 116),(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3427,(R Z5191 u127 127)⟩,⟨⟨(R Z1356 u89 89),(R Z6624 u101 101),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2409 48),Z3763,(R Z5416 u127 127)⟩⟩,⟨⟨⟨Z310,Z5779,Z310,Z310⟩,⟨(R u96 Z1649 96),(R (R (R Z6948 u25 25) u70 70) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2869 118),(R Z4920 u127 127)⟩,⟨⟨(R u77 (R u69 Z664 69) 77),(R Z6074 u70 70),(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,⟨(R u48 Z2047 48),(R (R (R Z7242 u25 25) u89 89) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u118 Z3189 118),Z5013⟩,⟨⟨Z1100,Z6434,Z1100,Z1100⟩,⟨(R u48 Z2248 48),(R Z7657 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3506,(R Z5234 u127 127)⟩,⟨⟨(R u32 Z1420 32),Z6708,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2477 112),Z3861,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1519,(R (R Z6753 u25 25) u89 89),Z1519,Z1519⟩,(R u113 Z2615 113),Z4751⟩,⟨⟨(R u11 (R u1 Z421 1) 11),(R Z5859 u127 127),(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨Z1796,(R (R Z7016 u70 70) u116 116),Z1796,Z1796⟩,Z2985,Z4940⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6142 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2112,(R (R (R Z7514 u25 25) u89 89) u101 101),Z2112,Z2112⟩,Z3322,(R Z5055 u127 127)⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R (R Z6500 u25 25) u89 89),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u77 Z2337 77),(R (R (R Z7708 u25 25) u89 89) u101 101),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3645,Z5355⟩⟩,⟨⟨⟨Z156,Z5667,Z156,Z156⟩,⟨(R u96 Z1557 96),(R (R Z6830 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u118 Z2770 118),Z4817⟩,⟨⟨(R u11 Z518 11),Z5962,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u98 Z1848 98),(R (R (R (R Z7120 u25 25) u71 71) u89 89) u101 101),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z3046 u127 127),Z4961⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6206,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u98 Z2171 98),(R (R Z7585 u25 25) u89 89),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3372,(R Z5114 u127 127)⟩,⟨⟨Z1307,Z6576,Z1307,Z1307⟩,⟨(R u112 Z2377 112),(R (R Z7732 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3677,Z5380⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5743,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1604 96),(R (R (R Z6895 u70 70) u71 71) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2813 u51 51) u53 53),Z4905⟩,⟨⟨(R Z613 u75 75),(R (R Z6032 u70 70) u71 71),(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1990,(R (R Z7204 u25 25) u89 89),Z1990,Z1990⟩,Z3109,Z4991⟩,⟨⟨Z1018,Z6392,Z1018,Z1018⟩,⟨Z2217,(R (R (R Z7634 u25 25) u85 85) u89 89),Z2217,Z2217⟩,Z3437,Z5195⟩,⟨⟨(R u11 Z1379 11),Z6640,(R u11 Z1379 11),(R u11 Z1379 11)⟩,(R u112 Z2431 112),Z3823,Z5454⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5786,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1653 96),(R Z6968 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2924 113),Z4924⟩,⟨⟨(R Z692 u13 13),(R Z6086 u70 70),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u112 Z2064 112),(R (R Z7247 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3222,Z5018⟩,⟨⟨(R Z1121 u54 54),Z6448,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2261 48),(R (R Z7663 u85 85) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3525,(R Z5311 u127 127)⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6720 u25 25) u70 70) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2481 112),Z3868,(R Z5541 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5584,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1523 32),Z6760,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 Z2640 50),(R Z4767 u127 127)⟩,⟨⟨Z480,Z5866,Z480,Z480⟩,⟨(R Z1812 u97 97),(R (R (R Z7042 u25 25) u71 71) u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2994 u114 114),Z4944⟩,⟨⟨Z883,(R Z6160 u71 71),Z883,Z883⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7519 u25 25) u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3327,Z5064⟩,⟨⟨(R u32 Z1215 32),(R (R Z6508 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7712 u25 25) u89 89) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3654,Z5360⟩⟩,⟨⟨⟨Z161,(R Z5692 u127 127),Z161,Z161⟩,⟨Z1572,(R (R Z6835 u25 25) u89 89),Z1572,Z1572⟩,(R u118 (R Z2781 u114 114) 118),Z4843⟩,⟨⟨(R u11 Z525 11),(R Z5982 u85 85),(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7125 u25 25) u71 71) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3050 u127 127),Z4969⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6218,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u98 Z2179 98),(R Z7599 u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3385,Z5138⟩,⟨⟨Z1333,Z6596,Z1333,Z1333⟩,⟨(R u112 Z2387 112),(R Z7800 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3706,Z5394⟩⟩,⟨⟨⟨Z262,(R Z5751 u127 127),Z262,Z262⟩,⟨(R u32 Z1636 32),(R (R (R Z6906 u25 25) u70 70) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2835 u127 127),Z4910⟩,⟨⟨(R u77 (R u69 Z646 69) 77),(R Z6046 u70 70),(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,⟨Z2020,(R Z7221 u116 116),Z2020,Z2020⟩,(R Z3152 u127 127),Z4996⟩,⟨⟨(R Z1040 u116 116),(R (R Z6408 u25 25) u89 89),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2229,(R (R (R Z7639 u25 25) u85 85) u89 89),Z2229,Z2229⟩,Z3455,Z5201⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z6664 u116 116),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u48 Z2457 48),Z3828,Z5473⟩⟩,⟨⟨⟨Z359,(R Z5815 u127 127),Z359,Z359⟩,⟨(R u96 Z1657 96),(R (R Z6979 u70 70) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2936 113),Z4928⟩,⟨⟨Z697,(R Z6098 u70 70),Z697,Z697⟩,⟨(R u112 Z2073 112),Z7275,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5029⟩,⟨⟨Z1148,(R Z6460 u85 85),Z1148,Z1148⟩,⟨(R u112 Z2275 112),(R (R Z7676 u85 85) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3533,Z5327⟩,⟨⟨(R u96 Z1446 96),(R Z6727 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2485 112),Z3876,Z5548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5562,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1457 96),(R Z6735 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4734⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z5832,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R (R (R Z6986 u25 25) u70 70) u89 89) u116 116),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z2959,Z4933⟩,⟨⟨(R Z748 u13 13),(R Z6118 u71 71),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z2084,(R Z7495 u116 116),Z2084,Z2084⟩,(R u112 (R u96 Z3309 96) 112),(R Z5035 u127 127)⟩,⟨⟨Z1163,(R (R Z6472 u85 85) u116 116),Z1163,Z1163⟩,⟨(R u112 Z2286 112),(R (R (R Z7699 u25 25) u89 89) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3614,Z5340⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z5611,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨(R u32 Z1534 32),(R (R Z6807 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2646,Z4776⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5875,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1818,(R Z7104 u71 71),Z1818,Z1818⟩,Z3005,Z4950⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6186 u85 85),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2146,(R Z7556 u116 116),Z2146,Z2146⟩,Z3337,Z5080⟩,⟨⟨(R u96 Z1236 96),(R (R Z6524 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7720 u25 25) u89 89) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3663,Z5368⟩⟩,⟨⟨⟨Z185,Z5710,Z185,Z185⟩,⟨(R u32 Z1579 32),(R Z6863 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2787,Z4877⟩,⟨⟨Z565,Z6004,Z565,Z565⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R (R Z7146 u71 71) u101 101) u116 116),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z3078,Z4976⟩,⟨⟨Z991,Z6232,Z991,Z991⟩,⟨(R u11 Z2193 11),Z7615,(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3417,(R Z5171 u127 127)⟩,⟨⟨Z1353,(R Z6616 u101 101),Z1353,Z1353⟩,(R u48 Z2403 48),Z3758,Z5410⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5774,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1646 96),(R Z6913 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2864 u54 54),Z4916⟩,⟨⟨(R u77 Z654 77),(R (R (R Z6060 u25 25) u70 70) u89 89),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u48 Z2038 48),(R (R Z7239 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3181,Z5002⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6424,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2240 u75 75),(R Z7653 u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3501,Z5225⟩,⟨⟨(R (R Z1412 u75 75) u89 89),Z6696,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u112 Z2474 112),Z3855,Z5524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u77 Z1502 77),(R Z6744 u71 71),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u113 Z2612 113),Z4743⟩,⟨⟨(R Z405 u70 70),(R Z5849 u127 127),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R (R Z6991 u25 25) u70 70) u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2976,Z4937⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6128 u25 25) u71 71) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7503 u85 85),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3319,Z5044⟩,⟨⟨Z1192,(R Z6488 u85 85),Z1192,Z1192⟩,⟨(R Z2318 u13 13),(R (R Z7704 u25 25) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3619,Z5346⟩⟩,⟨⟨⟨Z152,(R Z5652 u127 127),Z152,Z152⟩,⟨(R u96 Z1548 96),(R (R Z6821 u85 85) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u118 (R u113 Z2712 113) 118),Z4799⟩,⟨⟨(R Z511 u66 66),(R Z5954 u70 70),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1844 u34 34),(R (R Z7111 u71 71) u85 85),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z3021 u51 51) u57 57),Z4957⟩,⟨⟨Z941,Z6198,Z941,Z941⟩,⟨(R u98 Z2167 98),(R (R Z7581 u25 25) u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3352,Z5105⟩,⟨⟨(R u96 Z1244 96),(R Z6570 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2364 48),(R (R Z7728 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3670,Z5375⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5715,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1600 96),(R (R Z6884 u70 70) u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2807,(R Z4902 u127 127)⟩,⟨⟨Z591,Z6016,Z591,Z591⟩,⟨Z1981,(R (R Z7159 u71 71) u116 116),Z1981,Z1981⟩,(R Z3104 u116 116),Z4981⟩,⟨⟨Z1005,(R Z6380 u116 116),Z1005,Z1005⟩,⟨(R u11 Z2205 11),(R Z7621 u116 116),(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3433,(R Z5192 u127 127)⟩,⟨⟨Z1359,(R Z6628 u101 101),Z1359,Z1359⟩,(R u48 Z2410 48),Z3764,(R Z5417 u127 127)⟩⟩,⟨⟨⟨Z319,Z5780,Z319,Z319⟩,⟨(R u96 Z1650 96),(R (R Z6959 u70 70) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2870 118),Z4921⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R Z6076 u70 70),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u48 Z2050 48),(R (R Z7244 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u118 Z3192 118),Z5014⟩,⟨⟨Z1101,Z6436,Z1101,Z1101⟩,⟨(R u48 Z2254 48),(R Z7658 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3519,Z5277⟩,⟨⟨(R u32 Z1426 32),(R (R Z6713 u70 70) u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2478 112),Z3862,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5580 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1520 32),(R Z6756 u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2616 113),Z4754⟩,⟨⟨Z459,(R Z5861 u127 127),Z459,Z459⟩,⟨Z1797,(R Z7019 u70 70),Z1797,Z1797⟩,Z2988,Z4941⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6148 u71 71) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2115,(R (R Z7515 u25 25) u89 89),Z2115,Z2115⟩,Z3323,(R Z5056 u127 127)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R (R Z6502 u25 25) u89 89) u101 101),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u77 Z2340 77),(R (R (R Z7709 u25 25) u89 89) u101 101),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3649,Z5356⟩⟩,⟨⟨⟨Z158,(R Z5671 u127 127),Z158,Z158⟩,⟨(R u96 Z1558 96),(R (R (R Z6831 u25 25) u89 89) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u118 Z2774 118),Z4822⟩,⟨⟨(R u11 Z519 11),Z5964,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u98 Z1857 98),(R (R (R Z7121 u25 25) u71 71) u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z3047 u127 127),Z4966⟩,⟨⟨Z967,Z6208,Z967,Z967⟩,⟨Z2172,(R (R Z7586 u25 25) u89 89),Z2172,Z2172⟩,Z3375,Z5128⟩,⟨⟨Z1325,(R Z6580 u116 116),Z1325,Z1325⟩,⟨(R u112 Z2378 112),(R (R Z7770 u101 101) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3699,(R Z5381 u127 127)⟩⟩,⟨⟨⟨Z258,Z5744,Z258,Z258⟩,⟨(R u96 Z1606 96),(R Z6903 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2823,Z4906⟩,⟨⟨(R Z614 u75 75),(R Z6034 u70 70),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1993,Z7213,Z1993,Z1993⟩,Z3115,Z4992⟩,⟨⟨Z1027,(R Z6402 u85 85),Z1027,Z1027⟩,⟨Z2223,(R (R (R (R Z7635 u25 25) u85 85) u89 89) u101 101),Z2223,Z2223⟩,Z3451,Z5196⟩,⟨⟨(R u11 Z1380 11),Z6642,(R u11 Z1380 11),(R u11 Z1380 11)⟩,(R u112 Z2432 112),Z3824,Z5466⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z5787 u127 127),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1654 96),(R (R (R (R Z6971 u25 25) u70 70) u85 85) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2927 113),Z4925⟩,⟨⟨(R Z693 u13 13),(R Z6088 u70 70),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u112 Z2067 112),(R Z7265 u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3234,Z5019⟩,⟨⟨(R u118 Z1134 118),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2269 112),(R (R Z7665 u85 85) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3528,(R Z5312 u127 127)⟩,⟨⟨(R u96 Z1440 96),(R (R Z6723 u70 70) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2482 112),Z3873,Z5543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5585 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1530 32),Z6761,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u50 Z2641 50),Z4768⟩,⟨⟨Z497,(R Z5867 u127 127),Z497,Z497⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7049 u71 71),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2996 u114 114),Z4945⟩,⟨⟨(R u50 Z896 50),(R Z6162 u71 71),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7520 u25 25) u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3328,Z5065⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z6510 u25 25) u89 89) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2350 48),(R (R Z7714 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3656,(R Z5362 u127 127)⟩⟩,⟨⟨⟨Z162,(R Z5697 u127 127),Z162,Z162⟩,⟨(R u32 Z1573 32),(R (R Z6836 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u118 (R Z2782 u114 114) 118),(R Z4848 u127 127)⟩,⟨⟨(R u11 Z531 11),(R (R Z5986 u25 25) u89 89),(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7126 u25 25) u71 71) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z3051 u127 127),Z4971⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6220,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u98 Z2180 98),Z7602,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3388,(R Z5147 u127 127)⟩,⟨⟨Z1347,(R Z6602 u101 101),Z1347,Z1347⟩,⟨(R u112 Z2388 112),(R (R Z7804 u101 101) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3708,Z5397⟩⟩,⟨⟨⟨Z263,Z5762,Z263,Z263⟩,⟨(R u32 Z1642 32),(R Z6908 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2837 u127 127),Z4911⟩,⟨⟨(R u77 Z647 77),(R Z6048 u70 70),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z2024 u101 101),(R (R (R Z7227 u25 25) u85 85) u89 89),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R Z3153 u127 127),Z4997⟩,⟨⟨(R Z1041 u116 116),Z6416,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2232,(R (R (R Z7640 u25 25) u85 85) u89 89),Z2232,Z2232⟩,Z3456,Z5202⟩,⟨⟨(R Z1408 u89 89),(R Z6668 u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2463 48),Z3829,(R Z5505 u127 127)⟩⟩,⟨⟨⟨Z360,(R Z5816 u127 127),Z360,Z360⟩,⟨(R u96 Z1658 96),(R (R Z6980 u70 70) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2942 u89 89),Z4929⟩,⟨⟨(R u77 Z704 77),(R Z6102 u71 71),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u112 Z2074 112),(R Z7281 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5030⟩,⟨⟨Z1152,(R (R Z6462 u85 85) u101 101),Z1152,Z1152⟩,⟨(R u112 Z2279 112),(R (R Z7677 u85 85) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3564,Z5330⟩,⟨⟨(R u96 Z1450 96),(R Z6728 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2487 112),Z3878,Z5549⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1458 96),(R (R (R Z6737 u25 25) u71 71) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u50 (R u49 Z2524 49) 50),Z4735⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z5833,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1765,(R (R (R Z6988 u25 25) u70 70) u89 89),Z1765,Z1765⟩,(R u50 Z2961 50),Z4934⟩,⟨⟨(R u77 Z766 77),(R (R Z6122 u71 71) u85 85),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7498,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),Z5036⟩,⟨⟨Z1164,(R Z6478 u85 85),Z1164,Z1164⟩,⟨(R u112 Z2287 112),(R (R Z7701 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3615,Z5342⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z5612,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u32 Z1535 32),(R Z6812 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2647,Z4778⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z5879 u70 70),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1828,(R (R (R (R Z7107 u25 25) u71 71) u85 85) u89 89),Z1828,Z1828⟩,Z3006,(R Z4951 u127 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6188 u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z2158 u34 34),(R (R (R Z7567 u25 25) u85 85) u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3339,(R Z5087 u127 127)⟩,⟨⟨(R u96 Z1238 96),(R (R Z6526 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7721 u25 25) u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3665,Z5371⟩⟩,⟨⟨⟨Z186,Z5711,Z186,Z186⟩,⟨(R u32 Z1581 32),Z6865,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2795,Z4881⟩,⟨⟨(R u11 Z567 11),(R Z6006 u116 116),(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z7150 u71 71) u101 101),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z3081,Z4977⟩,⟨⟨Z992,Z6350,Z992,Z992⟩,⟨(R u11 Z2202 11),Z7616,(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3424,(R Z5182 u127 127)⟩,⟨⟨(R Z1354 u89 89),(R Z6620 u101 101),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2404 48),Z3759,(R Z5411 u127 127)⟩⟩,⟨⟨⟨Z308,Z5777,Z308,Z308⟩,⟨(R u96 Z1647 96),(R Z6914 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2865,Z4917⟩,⟨⟨(R u77 (R u69 Z658 69) 77),(R Z6066 u70 70),(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,⟨(R u48 Z2041 48),(R (R (R Z7240 u25 25) u89 89) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3182 u54 54),Z5004⟩,⟨⟨Z1095,(R Z6426 u116 116),Z1095,Z1095⟩,⟨Z2242,(R (R Z7654 u85 85) u116 116),Z2242,Z2242⟩,Z3503,Z5227⟩,⟨⟨Z1413,Z6700,Z1413,Z1413⟩,(R u112 Z2475 112),Z3859,Z5525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5576 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u77 Z1508 77),Z6751,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u113 Z2613 113),Z4745⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R Z5851 u127 127),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R (R Z7010 u70 70) u101 101) u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2982,Z4938⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6134 u71 71),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7511 u85 85),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3320,(R Z5046 u127 127)⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z6492 u85 85),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u77 Z2328 77),(R (R (R Z7705 u25 25) u89 89) u101 101),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3620,Z5347⟩⟩,⟨⟨⟨Z153,Z5665,Z153,Z153⟩,⟨(R u96 Z1549 96),(R Z6826 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2718 113),Z4805⟩,⟨⟨(R u11 Z513 11),(R Z5956 u70 70),(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u98 Z1845 98),(R (R Z7116 u71 71) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3029,Z4958⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6200,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2169,(R (R (R Z7582 u25 25) u89 89) u116 116),Z2169,Z2169⟩,Z3353,Z5106⟩,⟨⟨(R u96 Z1245 96),(R Z6572 u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2375 112),(R (R Z7730 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3672,Z5376⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z5716 u127 127),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1601 96),(R (R Z6887 u70 70) u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2809 u51 51) u53 53),(R Z4903 u127 127)⟩,⟨⟨Z606,Z6020,Z606,Z606⟩,⟨Z1988,(R (R Z7161 u71 71) u116 116),Z1988,Z1988⟩,Z3105,Z4983⟩,⟨⟨Z1016,Z6388,Z1016,Z1016⟩,⟨(R u11 Z2208 11),(R Z7622 u116 116),(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3434,Z5193⟩,⟨⟨Z1360,(R Z6630 u116 116),Z1360,Z1360⟩,(R u112 Z2428 112),Z3820,Z5422⟩⟩,⟨⟨⟨Z320,Z5784,Z320,Z320⟩,⟨(R u96 Z1651 96),(R (R (R Z6960 u25 25) u70 70) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2891 u116 116),Z4922⟩,⟨⟨Z671,(R (R Z6078 u70 70) u116 116),Z671,Z671⟩,⟨(R u112 Z2058 112),(R (R Z7245 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u118 Z3193 118),Z5015⟩,⟨⟨Z1103,Z6440,Z1103,Z1103⟩,⟨(R u48 Z2255 48),(R Z7659 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3521,Z5286⟩,⟨⟨(R u32 Z1430 32),(R Z6718 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2479 112),Z3863,(R Z5531 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5581,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1521 32),Z6757,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2617 113),Z4760⟩,⟨⟨Z471,(R Z5862 u127 127),Z471,Z471⟩,⟨Z1799,(R Z7032 u70 70),Z1799,Z1799⟩,Z2991,Z4942⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6154 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2121,(R (R (R Z7516 u25 25) u89 89) u116 116),Z2121,Z2121⟩,Z3325,Z5057⟩,⟨⟨(R Z1199 u71 71),(R (R (R Z6504 u25 25) u89 89) u101 101),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2342 u101 101),(R (R (R Z7710 u25 25) u89 89) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3651,Z5357⟩⟩,⟨⟨⟨Z159,(R Z5679 u127 127),Z159,Z159⟩,⟨(R u96 Z1559 96),(R (R Z6832 u25 25) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u118 Z2776 118),(R Z4825 u127 127)⟩,⟨⟨(R u11 Z522 11),Z5974,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R Z1869 u116 116),(R (R (R (R Z7122 u25 25) u71 71) u89 89) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z3048 u127 127),Z4967⟩,⟨⟨Z969,(R Z6210 u116 116),Z969,Z969⟩,⟨(R u98 Z2176 98),(R (R Z7587 u25 25) u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3378,Z5132⟩,⟨⟨Z1327,Z6586,Z1327,Z1327⟩,⟨(R u112 Z2385 112),(R Z7783 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3701,(R Z5389 u127 127)⟩⟩,⟨⟨⟨Z260,Z5748,Z260,Z260⟩,⟨(R u32 Z1632 32),(R Z6904 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2829,Z4907⟩,⟨⟨(R Z616 u75 75),(R Z6035 u70 70),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1996,(R Z7215 u85 85),Z1996,Z1996⟩,Z3121,Z4994⟩,⟨⟨Z1029,(R Z6404 u85 85),Z1029,Z1029⟩,⟨Z2226,(R (R (R Z7636 u25 25) u85 85) u89 89),Z2226,Z2226⟩,Z3452,Z5197⟩,⟨⟨Z1395,Z6648,Z1395,Z1395⟩,(R u112 Z2434 112),Z3825,Z5467⟩⟩,⟨⟨⟨Z353,(R Z5788 u127 127),Z353,Z353⟩,⟨(R u96 Z1655 96),(R (R Z6973 u70 70) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2930 113),Z4926⟩,⟨⟨(R Z694 u13 13),(R Z6092 u70 70),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u112 Z2070 112),(R (R Z7266 u101 101) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3236,(R Z5020 u127 127)⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2273 112),(R (R Z7667 u85 85) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3530,Z5317⟩,⟨⟨(R u96 Z1444 96),(R Z6724 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2483 112),Z3874,Z5544⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R Z5586 u127 127),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u32 Z1531 32),Z6762,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u50 Z2642 50),Z4769⟩,⟨⟨Z498,(R Z5870 u127 127),Z498,Z498⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z7084 u25 25) u71 71) u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R Z2997 u114 114),Z4946⟩,⟨⟨(R u50 Z899 50),(R Z6168 u71 71),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7521 u25 25) u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3331,Z5067⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z6512 u25 25) u89 89) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2351 48),(R (R Z7715 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3658,Z5363⟩⟩,⟨⟨⟨Z163,(R Z5704 u127 127),Z163,Z163⟩,⟨(R u32 Z1575 32),(R Z6850 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u118 (R Z2783 u114 114) 118),Z4868⟩,⟨⟨(R u11 Z533 11),(R Z5998 u101 101),(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7127 u25 25) u71 71) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3074,Z4972⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6222,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u98 Z2182 98),Z7603,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3394,Z5154⟩,⟨⟨Z1348,(R Z6604 u101 101),Z1348,Z1348⟩,⟨(R u112 Z2389 112),(R Z7819 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3710,(R Z5402 u127 127)⟩⟩,⟨⟨⟨Z265,Z5764,Z265,Z265⟩,⟨(R u96 Z1643 96),(R (R Z6909 u70 70) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2838 u127 127),Z4912⟩,⟨⟨(R u77 Z648 77),(R Z6050 u70 70),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z7229 u85 85),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,(R Z3155 u127 127),Z4999⟩,⟨⟨Z1044,(R Z6418 u101 101),Z1044,Z1044⟩,⟨Z2236,(R (R (R Z7641 u25 25) u85 85) u89 89),Z2236,Z2236⟩,Z3460,Z5205⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6672 u116 116),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2471 48),Z3830,(R Z5508 u127 127)⟩⟩,⟨⟨⟨Z366,Z5824,Z366,Z366⟩,⟨(R u98 Z1749 98),(R (R (R Z6983 u25 25) u70 70) u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2946,Z4930⟩,⟨⟨(R Z723 u70 70),(R Z6104 u71 71),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u112 Z2076 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5031⟩,⟨⟨Z1160,(R (R Z6464 u85 85) u101 101),Z1160,Z1160⟩,⟨(R u112 Z2280 112),(R Z7687 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3566,Z5332⟩,⟨⟨(R u96 Z1451 96),(R Z6729 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2511 113),Z3880,(R Z5550 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z5564,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z1466,(R Z6739 u71 71),Z1466,Z1466⟩,(R u50 (R u49 Z2526 49) 50),Z4736⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R Z5836 u127 127),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6989 u25 25) u70 70) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2962,Z4935⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R Z6124 u71 71) u85 85),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R Z2105 u33 33),Z7500,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3317,(R Z5041 u127 127)⟩,⟨⟨Z1167,(R Z6480 u85 85),Z1167,Z1167⟩,⟨Z2295,(R (R Z7702 u25 25) u89 89),Z2295,Z2295⟩,Z3617,Z5344⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5624 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1546 96),Z6815,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2648,(R Z4783 u127 127)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5919,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1839 u34 34),(R (R Z7109 u71 71) u85 85),(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z3009,Z4952⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6190 u25 25) u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z2162 u34 34),(R (R Z7579 u25 25) u89 89),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3341,Z5092⟩,⟨⟨(R u96 Z1241 96),(R (R Z6528 u25 25) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7722 u25 25) u89 89) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3666,(R Z5372 u127 127)⟩⟩,⟨⟨⟨Z187,Z5712,Z187,Z187⟩,⟨(R u32 Z1582 32),Z6866,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2796,(R Z4882 u127 127)⟩,⟨⟨(R u11 Z568 11),(R Z6008 u116 116),(R u11 Z568 11),(R u11 Z568 11)⟩,⟨Z1977,(R (R Z7152 u71 71) u116 116),Z1977,Z1977⟩,(R Z3099 u116 116),(R Z4978 u127 127)⟩,⟨⟨Z993,(R Z6370 u101 101),Z993,Z993⟩,⟨Z2203,(R Z7619 u116 116),Z2203,Z2203⟩,Z3425,(R Z5189 u127 127)⟩,⟨⟨(R Z1355 u89 89),(R Z6622 u101 101),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2405 48),Z3760,(R Z5414 u127 127)⟩⟩,⟨⟨⟨Z309,(R Z5778 u127 127),Z309,Z309⟩,⟨(R u96 Z1648 96),(R Z6915 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2866 u54 54),Z4918⟩,⟨⟨(R u77 (R u69 Z659 69) 77),(R (R Z6070 u70 70) u101 101),(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,⟨(R u48 Z2044 48),(R (R Z7241 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3184 u54 54),Z5006⟩,⟨⟨Z1098,(R Z6428 u116 116),Z1098,Z1098⟩,⟨(R u48 Z2243 48),(R Z7656 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3505,Z5231⟩,⟨⟨(R u32 Z1414 32),Z6704,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2476 112),Z3860,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5577,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6752 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2614 113),Z4746⟩,⟨⟨(R u1 Z415 1),(R Z5852 u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7013 u70 70) u101 101),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z2984,Z4939⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6138 u71 71) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2110,(R (R Z7513 u25 25) u89 89),Z2110,Z2110⟩,Z3321,(R Z5053 u127 127)⟩,⟨⟨(R Z1196 u85 85),(R (R Z6498 u25 25) u89 89),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u77 Z2334 77),(R (R (R (R Z7706 u25 25) u89 89) u101 101) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3644,Z5353⟩⟩,⟨⟨⟨Z154,Z5666,Z154,Z154⟩,⟨(R u96 Z1556 96),(R Z6828 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u118 Z2769 118),Z4807⟩,⟨⟨(R u11 Z516 11),(R Z5958 u71 71),(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u98 Z1846 98),(R (R (R Z7119 u25 25) u71 71) u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3041,Z4960⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6202 u101 101),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z2170 98),(R (R Z7584 u25 25) u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3359,Z5107⟩,⟨⟨(R u96 Z1247 96),Z6574,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2376 112),(R (R Z7731 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3675,Z5379⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5728,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1603 96),(R (R (R (R Z6890 u25 25) u70 70) u71 71) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2810 u51 51) u53 53),Z4904⟩,⟨⟨(R Z612 u75 75),(R (R Z6030 u70 70) u71 71),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1989,(R (R Z7162 u71 71) u116 116),Z1989,Z1989⟩,Z3108,Z4985⟩,⟨⟨Z1017,Z6390,Z1017,Z1017⟩,⟨(R u11 Z2209 11),Z7627,(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3436,Z5194⟩,⟨⟨(R u11 Z1370 11),(R Z6632 u116 116),(R u11 Z1370 11),(R u11 Z1370 11)⟩,(R u112 Z2429 112),Z3821,(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z5785 u127 127),(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1652 96),(R (R Z6965 u70 70) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2921 113),Z4923⟩,⟨⟨Z690,(R (R Z6080 u70 70) u116 116),Z690,Z690⟩,⟨(R u112 Z2061 112),(R (R Z7246 u25 25) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3207,Z5016⟩,⟨⟨Z1116,Z6444,Z1116,Z1116⟩,⟨(R u48 Z2259 48),(R (R (R Z7661 u85 85) u101 101) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3524,(R Z5309 u127 127)⟩,⟨⟨(R u32 Z1431 32),(R (R Z6719 u70 70) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2480 112),Z3866,Z5534⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z5582,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R u32 Z1522 32),(R Z6758 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 Z2639 50),Z4762⟩,⟨⟨Z472,Z5864,Z472,Z472⟩,⟨Z1808,(R Z7039 u71 71),Z1808,Z1808⟩,(R Z2993 u114 114),Z4943⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6156 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z2130 u97 97),(R (R Z7518 u25 25) u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3326,Z5058⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R Z6506 u25 25) u89 89),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2348,(R (R (R Z7711 u25 25) u89 89) u101 101),Z2348,Z2348⟩,Z3653,Z5358⟩⟩,⟨⟨⟨Z160,Z5689,Z160,Z160⟩,⟨(R u96 Z1561 96),(R (R (R Z6833 u25 25) u89 89) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u118 Z2780 118),Z4839⟩,⟨⟨(R u11 Z524 11),Z5978,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z7124 u25 25) u71 71) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3049,Z4968⟩,⟨⟨Z971,(R Z6212 u116 116),Z971,Z971⟩,⟨(R u98 Z2177 98),Z7598,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3384,(R Z5137 u127 127)⟩,⟨⟨(R Z1328 u25 25),Z6592,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2386 112),(R (R Z7797 u101 101) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3703,Z5390⟩⟩,⟨⟨⟨Z261,Z5750,Z261,Z261⟩,⟨(R u32 Z1634 32),(R (R Z6905 u70 70) u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R Z2834 u127 127),Z4909⟩,⟨⟨Z617,(R Z6036 u70 70),Z617,Z617⟩,⟨Z2009,(R (R Z7216 u25 25) u89 89),Z2009,Z2009⟩,Z3138,Z4995⟩,⟨⟨(R Z1039 u116 116),(R (R Z6406 u25 25) u89 89),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2227,(R (R (R (R Z7637 u25 25) u85 85) u89 89) u116 116),Z2227,Z2227⟩,Z3454,Z5198⟩,⟨⟨Z1404,(R Z6660 u116 116),Z1404,Z1404⟩,(R u112 Z2436 112),Z3827,Z5470⟩⟩,⟨⟨⟨Z354,(R Z5813 u127 127),Z354,Z354⟩,⟨(R u96 Z1656 96),(R (R (R Z6974 u70 70) u85 85) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2933 113),Z4927⟩,⟨⟨(R Z695 u13 13),(R Z6096 u70 70),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u112 Z2071 112),(R Z7272 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3264,Z5021⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z6458 u85 85),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2274 112),(R Z7670 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3531,Z5319⟩,⟨⟨(R u96 Z1445 96),(R (R Z6725 u70 70) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2484 112),Z3875,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5597 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1532 32),(R (R Z6795 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u50 Z2643 50),Z4774⟩,⟨⟨Z501,(R Z5871 u127 127),Z501,Z501⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z7096 u25 25) u71 71) u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R Z2998 u114 114),Z4947⟩,⟨⟨(R u50 Z902 50),Z6178,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7533 u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3333,Z5074⟩,⟨⟨(R u96 Z1229 96),(R (R Z6518 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2352 48),(R (R Z7716 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3660,Z5366⟩⟩,⟨⟨⟨Z164,(R Z5706 u127 127),Z164,Z164⟩,⟨(R u32 Z1577 32),Z6853,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u118 (R Z2785 u114 114) 118),Z4870⟩,⟨⟨(R u11 Z534 11),(R Z6000 u101 101),(R u11 Z534 11),(R u11 Z534 11)⟩,⟨Z1924,(R (R Z7139 u71 71) u116 116),Z1924,Z1924⟩,Z3075,Z4973⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6224,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2185,(R (R Z7606 u101 101) u116 116),Z2185,Z2185⟩,Z3397,(R Z5156 u127 127)⟩,⟨⟨Z1350,(R (R Z6608 u101 101) u116 116),Z1350,Z1350⟩,⟨Z2401,Z7827,Z2401,Z2401⟩,Z3733,Z5403⟩⟩,⟨⟨⟨Z267,(R Z5767 u127 127),Z267,Z267⟩,⟨(R u96 Z1644 96),(R Z6910 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2839 u127 127),Z4913⟩,⟨⟨(R u77 (R u69 Z652 69) 77),(R (R Z6054 u70 70) u85 85),(R u77 (R u69 Z652 69) 77),(R u77 (R u69 Z652 69) 77)⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R Z7230 u85 85) u101 101),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,Z3156,Z5000⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6420 u101 101),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2237 u75 75),(R (R (R Z7642 u25 25) u85 85) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3498,Z5213⟩,⟨⟨(R (R Z1410 u75 75) u89 89),Z6692,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u112 Z2472 112),Z3831,Z5518⟩⟩,⟨⟨⟨Z378,(R Z5827 u127 127),Z378,Z378⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R (R (R Z6984 u25 25) u70 70) u89 89) u101 101),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u50 Z2957 50),Z4931⟩,⟨⟨(R u11 Z741 11),(R Z6114 u71 71),(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z2079,Z7492,Z2079,Z2079⟩,(R u48 (R u32 Z3284 32) 48),Z5033⟩,⟨⟨Z1161,(R Z6466 u85 85),Z1161,Z1161⟩,⟨(R u112 Z2281 112),(R (R (R Z7697 u25 25) u89 89) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3589,Z5337⟩,⟨⟨(R u96 Z1452 96),(R Z6731 u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2512 113),Z3881,(R Z5558 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19055 ok19055)
