import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s18761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11140382753) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 11409850410) (lf 131403384938639) (lf 131403384938639)) (lf 6241869909) (lf 3440993)) (node (node (lf 5033287691) (lf 82472767504396) (lf 5033287691) (lf 5033287691)) (node (lf 1056817) (lf 9224480015829785559082) (lf 1056817) (lf 1056817)) (lf 139104396091565) (lf 6346391609265000529936)) (node (node (lf 46732801155093) (lf 1098989369282871310) (lf 46732801155093) (lf 46732801155093)) (lf 61028331806735) (lf 139105067032763) (lf 7822131141761518780444)) (node (node (lf 122606218043535) (lf 129753379160086) (lf 122606218043535) (lf 122606218043535)) (lf 1098999269854716114) (lf 3162395) (lf 7527109346167288709164))) (node (node (node (lf 172037) (lf 7305541231908302716936) (lf 172037) (lf 172037)) (node (lf 12148056213) (lf 1071967772995338314) (lf 12148056213) (lf 12148056213)) (lf 6376054863) (lf 3309943)) (node (node (lf 80999653353768227677749252) (lf 129753379078156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1630279) (lf 16510779510) (lf 1630279) (lf 1630279)) (lf 9372026984762366017742) (lf 7822320286348798918672)) (node (node (lf 47830836387863) (lf 9224047658170929299476) (lf 47830836387863) (lf 47830836387863)) (lf 122609439694991) (lf 139105000063196) (lf 7379472335485979164702)) (node (node (lf 1324087980348203014) (lf 1098989369819742230) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 135804653068499) (lf 3195179) (lf 7527109350565335220276))) (node (node (node (lf 10134610055) (lf 1098960781577469960) (lf 10134610055) (lf 10134610055)) (node (lf 3825639465) (lf 16376496292) (lf 3825639465) (lf 3825639465)) (lf 663585) (lf 3473791)) (node (node (lf 81605370651179753903570950) (lf 16375709708) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4899528713) (lf 136905641074869) (lf 7822176175558769311768)) (node (node (lf 1253401) (lf 945846091634065428) (lf 1253401) (lf 1253401)) (lf 14027448525) (lf 3195139) (lf 9372026940224896368670)) (node (node (lf 1342097980676988938) (lf 135250937036826) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 5973385241) (lf 3473729) (lf 9371900865823608832078))) (node (node (node (lf 92919001391241) (lf 1098987169856929800) (lf 92919001391241) (lf 92919001391241)) (node (lf 1532087) (lf 135251071254566) (lf 1532087) (lf 1532087)) (lf 16577781959) (lf 954870333990141982)) (node (node (lf 79724190736521) (lf 1107963581577773070) (lf 79724190736521) (lf 79724190736521)) (lf 8634058124478226456770) (lf 1117028512710705334) (lf 7600959361861928157208)) (node (node (lf 50031738740763) (lf 16375775252) (lf 50031738740763) (lf 50031738740763)) (lf 1522266157846519826) (lf 3244303) (lf 7896125290236420390952)) (node (node (lf 95119165653132) (lf 1998874) (lf 95119165653132) (lf 95119165653132)) (lf 67626072694859) (lf 3244363) (lf 891794094777704468)))) (node (node (node (node (lf 155655) (lf 909835981346619425) (lf 155655) (lf 155655)) (node (lf 7583703087) (lf 1125993376337838122) (lf 7583703087) (lf 7583703087)) (lf 6241820701) (lf 3211631)) (node (node (lf 9597722763) (lf 765688905285713932) (lf 9597722763) (lf 9597722763)) (node (lf 1728707) (lf 134156257902662) (lf 1728707) (lf 1728707)) (lf 1135037413930401964) (lf 7379409277394614468624)) (node (node (lf 83418980732527781374738436) (lf 1108019658282156046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 61028197556239) (lf 1144052860663316666) (lf 9371657643955939688476)) (node (node (lf 270361) (lf 1125990076863430678) (lf 270361) (lf 270361)) (lf 1098999269854716052) (lf 3293467) (lf 7600959372857044434988))) (node (node (node (lf 2617319431) (lf 639585915622244360) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508503) (lf 14094205010) (lf 65424767508503) (lf 65424767508503)) (lf 14967070927) (lf 3187075)) (node (node (lf 112710479093899) (lf 1125990076192342028) (lf 112710479093899) (lf 112710479093899)) (node (lf 1468216364308684806) (lf 9224480053213180903534) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 9372022478413690945710) (lf 7379400274593406222360)) (node (node (lf 84022336846697872777953286) (lf 891794094777647124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 131405532684431) (lf 14093889002893577404510) (lf 7379481342685233922078)) (node (node (lf 1035923583082487942) (lf 137449020801046) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 135804116164759) (lf 3326251) (lf 7822320306140008218676))) (node (node (node (lf 13355901063) (lf 747687707224096776) (lf 13355901063) (lf 13355901063)) (node (lf 67623924883483) (lf 1108016361223667822) (lf 67623924883483) (lf 67623924883483)) (lf 1827025) (lf 918841536031588368)) (node (node (lf 113809185431691) (lf 738671712278839310) (lf 113809185431691) (lf 113809185431691)) (lf 118761216090310) (lf 136355885252788) (lf 7822194189957278826520)) (node (node (lf 84122774184073) (lf 1125990076729212948) (lf 84122774184073) (lf 84122774184073)) (lf 14027432137) (lf 3285391) (lf 7379481348182792060968)) (node (node (lf 1053944579064430763) (lf 134151558971418) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16711885015) (lf 3178821) (lf 675616912134291468))) (node (node (node (lf 756688309946753158) (lf 639588114645499916) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1499311) (lf 9076689890457726533674) (lf 1499311) (lf 1499311)) (lf 16040960235) (lf 900827139937992756)) (node (node (lf 114358941237388) (lf 891802895702867982) (lf 114358941237388) (lf 114358941237388)) (lf 1679437) (lf 136905708437720) (lf 7896125281440327368728)) (node (node (lf 85232590957988797898440714) (lf 891795194289274902) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 119860996235458) (lf 3490065) (lf 7896161319033439420456)) (node (node (lf 25841409253391) (lf 1126035154961088538) (lf 25841409253391) (lf 25841409253391)) (lf 121510733439179) (lf 3440975) (lf 909809593067249686)))) (node (node (node (node (lf 1597575) (lf 1126010965704917025) (lf 1597575) (lf 1597575)) (node (lf 12483739828) (lf 129755660976198) (lf 12483739828) (lf 12483739828)) (lf 16980353243) (lf 3309935)) (node (node (lf 13624270987) (lf 134149814042636) (lf 13624270987) (lf 13624270987)) (node (lf 696393) (lf 9076743951245441122378) (lf 696393) (lf 696393)) (lf 69826438094895) (lf 8043492064049366286352)) (node (node (lf 117108525703317) (lf 6272568606372032331796) (lf 117108525703317) (lf 117108525703317)) (lf 114912858300615) (lf 14020102025499227422780) (lf 7379508363183486566428)) (node (node (lf 11544101029) (lf 9224119716864478986262) (lf 11544101029) (lf 11544101029)) (lf 65426781003799) (lf 3227943) (lf 9371864818334892130348))) (node (node (node (lf 4764852231) (lf 1062927586511929352) (lf 4764852231) (lf 4764852231)) (node (lf 2023607) (lf 1108000968060878930) (lf 2023607) (lf 2023607)) (lf 17114587351) (lf 3309947)) (node (node (lf 774704907479523466) (lf 93467883945996) (lf 774704907479523466) (lf 774704907479523466)) (lf 127008023060679) (lf 13577380161132323012656) (lf 7526983234382605828120)) (node (node (lf 84023517546408279848181766) (lf 1071938082556821524) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 8781650092566125297806) (lf 140204310388959) (lf 9371729702649489375262)) (node (node (lf 10920724719606218145800) (lf 91270471270426) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9076798002144061571222) (lf 3391797) (lf 7822347327737772490804))) (node (node (node (lf 22541666230281) (lf 11006967816) (lf 22541666230281) (lf 22541666230281)) (node (lf 16845856939) (lf 1126035157779693686) (lf 16845856939) (lf 16845856939)) (lf 122060556402896) (lf 954870333587488792)) (node (node (lf 7600842263877932630150) (lf 6272568603073497448462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 118761216090248) (lf 1684415537855774774) (lf 9371729699350954491928)) (node (node (lf 118757524684948) (lf 7748398204264028389396) (lf 118757524684948) (lf 118757524684948)) (lf 14027399313) (lf 3350935) (lf 7527082322370501181480)) (node (node (lf 1417261) (lf 134151827439642) (lf 1417261) (lf 1417261)) (lf 14564368537) (lf 3293511) (lf 9395511308))) (node (node (node (lf 900812294652559497) (lf 5534689831825006821388) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 2089135) (lf 130853293113386) (lf 2089135) (lf 2089135)) (lf 16846282987) (lf 954875284275494988)) (node (node (lf 1812111379) (lf 129753379094542) (lf 1812111379) (lf 1812111379)) (lf 130306960629963) (lf 2056315) (lf 9371900836136794882072)) (node (node (lf 121506572181645) (lf 1071939182068449302) (lf 121506572181645) (lf 121506572181645)) (lf 6241820755) (lf 3227927) (lf 7379481350381815316524)) (node (node (lf 11745452199) (lf 11141414950) (lf 11745452199) (lf 11745452199)) (lf 138003676356819) (lf 3195219) (lf 270362)))) (node (node (node (node (lf 1409359877) (lf 137455329034273) (lf 1409359877) (lf 1409359877)) (node (lf 1523894) (lf 1126008769500627014) (lf 1523894) (lf 1523894)) (lf 14832803997) (lf 3482023)) (node (node (lf 15944059559941) (lf 891802895568650252) (lf 15944059559941) (lf 15944059559941)) (node (lf 5704884229) (lf 16376283218) (lf 5704884229) (lf 5704884229)) (lf 140203907735783) (lf 7379472327789397770256)) (node (node (lf 116558702772373) (lf 1062931985363812372) (lf 116558702772373) (lf 116558702772373)) (lf 114912858267791) (lf 139105067180253) (lf 7600896313666168111132)) (node (node (lf 30239724216359) (lf 1062942980614471702) (lf 30239724216359) (lf 30239724216359)) (lf 135804250415315) (lf 3424553) (lf 7527082325669036064814))) (node (node (node (lf 9597689991) (lf 81372987424776) (lf 9597689991) (lf 9597689991)) (node (lf 12282290327) (lf 1999012) (lf 12282290327) (lf 12282290327)) (lf 778273) (lf 3359103)) (node (node (lf 1171471) (lf 8781541968785162420236) (lf 1171471) (lf 1171471)) (lf 8486430125394151096454) (lf 16175186128) (lf 9297870665461944008728)) (node (node (lf 963857191877664902) (lf 747687708029403156) (lf 963857191877664902) (lf 963857191877664902)) (lf 5436465229) (lf 1056893) (lf 7822257243650597011486)) (node (node (lf 11342758024) (lf 1343514) (lf 11342758024) (lf 11342758024)) (lf 1777753) (lf 3350935) (lf 7822338331533634011208))) (node (node (node (lf 84122371432583) (lf 1125990075923906568) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094074925) (lf 111061815083046) (lf 4094074925) (lf 4094074925)) (lf 15705358530) (lf 878297595452440606)) (node (node (lf 1187857) (lf 9076473702282449567758) (lf 1187857) (lf 1187857)) (lf 1486237360156401674) (lf 140204310192311) (lf 7379517368183718068248)) (node (node (lf 32437539397651) (lf 1098987170662236180) (lf 32437539397651) (lf 32437539397651)) (lf 50033618231379) (lf 3211529) (lf 7600959370658021179432)) (node (node (lf 95119232770189) (lf 134153706717210) (lf 95119232770189) (lf 95119232770189)) (lf 9150562459341049888920) (lf 3490121) (lf 90169483206670))) (node (node (node (lf 2885787659) (lf 7748299120674179547148) (lf 2885787659) (lf 2885787659)) (node (lf 466993) (lf 134156257673258) (lf 466993) (lf 466993)) (lf 16846250155) (lf 7379382255796850196496)) (node (node (lf 5570256915) (lf 1125990076326559758) (lf 5570256915) (lf 5570256915)) (lf 130306960629901) (lf 69827243499579) (lf 6862900449926877265948)) (node (node (lf 14765236364) (lf 891802896239738902) (lf 14765236364) (lf 14765236364)) (lf 134705007206611) (lf 3408153) (lf 9371729710346070769708)) (node (node (lf 16040452267) (lf 1125991177314582566) (lf 16040452267) (lf 16040452267)) (lf 1126021967399051466) (lf 3342675) (lf 1343521))))) (node (node (node (node (node (lf 90117) (lf 11141128230) (lf 90117) (lf 90117)) (node (lf 1071952929991475342) (lf 1071950180809293866) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6241869901) (lf 3473761)) (node (node (lf 2885902347) (lf 8781325796003048243212) (lf 2885902347) (lf 2885902347)) (node (lf 11806492700915523780640) (lf 1098989373040967750) (lf 11806492700915523780640) (lf 11806492700915523780640)) (lf 1135039063399416012) (lf 6420178585559972954128)) (node (node (lf 46731190509573) (lf 16375726094) (lf 46731190509573) (lf 46731190509573)) (lf 61028197556295) (lf 140204578791643) (lf 7895918118056491204636)) (node (node (lf 122056462221454) (lf 1071946881334886422) (lf 122056462221454) (lf 122056462221454)) (lf 990910679573217428) (lf 3195163) (lf 7600896322462261133356))) (node (node (node (lf 1105927) (lf 76974940848136) (lf 1105927) (lf 1105927)) (node (lf 16443154597) (lf 134153975922762) (lf 16443154597) (lf 16443154597)) (lf 8523604055) (lf 3424633)) (node (node (lf 86321394720907) (lf 1071946880663797772) (lf 86321394720907) (lf 86321394720907)) (node (lf 47834058006599) (lf 16779214970) (lf 47834058006599) (lf 47834058006599)) (lf 9372026984762366017710) (lf 9371846788543219826704)) (node (node (lf 30238650327059) (lf 90169885802516) (lf 30238650327059) (lf 30238650327059)) (lf 131405532717199) (lf 139104597410012) (lf 7527046288075924013086)) (node (node (lf 127005875314855) (lf 115458787917846) (lf 127005875314855) (lf 127005875314855)) (lf 122609976631447) (lf 3244331) (lf 7822257255745224917044))) (node (node (node (lf 11208351879) (lf 9076473698983914684424) (lf 11208351879) (lf 11208351879)) (node (lf 3825639449) (lf 135255769251958) (lf 3825639449) (lf 3825639449)) (lf 106390194915959185433296928) (lf 3539327)) (node (node (lf 81605370723237347941498886) (lf 1099009160358248460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12101460473106039095304) (lf 139104664330421) (lf 6420241640352802766872)) (node (node (lf 13745439023113) (lf 11007066132) (lf 13745439023113) (lf 13745439023113)) (lf 14027448521) (lf 3219847) (lf 7379472340983537303592)) (node (node (lf 1342104577746755594) (lf 137449960325146) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 5973286937) (lf 3506497) (lf 9371909873022863589454))) (node (node (node (lf 110511187435657) (lf 130851011411976) (lf 110511187435657) (lf 110511187435657)) (node (lf 1532079) (lf 137450094542886) (lf 1532079) (lf 1532079)) (lf 16577781927) (lf 900827139132686376)) (node (node (lf 114908697059465) (lf 1125977980355690510) (lf 114908697059465) (lf 114908697059465)) (lf 8634004080183119200394) (lf 1144050110474928310) (lf 7822320290746845429784)) (node (node (lf 50031738707987) (lf 134156257493012) (lf 50031738707987) (lf 50031738707987)) (lf 120410953392339) (lf 3293455) (lf 8043699242826365239336)) (node (node (lf 129753983303820) (lf 134156391399450) (lf 129753983303820) (lf 129753983303820)) (lf 50033349713947) (lf 3260747) (lf 9932382228)))) (node (node (node (node (lf 155659) (lf 13288128545) (lf 155659) (lf 155659)) (node (lf 3288703017) (lf 909835987386449990) (lf 3288703017) (lf 3288703017)) (lf 6241755165) (lf 3244399)) (node (node (lf 11476770955) (lf 891789696731136012) (lf 11476770955) (lf 11476770955)) (node (lf 5704884297) (lf 1099009164250562630) (lf 5704884297) (lf 5704884297)) (lf 1957999) (lf 7526983229984559317008)) (node (node (lf 83418980840614172431630340) (lf 1126034056791670798) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 61028197523471) (lf 1135045110511911098) (lf 7527046286976412385308)) (node (node (lf 270353) (lf 91269531746326) (lf 270353) (lf 270353)) (lf 1761367) (lf 3326235) (lf 7822320301741961707564))) (node (node (node (lf 4764803079) (lf 738668413341253640) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 129756466282578) (lf 65424633159703) (lf 65424633159703)) (lf 17114587355) (lf 3219847)) (node (node (lf 95118293082253) (lf 7305676342096147333132) (lf 95118293082253) (lf 95118293082253)) (node (lf 1468220762355195910) (lf 1126035163148402806) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1974385) (lf 6346391613663047041048)) (node (node (lf 84023517438318590189256710) (lf 945837291111399444) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8781650092566125297862) (lf 14093889002893308969054) (lf 7527055295275178770462)) (node (node (lf 1035927981128999046) (lf 134156257509398) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 135804653068439) (lf 3391789) (lf 9371846808334429126708))) (node (node (node (lf 13356032135) (lf 891802895300214792) (lf 13356032135) (lf 13356032135)) (node (lf 1414197357230645290) (lf 1126030759733182574) (lf 1414197357230645290) (lf 1414197357230645290)) (lf 1810649) (lf 954870333050617872)) (node (node (lf 113809185431687) (lf 1062930885449515022) (lf 113809185431687) (lf 113809185431687)) (lf 972891882211819656) (lf 138554908508340) (lf 7379481339386699038744)) (node (node (lf 119307280507017) (lf 8781397857995132813332) (lf 119307280507017) (lf 119307280507017)) (lf 16174948557) (lf 3293443) (lf 7527055300772736909352)) (node (node (lf 1053937981860438154) (lf 1125991174495322138) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14564384921) (lf 3342661) (lf 76968028749836))) (node (node (node (lf 900803498022609030) (lf 738668413609689100) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1499295) (lf 111062083518506) (lf 1499295) (lf 1499295)) (lf 16846266603) (lf 954870335466537012)) (node (node (lf 114358941237384) (lf 909817294212382734) (lf 114358941237384) (lf 114358941237384)) (lf 5167996941) (lf 16712122612) (lf 9371864807339775852568)) (node (node (lf 85232590957989897410068490) (lf 945838390623027222) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 119861130453186) (lf 3178773) (lf 8043735271623384268840)) (node (node (lf 61026049810471) (lf 891803996690890790) (lf 61026049810471) (lf 61026049810471)) (lf 138003542139091) (lf 3457359) (lf 11006124058)))) (node (node (node (node (lf 1597579) (lf 134154512121889) (lf 1597579) (lf 1597579)) (node (lf 12483739828) (lf 1071965573972082758) (lf 12483739828) (lf 12483739828)) (lf 14832853149) (lf 3342703)) (node (node (lf 13624500363) (lf 1125976880844062732) (lf 13624500363) (lf 13624500363)) (node (lf 5704851461) (lf 15839346762) (lf 5704851461) (lf 5704851461)) (lf 1648386740367253550) (lf 9150296708473952649232)) (node (node (lf 117110136316053) (lf 7305586274501646270484) (lf 117110136316053) (lf 117110136316053)) (lf 131405666967755) (lf 1711438235534327868) (lf 7527082315773431414812)) (node (node (lf 12080971941) (lf 7305676347593705472022) (lf 12080971941) (lf 12080971941)) (lf 65426780905495) (lf 3260711) (lf 7822347323339725979692))) (node (node (node (lf 2617434119) (lf 1098956383530893320) (lf 2617434119) (lf 2617434119)) (node (lf 12282290327) (lf 1126015366570393682) (lf 12282290327) (lf 12282290327)) (lf 14967038111) (lf 3342715)) (node (node (lf 918828891648401546) (lf 1098971776962347020) (lf 918828891648401546) (lf 918828891648401546)) (lf 127008023109831) (lf 1657395039200477232) (lf 7600770210677578252312)) (node (node (lf 84023517546408279781031942) (lf 134150350913556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8781650092566125265038) (lf 17114783983) (lf 7379535385880762466334)) (node (node (lf 1333096279248805896) (lf 108862657576986) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 9076770979996205891734) (lf 3424565) (lf 9371900851529957670964))) (node (node (node (lf 40134926016521) (lf 1071946880395362312) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124085) (lf 93469628776486) (lf 4094124085) (lf 4094124085)) (lf 1925351) (lf 878288799225069596)) (node (node (lf 7600842271574581174410) (lf 7305586271203111387150) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1663051) (lf 140204444672183) (lf 7379508360984463310872)) (node (node (lf 118757524684936) (lf 8781415872393642328084) (lf 118757524684936) (lf 118757524684936)) (lf 16174948497) (lf 3449251) (lf 7822230227550390878248)) (node (node (lf 26941055131661) (lf 1107978974740693018) (lf 26941055131661) (lf 26941055131661)) (lf 16711885001) (lf 3342663) (lf 1125976880844120076))) (node (node (node (lf 1138699) (lf 738671712144621580) (lf 1138699) (lf 1138699)) (node (lf 2089119) (lf 16375955498) (lf 2089119) (lf 2089119)) (lf 16040943819) (lf 981896882039767116)) (node (node (lf 5570207763) (lf 1071946880798015502) (lf 5570207763) (lf 5570207763)) (lf 121509793849485) (lf 69827377979483) (lf 6198817663272125448220)) (node (node (lf 10537304204) (lf 134150485131286) (lf 10537304204) (lf 10537304204)) (lf 5704933397) (lf 3277079) (lf 7527055302971760164908)) (node (node (lf 96218744414351) (lf 129753513492518) (lf 96218744414351) (lf 96218744414351)) (lf 138003676356811) (lf 3227987) (lf 91270471270433)))) (node (node (node (node (lf 73733) (lf 137455329091706) (lf 73733) (lf 73733)) (node (lf 1482805) (lf 945866983428735050) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 3211639)) (node (node (lf 42333143965709) (lf 909817294078165004) (lf 42333143965709) (lf 42333143965709)) (node (lf 630789) (lf 1099009165055869010) (lf 630789) (lf 630789)) (lf 132507192058063) (lf 9371729694952907980816)) (node (node (lf 116560313385109) (lf 8781325800401094754324) (lf 116560313385109) (lf 116560313385109)) (lf 122609439695047) (lf 139104664527069) (lf 7822257242551085383708)) (node (node (lf 10846928735012546469894) (lf 8781415873493153955862) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 119311441748119) (lf 3457321) (lf 7822230230848925761582))) (node (node (node (lf 10134560903) (lf 738672811387830280) (lf 10134560903) (lf 10134560903)) (node (lf 16577388711) (lf 16510124150) (lf 16577388711) (lf 16577388711)) (lf 761889) (lf 3383707)) (node (node (lf 43432789811215) (lf 1098987170125365260) (lf 43432789811215) (lf 43432789811215)) (lf 8486466154191170060422) (lf 16175169744) (lf 9371657641756916432920)) (node (node (lf 963870386419859607) (lf 765702106538917908) (lf 963870386419859607) (lf 963870386419859607)) (lf 5436465225) (lf 1056889) (lf 8043735266125826129950)) (node (node (lf 11342741640) (lf 15839035418) (lf 11342741640) (lf 11342741640)) (lf 5973401673) (lf 3375425) (lf 9371864833728054919240))) (node (node (node (lf 92918464454791) (lf 9224119709167897591816) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094074909) (lf 15839051814) (lf 4094074909) (lf 4094074909)) (lf 16577847527) (lf 878304192522305566)) (node (node (lf 9346855575561) (lf 90169483149326) (lf 9346855575561) (lf 9346855575561)) (lf 1486237360290619402) (lf 1144050661371723990) (lf 7527091320773662916632)) (node (node (lf 50029725442067) (lf 1098989369685524500) (lf 50029725442067) (lf 50029725442067)) (lf 1522266157846528083) (lf 3195149) (lf 7822320299542938452008)) (node (node (lf 130303739125925) (lf 13556596762) (lf 130303739125925) (lf 130303739125925)) (lf 1794139) (lf 3539273) (lf 891790796242821134))) (node (node (node (lf 5033271307) (lf 1098959682334261260) (lf 5033271307) (lf 5033271307)) (node (lf 466977) (lf 1108015262114693162) (lf 466977) (lf 466977)) (lf 15772246187) (lf 7822104113566684741648)) (node (node (lf 1220629) (lf 91268994875406) (lf 1220629) (lf 1220629)) (lf 1062970472298815690) (lf 1702428837122097210) (lf 7379409283991684235292)) (node (node (lf 120956816359564) (lf 909817294749253654) (lf 120956816359564) (lf 120956816359564)) (lf 121510330785941) (lf 3424537) (lf 7379508371979579588652)) (node (node (lf 131403384971407) (lf 891806195714146346) (lf 131403384971407) (lf 131403384971407)) (lf 1126020867820241098) (lf 3359063) (lf 137449960325153))))) (node (node (node (node (node (lf 155653) (lf 1071947978161569825) (lf 155653) (lf 155653)) (node (lf 3288719405) (lf 134151828439082) (lf 3288719405) (lf 3288719405)) (lf 6241820749) (lf 3514795)) (node (node (lf 5033385995) (lf 9076473701182937939980) (lf 5033385995) (lf 5033385995)) (node (lf 1630403) (lf 15839313990) (lf 1630403) (lf 1630403)) (lf 1135039063399415980) (lf 6641539514444890226704)) (node (node (lf 46732801187861) (lf 137448483930126) (lf 46732801187861) (lf 46732801187861)) (lf 43435743043599) (lf 1144052860663447770) (lf 8855148809891132719132)) (node (node (lf 270367) (lf 134151425671190) (lf 270367) (lf 270367)) (lf 1098997070630109332) (lf 3244315) (lf 7822257251347178405932))) (node (node (node (lf 1006706695) (lf 8781280757807751200776) (lf 1006706695) (lf 1006706695)) (node (lf 16443154581) (lf 1107996570014367818) (lf 16443154581) (lf 16443154581)) (lf 8523604047) (lf 3449251)) (node (node (lf 95117487743115) (lf 134151425589260) (lf 95117487743115) (lf 95117487743115)) (node (lf 43435608825863) (lf 1108019664724607086) (lf 43435608825863) (lf 43435608825863)) (lf 9372026984762365821102) (lf 9372080975723843518480)) (node (node (lf 47830836371475) (lf 747678904554307604) (lf 47830836371475) (lf 47830836371475)) (lf 131406606491847) (lf 2089087) (lf 7600833264370896437278)) (node (node (lf 819750800968704134) (lf 130851950936086) (lf 819750800968704134) (lf 819750800968704134)) (lf 135804116164807) (lf 3260715) (lf 7527172400960118521908))) (node (node (node (lf 13355835527) (lf 90169080496136) (lf 13355835527) (lf 13355835527)) (node (lf 3825541145) (lf 137454792507514) (lf 3825541145) (lf 3825541145)) (lf 1827037) (lf 878288798419763216)) (node (node (lf 81605370723245044522893318) (lf 1126034056657453068) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 114912455614601) (lf 138555110105300) (lf 7379472332187444281368)) (node (node (lf 84628054252200188107210772) (lf 1071946881200668692) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16174948559) (lf 3227907) (lf 7527046293573482151976)) (node (node (lf 1342104577880973322) (lf 765703198936973338) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 14564384981) (lf 3522881) (lf 9371909876321398472788))) (node (node (node (lf 110512261177481) (lf 16375676936) (lf 110512261177481) (lf 110512261177481)) (node (lf 1532063) (lf 9224443984833743274022) (lf 1532063) (lf 1532063)) (lf 15503777959) (lf 918841537642201128)) (node (node (lf 114908697043081) (lf 747687707626749966) (lf 114908697043081) (lf 114908697043081)) (lf 8634058123378647646346) (lf 13872528070710259286072) (lf 9371846792941266337816)) (node (node (lf 85231410240267290920763402) (lf 90170020020246) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 981902380739748034) (lf 3440913) (lf 9371864816135868874792)) (node (node (lf 129753983254668) (lf 1108016358136594458) (lf 129753983254668) (lf 129753983254668)) (lf 67626072694811) (lf 3293515) (lf 134150350970900)))) (node (node (node (node (lf 1161938600137375748) (lf 1071965570347876385) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7583703081) (lf 945864784405479494) (lf 7583703081) (lf 7583703081)) (lf 14832853205) (lf 3260783)) (node (node (lf 13624254603) (lf 945832893064888332) (lf 13624254603) (lf 13624254603)) (node (lf 630857) (lf 1126034060549767238) (lf 630857) (lf 630857)) (lf 69826572574767) (lf 7822131135164449013776)) (node (node (lf 83418980840616371454885892) (lf 675621309711040532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 100949364644900102929465414) (lf 1144052309766652090) (lf 7822194192156302082076)) (node (node (lf 99517413531813) (lf 1062940781591183382) (lf 99517413531813) (lf 99517413531813)) (lf 65426781003847) (lf 3391773) (lf 9371846803936382615596))) (node (node (node (lf 1543626759) (lf 6124958618387998687240) (lf 1543626759) (lf 1543626759)) (node (lf 1499303) (lf 1071972171041849426) (lf 1499303) (lf 1499303)) (lf 14967070879) (lf 3244411)) (node (node (lf 112710479126669) (lf 7453250294686092181516) (lf 112710479126669) (lf 112710479126669)) (lf 1468220762757849094) (lf 1657395039200723024) (lf 6420178589958019465240)) (node (node (lf 84023517546408279848181778) (lf 9932324884) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (lf 8191291231262545068174) (lf 140204578889967) (lf 7600842271570151194654)) (node (node (lf 1035927981531652230) (lf 1099009161029337110) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 135804116066455) (lf 3440941) (lf 7822338320538517733428))) (node (node (node (lf 7305658333200028598407) (lf 909817293809729544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532075) (lf 135256306122870) (lf 1532075) (lf 1532075)) (lf 1810641) (lf 878288798956634136)) (node (node (lf 113811198713999) (lf 738672811790483470) (lf 113811198713999) (lf 113811198713999)) (lf 114362699792520) (lf 2023543) (lf 7527055291976643887128)) (node (node (lf 84122707067016) (lf 9224119715764967358484) (lf 84122707067016) (lf 84122707067016)) (lf 14027432081) (lf 3318163) (lf 7822203205952626606120)) (node (node (lf 1053944578930204810) (lf 891806189405683738) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14564368585) (lf 3211591) (lf 747674506507853836))) (node (node (node (lf 900812294115631238) (lf 6272532573176966791180) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 2089143) (lf 1098993769208496170) (lf 2089143) (lf 2089143)) (lf 15906726091) (lf 954873085252239432)) (node (node (lf 114358941221000) (lf 945846091231412238) (lf 114358941221000) (lf 114358941221000)) (lf 130306155323595) (lf 16712122584) (lf 7822347312344609701912)) (node (node (lf 15944730714125) (lf 10066542614) (lf 15944730714125) (lf 15944730714125)) (lf 1744981) (lf 3277077) (lf 9371900844932887904296)) (node (node (lf 61026049810447) (lf 909818395200405542) (lf 61026049810447) (lf 61026049810447)) (lf 138003542139083) (lf 3490127) (lf 108856349040666)))) (node (node (node (node (lf 13020250246) (lf 15972810785) (lf 13020250246) (lf 13020250246)) (node (lf 1491124) (lf 134153707487302) (lf 1491124) (lf 1491124)) (lf 14832804045) (lf 3441009)) (node (node (lf 909820592747806859) (lf 747687707492532236) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 598021) (lf 16376217674) (lf 598021) (lf 598021)) (lf 1648379043718479918) (lf 9297870661063897497616)) (node (node (lf 117110136348821) (lf 7748308132271480815636) (lf 117110136348821) (lf 117110136348821)) (lf 114912858300559) (lf 139105067245805) (lf 7822230220953321111580)) (node (node (lf 12081004709) (lf 7748398205363540017174) (lf 12081004709) (lf 12081004709)) (lf 103367511432038939215052822) (lf 3309863) (lf 9371900847131911159852))) (node (node (node (lf 4764917767) (lf 738671711876186120) (lf 4764917767) (lf 4764917767)) (node (lf 16577388711) (lf 1933476) (lf 16577388711) (lf 16577388711)) (lf 17114587343) (lf 3416479)) (node (node (lf 918828892453707914) (lf 9224137725765430362124) (lf 918828892453707914) (lf 918828892453707914)) (lf 8486466157489772093634) (lf 132507192107217) (lf 8043492068447412797464)) (node (node (lf 118209782161559) (lf 1107966880112656404) (lf 118209782161559) (lf 118209782161559)) (lf 8781650092016033906830) (lf 1148555360443678942) (lf 7527109338470707314718)) (node (node (lf 92919941079177) (lf 111061680865306) (lf 92919941079177) (lf 92919941079177)) (lf 9076798002144061472918) (lf 3391803) (lf 9371900852629469298742))) (node (node (node (lf 40134926082057) (lf 134151425556488) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094124077) (lf 9224137740059081523238) (lf 4094124077) (lf 4094124077)) (lf 1892547) (lf 954870333855924252)) (node (node (lf 7600842271574581174406) (lf 82472901722126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 50033081294923) (lf 136905775440055) (lf 7527082313574408159256)) (node (node (lf 118757524668552) (lf 1098971777499217940) (lf 118757524668552) (lf 118757524668552)) (lf 8855378520966094717072) (lf 3482023) (lf 7527091329569755938856)) (node (node (lf 1351112876781576234) (lf 1125993373518610458) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 14564270233) (lf 3424585) (lf 675618011645919246))) (node (node (node (lf 1006739467) (lf 6272559594774731063308) (lf 1006739467) (lf 1006739467)) (node (lf 1144016572148727966) (lf 135251339690026) (lf 1144016572148727966) (lf 1144016572148727966)) (lf 16040943787) (lf 981901280086278228)) (node (node (lf 1812127763) (lf 134151425605646) (lf 1812127763) (lf 1812127763)) (lf 130305886871693) (lf 69827377979451) (lf 6346391615862070296604)) (node (node (lf 120956816359564) (lf 747687708163620886) (lf 120956816359564) (lf 120956816359564)) (lf 134704738771155) (lf 3293463) (lf 7600842279266732589100)) (node (node (lf 131403384971431) (lf 134151560003622) (lf 131403384971431) (lf 131403384971431)) (lf 138003407855819) (lf 3277139) (lf 111061680865313)))) (node (node (node (node (lf 1409392645) (lf 5460866824533992112136) (lf 1409392645) (lf 1409392645)) (node (lf 1387141674337476628) (lf 13557334090) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832738461) (lf 3252619)) (node (node (lf 42334217707533) (lf 945846091097194508) (lf 42334217707533) (lf 42334217707533)) (node (lf 696325) (lf 1999084) (lf 696325) (lf 696325)) (lf 132507192058031) (lf 9297996761853464100880)) (node (node (lf 116560313417877) (lf 1098960782382776340) (lf 116560313417877) (lf 116560313417877)) (lf 113813078204559) (lf 139105000128748) (lf 7822320292945868685340)) (node (node (lf 1324083581899038726) (lf 1098971777633435670) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 119311441649815) (lf 3506473) (lf 9371873826633658515502))) (node (node (node (lf 11208302727) (lf 6124994647185017716744) (lf 11208302727) (lf 11208302727)) (node (lf 135801968320663) (lf 16778559610) (lf 135801968320663) (lf 135801968320663)) (lf 1056857) (lf 3408255)) (node (node (lf 43433863553039) (lf 1098989369148653580) (lf 43433863553039) (lf 43433863553039)) (lf 8486466157489704943750) (lf 139104933028053) (lf 7379454317788934766616)) (node (node (lf 963870386017198214) (lf 891802896105521172) (lf 963870386017198214) (lf 963870386017198214)) (lf 5436448841) (lf 1056881) (lf 8043744273325080887326)) (node (node (lf 1400875) (lf 130852890460186) (lf 1400875) (lf 1400875)) (lf 5973401625) (lf 3408193) (lf 9371873840927309676616))) (node (node (node (lf 92919001325703) (lf 1098971776693911560) (lf 92919001325703) (lf 92919001325703)) (node (lf 8389107765) (lf 130853024677926) (lf 8389107765) (lf 8389107765)) (lf 16040911047) (lf 900827138461597726)) (node (node (lf 82209907429036952849072140) (lf 765690004797341710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 120410416455883) (lf 1144050661371723958) (lf 7822239225953552613400)) (node (node (lf 32437673615379) (lf 1098993767732101140) (lf 32437673615379) (lf 32437673615379)) (lf 1522263958689046546) (lf 3260685) (lf 9371846801737359360040)) (node (node (lf 130303739125901) (lf 134154512121882) (lf 130303739125901) (lf 130303739125901)) (lf 51133398278219) (lf 3162443) (lf 9529729038))) (node (node (node (lf 1812062219) (lf 9224038646573628030988) (lf 1812062219) (lf 1812062219)) (node (lf 1056825) (lf 9076870034442821681194) (lf 1056825) (lf 1056825)) (lf 139104396091627) (lf 5829873768000938803216)) (node (node (lf 29139004497941) (lf 1098987170259582990) (lf 29139004497941) (lf 29139004497941)) (lf 990906280989769868) (lf 1702429936633724986) (lf 7526983236581629083676)) (node (node (lf 1302559) (lf 945846091768283158) (lf 1302559) (lf 1302559)) (lf 134704470319253) (lf 3490073) (lf 7527082324569524437036)) (node (node (lf 11745419407) (lf 909820594223661098) (lf 11745419407) (lf 11745419407)) (lf 1126021967331868874) (lf 3318163) (lf 891803990382395425))))) (node (node (node (node (node (lf 90119) (lf 11408850977) (lf 90119) (lf 90119)) (node (lf 3288719401) (lf 1107978977828323370) (lf 3288719401) (lf 3288719401)) (lf 8389369941) (lf 3539297)) (node (node (lf 5033517067) (lf 90169348931596) (lf 5033517067) (lf 5033517067)) (node (lf 1663171) (lf 16376184902) (lf 1663171) (lf 1663171)) (lf 1080994218401956012) (lf 6862900443329807499280)) (node (node (lf 83417800140907063963435012) (lf 1099009160492466190) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 52232104534031) (lf 1144052860663447738) (lf 9150296715071022415900)) (node (node (lf 270365) (lf 1107975678353915926) (lf 270365) (lf 270365)) (lf 1098999269653364884) (lf 3277083) (lf 7527172396562072010796))) (node (node (node (lf 1543577607) (lf 5534662808028219293704) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 1126010968523882570) (lf 1499191) (lf 1499191)) (lf 14967070935) (lf 3473785)) (node (node (lf 95118293049483) (lf 1107975677682827276) (lf 95118293049483) (lf 95118293049483)) (node (lf 47833655336967) (lf 1126034063234121838) (lf 47833655336967) (lf 47833655336967)) (lf 9372026984762097385646) (lf 5829873772398985314328)) (node (node (lf 47830836371463) (lf 765693303332225044) (lf 47830836371463) (lf 47830836371463)) (lf 122609439662223) (lf 69827243729007) (lf 7822194193255813709854)) (node (node (lf 1035927981531660455) (lf 16375791638) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 118211661586583) (lf 3309867) (lf 7600959377255090946100))) (node (node (node (lf 11208417415) (lf 9127018504) (lf 11208417415) (lf 11208417415)) (node (lf 1531963) (lf 134156391841902) (lf 1531963) (lf 1531963)) (lf 1827033) (lf 900827137522073616)) (node (node (lf 96216999387275) (lf 666610811921399822) (lf 96216999387275) (lf 96216999387275)) (lf 119310502125705) (lf 138555110105268) (lf 7527046284777389129752)) (node (node (lf 84628054252200188107194376) (lf 1107975678219698196) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 14027448465) (lf 3260675) (lf 7822194198753371848744)) (node (node (lf 96218878664843) (lf 11140382746) (lf 96218878664843) (lf 96218878664843)) (lf 14564384969) (lf 3547567) (lf 9372026973210245202010))) (node (node (node (lf 110512261243017) (lf 1099009160089813000) (lf 110512261243017) (lf 110512261243017)) (node (lf 2089147) (lf 1098987172138631210) (lf 2089147) (lf 2089147)) (lf 1108016365720617126) (lf 954870334661230632)) (node (node (lf 79724123619464) (lf 765702106136264718) (lf 79724123619464) (lf 79724123619464)) (lf 8634058124478159274122) (lf 1693423836756377656) (lf 7600977376260437671960)) (node (node (lf 85232590831888008332066826) (lf 765694402843852822) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 117661972979906) (lf 3457297) (lf 7822347321140702724136)) (node (node (lf 1433647) (lf 135256305745946) (lf 1433647) (lf 1433647)) (lf 67626072629275) (lf 3342667) (lf 90170020077590)))) (node (node (node (node (lf 1138823) (lf 1071967769371164705) (lf 1138823) (lf 1138823)) (node (lf 12550856885) (lf 13288898630) (lf 12550856885) (lf 12550856885)) (lf 14832853197) (lf 3285391)) (node (node (lf 11476787339) (lf 9395453964) (lf 11476787339) (lf 11476787339)) (node (lf 5167980549) (lf 1062964974337015882) (lf 5167980549) (lf 5167980549)) (lf 62129856700463) (lf 7895918111459421437968)) (node (node (lf 99516339658901) (lf 738672812193136660) (lf 99516339658901) (lf 99516339658901)) (lf 100949364644900102929432590) (lf 2072701) (lf 7822203199355556839452)) (node (node (lf 98967590600869) (lf 8781397859094644441110) (lf 98967590600869) (lf 98967590600869)) (lf 47834326425623) (lf 3211559) (lf 7822338316140471222316))) (node (node (node (lf 2617368583) (lf 7305550239107557474312) (lf 2617368583) (lf 2617368583)) (node (lf 1499287) (lf 134154512793682) (lf 1499287) (lf 1499287)) (lf 14967038159) (lf 3277179)) (node (node (lf 112711552966797) (lf 7748398199865981878284) (lf 112711552966797) (lf 112711552966797)) (lf 118211393167559) (lf 13577380161132323012656) (lf 6862900447727854010392)) (node (node (lf 84023517546404981246148614) (lf 129752304402452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8781587041621250719886) (lf 17114816751) (lf 7822203200455068467230)) (node (node (lf 1384489) (lf 9224443976037650251798) (lf 1384489) (lf 1384489)) (lf 9076798002144061571270) (lf 3457325) (lf 9371864822732938641460))) (node (node (node (lf 1122313) (lf 945846090828759048) (lf 1122313) (lf 1122313)) (node (lf 2056379) (lf 137455329378426) (lf 2056379) (lf 2056379)) (lf 1777873) (lf 900827138058944536)) (node (node (lf 6420178585566483398790) (lf 6124994650483552600078) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 118760746303624) (lf 69826975031351) (lf 7822203197156533583896)) (node (node (lf 972861642219094152) (lf 7305676346494193844244) (lf 972861642219094152) (lf 972861642219094152)) (lf 16174948553) (lf 3326211) (lf 7379508369780556333096)) (node (node (lf 1053944579064422538) (lf 945849385739436058) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 16711885013) (lf 3227975) (lf 891789696731193356))) (node (node (node (lf 900812294652502150) (lf 1098956383799328780) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433759) (lf 9076743933653255077930) (lf 1433759) (lf 1433759)) (lf 15906726059) (lf 981894683016511560)) (node (node (lf 1543675923) (lf 11007016974) (lf 1543675923) (lf 1543675923)) (lf 114912724082829) (lf 16712106200) (lf 7896161310237346398232)) (node (node (lf 85837127663781805736230924) (lf 129752438620182) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5973385299) (lf 3211543) (lf 6641611587432091074604)) (node (node (lf 61026049777679) (lf 945847192219435046) (lf 61026049777679) (lf 61026049777679)) (lf 122610245066955) (lf 3539279) (lf 111055640731674)))) (node (node (node (node (lf 872488965) (lf 1126030756914511905) (lf 872488965) (lf 872488965)) (node (lf 1523892) (lf 1107994370991112262) (lf 1523892) (lf 1523892)) (lf 16980353237) (lf 3457393)) (node (node (lf 1155085) (lf 765702106002046988) (lf 1155085) (lf 1155085)) (node (lf 696397) (lf 1126034060818202698) (lf 696397) (lf 696397)) (lf 1648386740299874350) (lf 9371657637358869921808)) (node (node (lf 98966516727957) (lf 82473304375316) (lf 98966516727957) (lf 98966516727957)) (lf 131405666967751) (lf 139105067245789) (lf 7822239228152575868956)) (node (node (lf 1368103) (lf 93468555034646) (lf 1368103) (lf 1368103)) (lf 119311441748167) (lf 3326247) (lf 7379508373079091216430))) (node (node (node (lf 4765048839) (lf 7305577260705321746440) (lf 4765048839) (lf 4765048839)) (node (lf 16577388695) (lf 15973253230) (lf 16577388695) (lf 16577388695)) (lf 14966972575) (lf 3441021)) (node (node (lf 918828892453732493) (lf 108861046964236) (lf 918828892453732493) (lf 918828892453732493)) (lf 7896134315035445444742) (lf 132507124990160) (lf 8855148807692109463576)) (node (node (lf 819742003801809030) (lf 1125981278890573844) (lf 819742003801809030) (lf 819742003801809030)) (lf 1712209) (lf 1056895) (lf 7600896314765679738910)) (node (node (lf 11342758052) (lf 115459727441946) (lf 11342758052) (lf 11342758052)) (lf 9076798001593970114710) (lf 3473723) (lf 9371900854828492554298))) (node (node (node (lf 79791760605869319544422404) (lf 1107975677414391816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4094124061) (lf 108862791794726) (lf 4094124061) (lf 4094124061)) (lf 1925315) (lf 878296495940796446)) (node (node (lf 7600842271574514024582) (lf 1098960781980123150) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1486230763086635018) (lf 136905775308983) (lf 7822230218754297856024)) (node (node (lf 17044376608787) (lf 9224137730163476873236) (lf 17044376608787) (lf 17044376608787)) (lf 1728595) (lf 3547567) (lf 7527172394363048755240)) (node (node (lf 1351112876781576204) (lf 13288128538) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 16711884953) (lf 3457353) (lf 78067540377614))) (node (node (node (lf 1812045835) (lf 7305577262904345001996) (lf 1812045835) (lf 1812045835)) (node (lf 499745) (lf 1071986465095663658) (lf 499745) (lf 499745)) (lf 16846250187) (lf 5829855753602429288464)) (node (node (lf 5570224147) (lf 1107975677817045006) (lf 5570224147) (lf 5570224147)) (lf 130306155323533) (lf 68727731871803) (lf 6420178592157042720796)) (node (node (lf 14765236372) (lf 765702106673135638) (lf 14765236372) (lf 14765236372)) (lf 119311307530389) (lf 3326231) (lf 7822203208151649861676)) (node (node (lf 11745452175) (lf 1107976778805067814) (lf 11745452175) (lf 11745452175)) (lf 999920078253867210) (lf 3293523) (lf 115459727441953)))) (node (node (node (node (lf 106501) (lf 738667313829609480) (lf 106501) (lf 106501)) (node (lf 1387141674337476628) (lf 129755929411658) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16980353181) (lf 3277175)) (node (node (lf 42333143932933) (lf 11007000588) (lf 42333143932933) (lf 42333143932933)) (node (lf 1459212463857270788) (lf 16376512622) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 132507191861423) (lf 9371783738148436525072)) (node (node (lf 1237015) (lf 9076473705580984451092) (lf 1237015) (lf 1237015)) (lf 131406606491851) (lf 139105000128732) (lf 7527028273677414498334)) (node (node (lf 1324087979945549830) (lf 1098987170796453910) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 122609976631495) (lf 3522857) (lf 9371900848231422787630))) (node (node (node (lf 13355786375) (lf 7305586267904576503816) (lf 13355786375) (lf 13355786375)) (node (lf 3825655861) (lf 130857722740846) (lf 3825655861) (lf 3825655861)) (lf 729121) (lf 3441023)) (node (node (lf 81604190059559036492267526) (lf 15838838796) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1646665) (lf 139104933028021) (lf 7527028270378879615000)) (node (node (lf 963870386419851398) (lf 909817294615035924) (lf 963870386419851398) (lf 963870386419851398)) (lf 7583965257) (lf 3162371) (lf 9371927861033094037534)) (node (node (lf 32438747504683) (lf 16375906330) (lf 32438747504683) (lf 32438747504683)) (lf 5973385289) (lf 3440961) (lf 9371900862525073948744))) (node (node (node (lf 110511187370119) (lf 108860778528776) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009373) (lf 16375922726) (lf 4094009373) (lf 4094009373)) (lf 16040911015) (lf 918841536971112478)) (node (node (lf 82209907429036952849072136) (lf 134149948260366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 120410416439435) (lf 1144050661371592886) (lf 7527172385566955733016)) (node (node (lf 50029859659795) (lf 130851816718356) (lf 50029859659795) (lf 50029859659795)) (lf 1522266157712302098) (lf 3211535) (lf 7822338313941447966760)) (node (node (lf 130303739076749) (lf 1933338) (lf 130303739076749) (lf 130303739076749)) (lf 52232909905947) (lf 3195211) (lf 1071934784021995534))) (node (node (node (lf 2885804043) (lf 738672811656265740) (lf 2885804043) (lf 2885804043)) (node (lf 401441) (lf 9224443987032766529578) (lf 401441) (lf 401441)) (lf 139104396091597) (lf 6198817656675055681552)) (node (node (lf 46731190542357) (lf 111060204470286) (lf 46731190542357) (lf 46731190542357)) (lf 1695823) (lf 140204713140411) (lf 7600770212876601507868)) (node (node (lf 17044242358287) (lf 11007082518) (lf 17044242358287) (lf 17044242358287)) (lf 134704738771093) (lf 3522841) (lf 7822230229749414133804)) (node (node (lf 16040452263) (lf 945849391242690602) (lf 16040452263) (lf 16040452263)) (lf 1810525) (lf 3375457) (lf 909818389160312865))))))
set_option maxRecDepth 524288 in
private def p18761 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc42f645fd87c62aba2f6c305055914ee26883610a4a0f6c2864539806a2e720b7c3c102dd03fe1e080fe841314f4104414583120512273c53b09cd14a629b852889cb14ec27240dd83160372256c53d095912ce29e84b2828f06240a345118a7214422ecc6050bd916e630285d88a8316e42a0458b8b72162a2bbc5b90aed16262fe85888aeb17f42ba45eb8c3217aa2d7c6190b5d175631285d48b6b18d42da45878c1e161a2b6c60f0ad9156631585588887181c22145c38c06110a2e0c6010885153e2ff84428507170c141453f8b820a0a006c53f001915062a7800c880f150400640df8316037a12ec25d080d2d5e1e68b5685c70a1c171436785120d9a1b2c28906c9083629e820c85770a1415d42b7850a0ada15cc28505710da6144836886d70a241b542e1850e0b82173c28705cd0b9614382e496c3022c5d345c580762d822ccc6250b3116ee14184430b7617122e3c2830b8e17125d4c45d0652002e02282bc8013022407080b2800f0e341f0800b000e0024564c2db066b2ce41b0400b871a0f8419a800b15dd0cd61c683e115910cbe19a8449065d2b6603e8ad896cf023c5b34b89808e2e2259bc0311591179627e8b370bc92e9e23781dd0399151e2a3800c83e707cc02181ac974b036c0614ba387ca0d7a5d0c3e506c12e7e14384588ac717f42b14b9d87260ab25cdc3e5155d2e6601f80148a8b15140064b97807a005230fc60f0c3d18be307862e972b18cc27e4b93855a2bce55d85a08c3b00dc5798aac892f125c156460b8c3a182a5c8cadb05b52e3e29384fc95d301dc5744b8d810a0f9c16d4b8b8c1217c22a5c00d0a9616525bcc03716f1125e2e785270c3a182c24b4b89846604fa580c08716012e1e1c7803516f92e162e882ac961f13f45878360970703d401a8b8187262df22d4c5a909fa16e43194b7f844e08625bec2ad0b9b00342e6862b0a81188e315862296f7149c24b46098c5618225bccafd0341163e31582190b1e2dde11381a096eb06d40c84ad981ea05fc0168561818a003456c856081ff061c07f8245028d2dce117821904ca04da167c35301d50b36166844f059d2dc61a4840f08a112be1a880e8841308242574b6f8986105c28f4b6d826a2da21dec4690951033e02080ce828b0ef40908144880f14e42034b05801a2c140b24b6b85120df41b44b69879605425b3c1f3039d1026045801482df03fc204816e8ad318142b44b65850a00525b1c03916bd16fe04980148b3718642cd416f831205ba2bdc6250af5167e2df82828acb15ec31285648afb18142be458d8122167a2b3c13502a515562aa856682df051c2c6816e8c3718ac30d4513836a064a10ec51304392d860a4813c8b63087c2d885788b1b163431a85788c2f155430b4637807201ba2ebc6190bad016e02d80148b67175431286148b3f010c00a45578aae167a2bfc0490029144e2d986250c6d129e2ab857e831b06340db4407880e144a252c4a708a612925afc08f00292d7604082d695f70d842fac00d0bea183c2a344a188b612822cbc59715f60aaa5adc3e106bd2d662098178857b0a1415e4b5786920b2a31dc41902ed18e61b383f68c47173415545bd8b7a0a0a2ddc5570c0d154e2a986228b5718d42d540af883a02bc0bc454987ce1522267c447065908fe11f84cf050614ac2dd863b0c71160e2c1856f8c5615ba5aaca3307c6289a2d8c6350b612d4e10f82830b6218d42de4b5187a613b25a7c16b0be6161630e8584969b07c40e74b4b849e2d261168218968f06340f04b458c4a16ca5a1c47908b12d062328458967f11ac22c4b3d8836148a08ec117167a04722d2c5870c1e169259ec3d102a52cee17480b68abf157c31585de967317842f94b378bfa18c259ac0c516672c8c2e74b31956a177a597c62906c12cb622e8458965711ec22c4b2988ea1162593c47516392c960628591164718742b04b2188e60a1c58e4b1f88e22c7622d84588a8717342a185df05ad2c6e296845b09c52c5e23c8b16963311cc22c4b1784a2073a58ac47108b12c4e22e8a36856b0a1415a452b8a6e14aa588c1df03291526002800302d6161c2a485e305b52c3e2f9862d8c3a18b22fdc63b0bf52c362c985738c1e15ca575c3e515d52bce57982a88ba317f42e84ad385b62b4c0e24b0b80fe07a40e24b0981e20074583cae9001a2c1656c858495d303c457445518aa216a2581c5a70a9b00342a5c54d0a952c0616d8ad3157d2bfe2a8859695fb165c1568afb8aa2174a57cc0f502fe05ac062858315ef18ac2af4af5874e012409f4af38ba217f42ca4af18b9a150c2ef82da95df0d84576c62905592bae1c682ad155e18a62e6862b0be1178630e85e08ad718a42b54ae982da05a2573c03b002917de2fe85f695cb183c2fa4ae3806e067a570c02f03de068256fc0f102da00740864add85b22b6e00685e115b318742a240d181c200e404480d095af2ad40ce4ad5810e0b62566c08915992b4e2d38ad18bfa1792567c08505b52b36022801495970c0c564c2db055a2aec2ef45c98c521722563c04100292b160448ac380720052560c08900292afe04181c4957b169c0e24abb8c5617322d1c61d0b452ae655881a1156f168455ac62b0b1d2ace18182ac9563020c0f581c4955f03e41b04aad806e0682258c46309b9083619f820d0961) (ReplayFast.packedGroup 6 0x14b42824ced86ce0dac206838899d7091c5b04ce987c60b6263cc0f718f1339e11a821498432abc61082ac99cb09245584ce3848e085a270c26d09c13386206841505c913a61e784e897bf02145ef40578282015a66fc2ad18420d8261ec251042d30de1fa8c37187a0b9a468c03311a133761ed836a95bb0f8c0428adc870f012415d4385870e112c1c24cdb81ea17fa179c2f308a1336662882e6992b02341fa8c3709f20bcc64a4cd797f60e0266ac5f91745334e2fa835e957307ac55c423f8a6e08fa1dbc081076d2e8603f8ba08aef00d42bb4c57810a315a5a7c0f9169d160e07a8582979f03bc5e74c9381e6324a627cc4f17fd32fe2378cbe998f12fc66340d588e2035263ac08d18e930de23b8c36988311d46204c5383ea314a668c037033932a61e78ca883f7023c0fd4c6188ca3182609c4651825333e1a980ec982b11ec60a4bfd87aa2ff2666c41f0a412cae1438b2a9997076c0ca4347868e03a25bcc4170a412d061428b4087fb0c2c0f78b7887f70ff422283fa999308dc10a4cc78a3e112c2774cc58822147a661c189048616f2660c1df032132fe0ed81c8997b02341724cbb88b6303a352c3a506d51a7e1918c908d3b149c26844f988da023417a82e489e713e427b84f30d3d13e634e84f90d490cd619a82d8997311dc22c4cb7849e32d611a8218996703c407c89409963104c0bb4c71868631c25dbc07f176d1bee0c3818b030a19f403186fa8143061c0c58079014132be0898cad87a20552655c0f5025532a626084ee83f711d40fd81ce994f020c2a04ca5806e150230cc0850c31157e18481ef0abd0d0e15d834305792f16002800102fe04a25d0cbc503892d3e5d083e5169d328e172834105cd328623585150a15327e24d83450971327601283091721326e2f382da9933088c2654c97888e112416882b6992b11dc5ed4af1810a0c0c5788ab2987b0d04207836b187a0da2649c37306bd324623982e6991f093c118821889430e4460b40d58a5a1282066c3470199034e069800f01a9159603484af00dd0ede018830516f9037e2b280de87670edc22383b2991b00ec09f4c8b84d6099410c4ba381f22e8a644c3cd078a0aea643c445089a0cc2642c091063a0b8a641c26d09493206232804b188a0af41e382d08c0b010c22f860498ff319425c835300d931f6231845898f711cc19182e28473011c11c81ac98f30e3c1ae4333868e10a41994c77883e05da63ac2f503be02ca639cc45057a0f1c1d84c7185a20aea637c4110a41033606680e8989b11ec1348c4c98a3109c6284c6d83b612225e5c3e1179531ae20e817a98d310640bd4c6786d60da41e283b4988b012c6224c65869e12e2631c04308be08040d64c6180960af262fc34106613176030815498b713742718c59879213ba5ffc46517fd2b261f08ac898af0e3430c4c5587ea0daa629c47508be12a2628c3c716e1187e18482da8c1b187c3064c4f88f631361308c1498970c242afc2db0abe0312624c07f0a81121624284870836147a623c345093e12e2622c4650571310e2298489090a0d2e1a584b8988307d422f81cf001e06b261fc433030515de09982ad0aee174a61ec3c5187710bc2284c3988b614b426d4c3787ea0b9261ac223042530ce2a5819e98630f242764c2f87520d9a616c26b01a930ae1eb815098530fd41b44c278116072c13181cc881f103c20a8368984b11cc04682f305c518960168af70ade03143128132984700c41544c2187b60bfc1734c1f863a0b9a60ec24903892bc61f38af098370e9c1b54b0187ce09245804c19809606aa2c1c17f005a01f40b585830265305e2938b0e95f301f40168af8978b2f140624c158126073a609c04b0575188e0428622982307640c84ad3810e2b4a607c46908b130360bf80c48b5316a40e24c0b83de00bc0ce4c0988de1162603c46f03ba022c0e542d7810e0b5a2e1c1b50aa91706236808d05ea0b8a2aac03d035109e60c585c30b8215542bd80df04f2051a31cc44b088e0f441e58638980b10640bc4c03881a0fe2600c09100292ffe02581ac97fb019c0aa4bfb879a0f1415a4bf98b9a0aa255cc217042a091c1138ab8907f00a4019883e97ef0b4422483b097eb0c0c16b41c39606070a5dac1d117692fce2a3858702cd2fc622e82b897df2c0c0e04bed869612ea5f5c39317d5164e30f8592977303c45dc4bc181ee0e441158bc097d708ac5d94be9844608525f3c2bf07160aea5f2c04b008a23925f1c01b10912f360158bcc97c3006c010883497bf03d42a04bb381de2eca5eec26d0a0d2f6e291850497b303bc49c4bd786f60da25eac3db07160daa5e9c3eb07e211425e8c5230a152f3e01380190a8d2f3601288e88a870c0c2a18ab2896f0d1425b4bcb85b62f2659c835e978f00ac155461987c618625e2c5630b4d2f0e2fa835c978300cc0994bbf845600cc0d040cf819e0d1c1954bbd83d200bc0d04bbb848e2dfa5dcc01d0a992ede0f481c0976b06bc0c84bb382860064013812f176315cc2a34baf8bce0b5a5d6c0190a812eae1eb811a974f107c0bd4b9d806a0aaa31ac01b107518ae1c6839112f118961c582ff0579188e1f182b905760bfc1c5861985b62ce42fe460f87c617f459c8ad48c0f009c2a64605840206a2301c233043118062388285165917fe31184068bdb)) (q (ReplayFast.packedGroup 6 0xd4c37f87050546123c19f40cd830e0614381843f0392033407482b70dfe0d4c15187050fb62024184833e839b10640ba808b0156005413084570399139e0c3818b030a191433e80150832022c0ba44c5830e062c0c284c50cfe1a34380866100b21bf400a808f0d26139a37ec1850cfe062c346806118221fe233fc4c50cfe2db41b3469396da05d4209836489cf061c0c284e7089a05d433f870089cf139c33fc81306e61f92273c18b030a03a434644c584c2085c273820f0cfe05cc5b08dcb199a13141178c2a8cff061c0c286fb0e020a2c37e44e798d610fc13f827b03160614027803b00ba0164615867f0d26139c313859b036531ae0c3818b030a31ac04580150ca602b43224c6b8b7e061c0c28c6b069a0bf420e865316c603a2635c18703160614635867c9ba70e441ae4bb1976212b22e1c4650b85374605381729b9f016400a437986f20da26e6c0f90a99372e0458b1784d22c5a11cc1ff0471301611e80470355045e08b8c050235159e1e585669b6b2ecc5e782270ada085410d8db49adb044c0a84b5580fa03d46b649b596aa270c4db83e113692d565aa83e707ca286a5a6c47b012609345a64cf79a020da2670c22d034931b66708cf6985f11bc63643a9875a118411b84e2827730bc1d4823719923234657813a9b9308d423184e29b8f177c6e2c60916f5370e1a984b89b83107c0bc4dbf883a05e26dec047046606926ddc10f02ed36e61118db7842a098410b4db5828600640854db380920e746d8c155026d33de1e28cf699df11c46774daf884e11426d6cbab099136ae1eb84ec9b530f946a44da7848e08625d2cb2317493696046888698f303dc63c4d138812228a66fc5d30bf2337a11fc423047d2f2607c8bc8966f020459b406588ba01922afc0810abd077623681dc8b8700f42e14cfb807e33ea61bc477186d34362318d1296870a245a1456988be343229ec287008a3002249c53d0a6e124a06ec56901b916fe14385be9b4734e46104da1807a1022566c2851599367e00f889e9b3b006c4284cb9850e32e26cdc46b1681366628a850497330a145cc4d9782a6112c0bc4d9588de2d9a6c9c01b10b13366048831d008a33622c6c2870b19002e18e800a91a700bc4694d918606315a63ccd8b006a0e3c63c8bc29b1f08ac5de4d8d82fe07bc1544d45806a3512455c21b15bd04260c38189021116ce03d88aa895b06140c48128867f0cfc16185b3095933f61f0830319f9362e14e82951a6d31e61488d42973b17442fb8b9d052631e26a2c0850bea35126c4c38d182d34e600f8d388a1f18b42874d878a2a120a1b0c39106c135e62378d78986b08c461a4acf87c62b3a447c079111d361611181949b0705fc5a74d81886214d21b0c22b06c135fe1f2824903da12226bec3e50492122629385a883bb07745b084f905ea14042444d7b8036215a6bcc1dd05ea121a6bbc1ed183935d6017807d1ae7152c5704d71956a2b8268ec515099518960bf862486c30f8434e8d1d06c135be0138143025d181e00d86069adb05fc0b54bc987c62f246744d6b83da07122fdc49109f90e562fd83948013077c0044d69810e0b6a6b3c5510bf932760408c9c9acb13b42644c1d810630726b1c2491615358603e802d02fe35842a34cd98572336415e4bef80fe2fba287c50f09f5352603e802d02fe35242a34d3189c2136a1b8c01f1a610dbe1b8836f0b7535862b981329abf143c2654d5d88ee0b9a0e0c1eb0a9a16542d381c099b30c7466c8c84982b091c60a4d5b83d607060e08bb50339356623c81ce9aaf0f9c16c4b7989922de426345c38b8606d413481aa9aab08ac0cf4d53986213126a8c3091a952c0e0418ab100662c0a5f7c02f17dd353e012883a9a9b07bc06242f985ee0be26a5c1ed15b134862288bd306f20d9268dc0e101610c66193831908a117f61f185f90bce17f41c582bd05fe2b3a68cc3e3159e2ce46494c2d804e20aa5f7c54d1a41181601681ed17dd0ca60168d1a80cb080468c83290402318c3028c2d00ca0ae26a4c58702d534762fb862085bb0b9c16e82e298a300b462442dd85ba31146288c6099d302146744c9b810a0c1468e8c9a966f0c1459b4d47871617b26a2c38f0bf9350e01a85cd1739200e40081b11006155c2214d41803e226a69dc01f1a7534fe15f806e9a7b01d446d4d3b804221ca69cc0770a8134de5ce862918f1225e00f889690e3007c010887090fb007c010887c9a6b0dcc4aa4d3386e62582698c0770a990aa60188b35055134be18581ef15b134b601a89749a57008449c4d2995ee02fa693c035061607b40bf8ba09a4b03640364d2386ea0d92690c5a7176d347e018807d0a9934760188d1a95db2bb41ae4d1b80fa1502610c5d30bf23082597c38f165e2e72155c38d055534660dd81a89a2f00ac16082a887ab0f8c0428cd280d30f540344d15967a142a689c23503e534461c780350559343e1b98958973b0e3c5ce4d0d83ea06b21eac14d02a20f540364d0b878a0e0a058c0b1016610740bb42f985f21142684c4291805341e1c58c609a0b0524681c26f026d34061e2838899ff03dc67ec38f006a2bba0d3c235034d0bce134821885df0bbc1794bc785822f1a67dc2c500d533e62268c87190133de1738ca3187533d613181ac99e71114223838899e31134227838899df) (ReplayFast.packedGroup 6 0x29c266852b0c8217ac18782a30e06135c054c4e50e0d029e16180a385420a8c381813507960ed41d9842704c20da46b6821680b3019c02e844104fe061c0c58185009e0164135867d00c2160437987050146166430a84b2814709fc13d81b28143155c0d9405984d6061c02e818500ce062c33e806100b21bec05080cd009e028c13486f703d21f72051c187030a1bcc3298441087e09fc13d81b10b3a16642dc861505860a84051832f014b023400a40a3830e0614379848b041a1c1424f849b03522002050c06700ba03340de818703160614053805904d6018c37d80a117e231141018815100207ac37b40a18142028c0c3818500ba019c0c580a700b209ac37f8703079604d403080e5019a0a940528269030e061437b855508be12e4382848f102902960c281870ca61c0c0c580a70312089c13486f701521f5c3ea808301ea04c42b8858502ca06fc37a80a5002902a6182830b03d220143ff808d184a36bc64840a3830e017403381850316029c135806101460332053c26b0cf902861c580a100ce0174066818703160614135867d0df61bfc03082a301471f6c05182690ded028e0f381e903da1ff4406845f0aa90286033805d007e0adc15f826b0df5019e02e82a680bf114c241405d84d6017c02e803900ce0384053406780be017401c80a1015205d408880a701c6028c03382870029029e0c58185014d02a620e84190142017c02e80390316061405180a78c8a0052051c18500c6028c053828b0cbe0052053c6610029028e32e80148143017c02e818503121934561405f80ba03340c4818b030a017c0508677018e1ab40df82610d5d028602f805d0122022406681850142038c063806304c2019c05180a902ea1064053828b0e6606fc39440a984c2043c10b40a78e7206fc39740a38e5606fc39a40a180ba022413d8277031606140b9817901f6043c088841f0d0a1a3434a821d04b9017e02e80890312062c0c2805f067e19da02fc05d0122022406681bd03120614064805f015e37440f08b5902f2107c130826d0a12028435986b10d6a1ae435784f703990286030810f0325017e02e80c901c602440448189030a1aac030806300be019e20e82fc80bf06140c486ab00ba024404480730072033411387230142017c033814902e5017e0c28725030e017c07a8001095a15c42c2816705aa06443fa40a18f960bac3f740678f920bac3f4405f81ea2ec401a803300be02843e78c450f99017e07a8189030e06142ad855d0ade161c096816707160b5415b880880bb03340c28227038e017c02e806100c6019c0a4810f0222063c0518073014e1c8439380ad05161c8a053c187031606143f587d90fce00b407a80a70959028e02f81c700ba0184033810f031e04440a48063019a061411380a30cc219743f587d90fce020c14981088147071c6e7805c80cf071c02e805900be03340b980a300ce09840c280a9037e196c00a40a9830a02a2033c05d02e6028c0e3805900cd02a632b801480cf061413486590029017602e817300ba062c0c2805f038e03341138149021e0444054817900ce107434540a9830a062c3408189030e063c3f587d90fce020c016810901ea2f14053c5711646161405f81bf02c901760c5818500be19140e380cd0312089c053868b015202ac0a4810f002a2e5c011805d031e1fac3ec87e70fe6020c08481e903422c345e240ab83160614053868b0152017c05840a78316061402f81c7014e1a1c10780ab16da05dc347841908261a341b2869100ce0d640c787f6815706140c580a70d0e083c0e3805f05d202cc03982270292044434680ab00cf062c0c2868d00ce10ea055c18f0155029e02f80a7019902ae3f587d90fce0a6408440a7830a062c34081bf04d21a0a02fc1c70316061405780ab0c8a0cfc053805f089605c4573815080bf062c0c2868b0c8a05dc08880150d1a017c21dc28b0d110cfe0c5818502e62d640bc80fb021e1a4420f86850d2a0cfc1308686867f10ec13d827709ee087428841c78312062c0c28677067e02ae055848d038d0cfe0c28189019a1aac13086af037e09a435641c7815603a2056c0ad1b7d033640380cd038e022c047833f04d606140c4818b0cee03a4246c44d02f10cfe06682a78312061c0c2826b0d4d071e13581c6839b0b5440841c7900e03340c48187030a1a9c134826104da1ab40e78d590d5e1aec2378475199a1ae427a88170922123435984b70d6d0336403818703160614066826b189a09a4130826d038e073c6ac845708de373c33e86870d2e043c0888ccd0d2a132c27a8818838f10fc0c38185009e022c04781c70b020d1c07484a5089a05e437d87050dfe1bdc384848d101e1f7c182833e838f061c0c581850cfa2d640bc8691083a107c279868b0a12204417587d2821303d40168bb0819b09ac5b68187030a013c262836d07a2054401d85bf09ce018403181cd0ca61c0c37d86f316c60054039808b038e19fc0668247054e04222c0c35301d10a9e220843f087609fc13d8439030e06140278c130fa21f8c3ee88030fe200740178580821306140c38109054e1f443f187f1003a16060788b048213061c0c287e10fda1f3c0788165003a16042b581088cff061c0c2870308a611d415d832f0dfe0a8c40541c78116061c0c28703087e071c07486f7068e))) (q (q (ReplayFast.packedGroup 6 0x25c0eb85ab0ff216f204ec339040e09040c580bd013a037432641a7861e069a102c24104b20812187c24100a2040435186990a6e09645a94105906a041438e81010d510416082830e861b0a2c364424384821934363423f8a6e167a102c1010b6208420a2c6f31b5613a435e86fd0d420efc37d84bb0972327c23f84810916126424e84ed0896111c1e48701028a1d7c3b686c10e9a1d4c3b387470ed20cf429b8423040a090c15182590b8e1bd432185ef080214a418684f105a60fe20a2cdab09d21c0437d828b0ea21d2c35f87450eca1d841218101040a096429b823f0b3e1d542bd814504d61c7a380c1890d820a2c35f43bf877e0f0c36046fd8de62d4235ec6f30df612ec25c848108be1bda350c6a10eae11fc5f646a18de636ac35e84e90eb60f040c486fb080a12ec25c8c9f0902126424e86a089d312f427446fb897e13aa37bc195036d1a863a187590eba1d243a786bd084a0ce429b820504861a8237ac537084616ea379c45b09711a8612c85ba834f1bcc0d386a08de7014c02886e28d771db40cc87b48d7303d4581447d9a6a29b2201c45908fa12ea200c401080610143b544018ec610043af46b7808e08cc35546b588ee0b82359c3cf09d9137e10c826709bd1ac62358d988d5f03dc67e46ab99ea086226ec26709b91a9e0488c368a0301dc58444338a0210ca0c2c2bb030a0ae234fc39b029604f2192c14900b905d60238233044205d218bc325062d0d761c6835c8d2f089410a4695844a1a4e10b8215048e1a4611381b28d1f08846db468b844a339a344c3db166d1a1e11288548a9305fc2a446818d023672342c29b053a2f22341c42707f11a0600d8db910c90d361a68486859f11a4167467f8042006c41c42cf8b820bd40ef8c7506460b3c243467d8042007c00d881c8cf70c2c6a5437980ea0de233bc0f101ea2452267c44f099d19860778b808c3f020430f427f80ee00dc13f465f8122307a32ec461074a196e1b5865986ce0d0e15e83430852103464484508caf118413384e28ca70e94676464d84160964141464581ee101a320c08d186d128e22d84a28c7f01fc6b5462784a2185662682188bd7301c6bc8c470b8117a61b4836707d20e6422845db80fa05fc1c78b4e8baf083c5ee45d588ca306206acbed01a917361b58c6d06d116e607b8b868277322c09d45a984662ffa251c52d08e2128a172c47705c902ae19d80aa8b3b098410a4281849e09f6286826d043109e621483308137026c07e881c81bf09e413e828101be051a2aec01f00f6334a16bc2d7010e2b6a193c37d06cd0b2e1658327192d054e1eb8152882b10541a48450815710840554211848615720bac193042205d467a459b860607ac569412f84560e4c097459981f22bea2cbc0771a79163e00d801f103d10ce1b184ca875f10cc1d74317862e1142172c3ed05c916061758bc88abb04040a3432981ea0ca22adc429192d155e2328c61068610a42284555805e2efc0bf8b2486f303c400e816d06f1154e6568138885b10b4219836a834300cc0d08b0d026514ae1848dc705b5148e293824903d616a228ec1490271144612485a889ef0d9c684836a89eb0b0469b44f395fa334219ac3e10669139e11b821889cb024434f44d981020c14262c0310b9a308a25bc2590b8d12ce007806a89630c0c5c644ad87c20b62083cbcf0ada041a24fc37d044a132a24dc0f500662c0c0f58407048e163a248cb770431123602880be8907076c6c2444187ce06c221fc38f15f510ee0488c7a88730f6c0d8441d87222bea20cc54d15790f2e2348b2c87630bac56a4379805a05fc5f94365809616fa1accba50a890cfe1ed8cd2861f03f437142fd84a2086216ac28705120fda161c07717710afe1b68366854f01242df42a5955a00dc2cb429386122b3a13fc0f1160d09ee2ef85e7156a09de2a8826f977a2eec585425d81e200842a041b383662c2a10ec30903da2dea106c0ef1b69073622f8c0e838f2edc0d9cab7177906c607a8d48835303dc6d441a780aa19ea0d1c287030f00e46004185885e0ec20bcc3cf175505d60d1821482e70864023826316e636f40a481ba82e309bc0d64131815a0542096c42b06d5044623181a6821f0dac1b483c5085e0ed2084c51d0a460fac20b836881c30ed467640cd8086024406b40c7835a00f40dd40af8a3a31bc1bc8520815b0f2c1e8836681530f446b640a7896231646e440a3878a105c22840a184d2098c10c406784d604f40c1405d807604da02cc26b00b200e402e81870316061433e865300ce031c00a4067830e01740c28067031619f403086f300b21bec3298039088210fc13f827b009e029c26680a1014602a2050c2c30142176a055c2a3061d029e0c2818700ba016401c818b0cfa194c05380a9815a1bfa053c0a90bd218fc02e8187030a1bdc033818b0cfa018437980590df602e40668441087e09fc13d8439009e02ac31384e50e0e029c2ed8557036207ac295830f0e12134c05140a78586029c15184d70e0502ae2cd85d703620b0c05381eb054614ac38184d90e1102a60c2818700ba013c033805900721bec220843f04f6154c2ea80af0dfe02ac0538709099a134c05440af830e0614329818b0cfa02b60648014815717542a9805d030e061437b806700b21bec05c8441087e09ec21c804f0922) (ReplayFast.packedGroup 6 0xb5219ec5a30c7d0cee1f484508673131c35984ca86231184025830f846a1aaa165c0491b6604fa107c20f16ae01141654241881a322412042cb88920b2a0b9c22f02e50c361bf8dac85f701fc30240dd80fa0372170c0350cc109fe00e827e85ab020462542c981061442151c0810a5504be019812e8517020c29140a7846a029a141c0f70941097e07a8d6084b703dc6a1425981ee2cba129c0f915b9091607c83d4848702146ab42418096155a032c04300c908fe017855e80b70a1c02d423b80761a7a11cc0331aa9087e07c8676842300ec28e420f879a1052105c45f0471081e0438b90840b00fc2df41d7984e080a0eac45d070d06fe21784310951069e1a9834c833300dc279418f86e613d20bcc42102f1062e0f481ed14b906261ed8aca82f72f4c1b5417987760a8c19d83950a9d05de1b383f682a714542358d1d028f175c0a2c24f043102f605d80bd0e5d046e35882671941041e11a84630d55041610a83671952137a080c427076a112c1fc40ff962e0bf207ec2370cae139a076c0f907c6327206fc22506fa046a06ec1ef0aa9031e23b83f505c102ce07b841c815701f4312409d88c22caa04dc31b062211441e785e8812f18fc0f68dc50b41016e0468cc100b631d2038c02b05820c0c5fc40598032050c077810680ab0a2465d4053871a2bba028c0c7036d004e02c84550022025c06f809b00261bdc1308cf48027025c02c805302f20f4c1eb828700e2037c008801300de01440768c770169014602983d707a6016404b83cf050e01c406f805080a701641438071012e037c14282c9013a03f4008806d051203fc05580511992054a028c01301660044036819502362e9c02a805101ba0a2c42880530c9102ae00980b3002201b414480ff032a0a146d5811b174e02ac028c11b002201b40ca86690cc6191c08280510c9d03f62768dc301fa111404d81010a42016422a853104c2098c271842f077904062778515097503f622880fd0a2e13ba07ec45108220164144809701be06541438071050a0b2407f89b501fa19ba07fc4bd082e0e02038c41b00e103f6339828b0ce9027606f809700b2004422a86f709da12e40ff809d0359037e24084ba81bb199c1458664813b025c25d848104761bda04dc097042d0156008806f0caa19b432886710cd6199c32580550135025e02c8cc7097e1bec277844b088e025c22b845518b6083c16a850c812f134c27f821880e311fc17d40598806114c37986fb09d21af437e8145097612e464f847f0902122c24c849d08ba117c0c7809d00b201c404b877d05161dfa04bc6fb09d2037c02a83c3048a062404b80dd0a6e03f43c78793067a109408085bb04b603fa080c40b01ff31dc38640fd8a6e06240c5857d0506096c1458c770e15025e1e1818909d21bec07d81470af6129c04b80dd8f220a2c3ca4097847e094c04b859d0f021e0c19e84050421025e2ce878480e3037437d84e901be01541e18245031203fc12c89f110a2066403880fd047e025c2bd80fb028d03f627486bb0f8230c43e282a304c207243db81bf13f5025e12c81890a6e08fc661857b0b56051c0eb81d501fa025c0df8ba70e36098438b40ff80aa0f0c122818909d21bec07f87ad0f661ec419e8537084a04040bb85bb04be31dc38a417787fe102c0bb8714820314dc0c480fb028e15f414182550b3a1e8a07fc24503121bec07f857b020208fc12a828b0b3a1e82080c28b0f5d03fe02a824501fe0f0c0a380fb0df631dc145871281bb1bec27480df00aa0374080879b05161e62080c055078609140c484e904b22144038879f0a6e04040a380fb01fa1c3c20f817b012e075c2d585bc820314dc2be864c80e336ac0388259031615e42d581a703ad03761e1818901b9037e02a83c30312082c10380dd8eee1dcc3ba876f0ef2062c19e8405094e084202ccdab00b2082c10386c280b313a46d580590d9e0a2c366405980b202ae42882c1141d01662748dab00b20c34363405989d21bec6d580590dae0a2c36a40599b56090412c89f10332037414586f10dba1bb429b80590b8e16f461885ef0b5602ac37740dd833209641208dab0dd61b9c36d853700b2090c2de8c310bb216ac37480ab815607a40ea409d8d7a1bcc37d84bb0902063c37e84e908fe12e422f849d0932327c0a28dab013a013c06f82410202037436586c50dc61b9437086df04b210142128339043e1fcc02c8204843f14dc2dd83b909d908160cc86d88203082c103877081bb06246d586fb09d2013c06f824101ba1ee43c387bb031609642bd823e81bb06246d586fb09d2013c06f824101ba062c2bd81010f7a1e2412c823e8203101419c83c1031209040808211040a1e32108c537084a110a06ec0710f1603740d3c0970c6e03a2080c189094e04040c584b70f15062e1e08210820314dc21e82110f7d037e3d486d30f2e1eac3bd87a70f4a0f040c48245040e14dc19c8425080a110c2dd84a704be051c38880fb18ed027604e87a9052e1e9204ec09d0316037c10581a681bf1e2c34c878d0ee21e243c383c10202014405e8339084a101406f41a790a206240d3418b999e025c0c5820b01b9062e3c582970f0d0376120825903ae16b42d78b4501ba1efc080821e81bb062429b853e813b090436586c50dca1b8436f820704b214dc04e8679199e)) (q (ReplayFast.packedGroup 6 0xce2285c37312b5056e1ed816302be056c286850b04e6370437c457f803e369224ec02f093915d607a897e8ac30b0c17340d581aa14461fa84770501035606a8a28863732e4046831b0b8d035606a89b8893b0c2c5c282e6893701fc01781e90ac10f1e2a682e6878701fc288432180f221a206ac35701a90b1e1638b70861b007c43542ef803e229a172c9fb05a2280a137c07700fa21aa0ebc03f007625e207dc49d103e006443940d5945203ec06a828704de0b9456283c303ae006c5f08855044a0c320ebc08301f200dc048847703ad09be31380f901f600dc06a809108ee09bc500808303af329c6e681d70bd20a1c177426f8346163a07dc0fb01a907760f583c7083103ee29e8a0e81ab23bc06a80fb1452189c50081dd003609bc3138a0103ba006c190828712fe0e3c0d082ef85de28da190c60512fe09be2de885083bb01f401b832081ab23bc07d80d5141a07744ff826f0b8a10f2137c2d1145a0234143807d093615fc4be41dd83ba28aa06ac3c30c4a00bc010801b01aa0b442e2867f10a61a1c55c40d583d2023423b8287127a212c573897902fe18dc509826f0b2a158c2ba838717820bfc06a8a168c6f00bc55c8225142918961e1802f00fa0c821e1c62714010ebe1c5817d04210bbe58f8a3a81f728a407d862711de227c01b80f905de280207dc62701f50c866e682e684df07a40cb8bbd044e2c7c50b83af177e25e207dca29064203ec01788ee81f70b4431285e51b3e03ec47780f90a9a169c2ca8637044e09bc1e14637977a35d450146258bca03e469d854d0b4e165416886250bca03e469d85470ada239c43588c911e60dcc4558ab88c4b09bc500432181f223a4017832086e300bc415432191d222644fd82ef86e20b9e2ca85a704dd0b96046847705ca0b8c17383f305dd0b960468321062a0bbc172460583d217a41858563070d17be041849a8bdb0a1c56240d58b82035417145e98b4e16540f58ab1073b2eec55641d7871a30820e5c1d70395052e01f839d0296145a2f2c077010601f443645d9805220ba1ebc02f07ad137e62a84df073e0e5c17645c787ea11dc64a84f90b8e32f218dc3f50bb211dc1738ca305660c6c69045d9872e348a2e3c2671a29171601f80a489bf30a41fa847709bd16f601d80a489bf137c20b85058a16099c28241a181ea06822ddc1ef054516c65688d688a3700fc20443fd871a0ff224fc49f16d6146c63745af83de2dea29fc08f049a14fa28dc49f16d60c9c28d868283132dac0c483268b5b0d9c0c483688b5701ec043888883130e2c0c4430f808e0c3a059c02701650046187801118f9169601280810b3f2e442a78afa8b3b03dc6284593805a02ca2becb7d0af72f545c84579846a0bf22bbc0e519f515ce1f58bd68abf11e40848c3d0bae0bf226ec5e51ad110fe01a843e89b32f542f6449189ba0862211c0870bea2d6a1e3c24709210d0e14e84d8856b0e9435284f706ce0d0c601803f05690ebe19285c508460f1c1d7455781ee374a003c303000d134e29384d289f70db46af84fa8aab022c573451d8436338a15dc0450a3a0aea09ec36b0716150a02bc13d035e015a271c4e30d39153e17f8d06875b0e345e340fd875a03f229fc1f7039d066618581ef033110c611a8431043106960da803d04c60692097c143025d14de0178d728a3b147415c4531874e012432c8c1a8a0733cc6014317807e114418b82c517e10f4622c8503063d01ae1e883cd00d514ae1b18d0a8a47050c4a6451d872e0c6221ac4350a69145e03381388a2307b420c44af96722d6a0e2c0870389112616284508787086412882150786088c1108954878724ec34b8a04868f27fc4bb8c1b13f5053e056814e81cf039c257834709fd0c7e27784da86270c4c18f4315862a0f0a15ac449056914261e683c706cd002e0058c8483ab075413c8c1a89ff00fc15b44f38cbe002e229800a8137118404d8d3089d3093430a44e38c4215d46b744df97b6099c5e844d383d612620d0c22b034113461248c1d0b4a2d52265c45117a60e8c1b544bf84d2320a25ec14901bd128612480f909410906232836704820daa25bc4630d4a0e94120836684ef2bfc13b44a7803e22c2250c3e5161d127600e8017106906a612481a88677007c010887885a311cc22e8b9e856b111c21382d105690bc61f7833a85db0bc41768450893308ac5df859309a1115e115825e88ab03cc10f80f71219110e03f808311b510f600d884e886f089410b41e588fe2cf20d0c17f03d206820e4c1e503910906025824088630d8c1338dc8822b0454634406f801e01ba217c0930b991096040854c8847052401d806f836e01ba210c21904da142220fc235164e00442b4441d849a2d9a20dc0f715911056018830b172618fa205c38d19bd10161c5868888070e4c2bb440187b609fa1ffc04319e90186030805c85eb0bd421d40a5850e02921ebc07f03d22b5c20343d5861207b456943d3861614e21e4c02b006e21221e1c32108a10f062368458877f092404b43bb803221221dcc17f00fa050c5e7857319550e56041807911150c7e18f8450870f01f40168c0c87030e1c0198380870f0e1c4678029104d0e1e017802d070d060e61f8183086e0af21c3c02510790e06016802710590dfe184861886a700742a3434d9ace307216ac02d02fe) (ReplayFast.packedGroup 6 0x726017834712e1037605780a303aa03240a3849503920f343478081005e190c06e44ab922203c44b3449599160e9c0248c1b02720d9c34783eb1b720e260568388879b00bc0e489710d1e0d1e4cd891b05ce03c421240dd83ba2662051c1d5015e0204064814701ba1a3c1aa80a3068e0c240f78ad9126a1a844e94347805e29f44f282e701ea1092051c147019202bc06e835503aa11ac1428b3f04560d1c04080a30a6d0d1e3478347005e10941738a7086ab0bf4128826584d232fa06ec1d5015e051c06481c90d1e0374040826481bb051c06480af03aa072434780dc839311e40e4855e84cb29ec13286a10bde24d206ec08104ca0c2434f80dd125d0996132834781ea03bc4984265805e10941738a7682470e9c0248c1b07e2145c056812319da11ac28a80c304c9048e60d83f100920e9c28b836700ce0d1a061c5d70671028e040802f061207bc0918ae107b616542c8836b06d214142b18ad10c160e7c15982b10146030c326849501b20ba42558354868f044c15ac1b90325075634380af85a61aec0648db9028e032434780af05a60ad41d3804906ce33b467883cd03aa0ada15ac9a70d1e2a8411582b501de258215ac0810a6e2a7a057c0af08ba0ad2057c45d050a03246078347044602bc19c434781920d1c0a34643923203c44b74347868e11742988285181e1a3c4d580ef12c50d1e017842505ce11741428c0f0cea29e2094cbef176a0f5a064c8ef0d7e04a40cd81290d32322c0a389b906ae0a8418480c5019225dc1a38af507b6089c321448d96622b82064c08108f20bf412880ff044e022c064419b93062c4c2984129828e1a644dc8081005e1afc07a817f084a15142038595164615bc360864b074a041432e8227001e00fc09480ff10a6280c0f4848d0335192e0a389b902fe00bc04080f50a8a2c8c36086bf0c962922360c081005e0c246a646bf8d321a1e22e86868d331a6423082b585a60ad235dc46105691a6634c88ee8d4300cc3504699828e020434c821d0d4628ec35e83db18361aea35eca370b7628f235dc94312fe1a7c51b46a9981228d2351c28508ba303c51a469f84561a7a350c0ef03b91a7e07785368d331a64526464b8102192a33ac2850ce91a66040814705a629041e58c8b1372109c4bf864b845603d429b8a36884f0e9c0248c1b02720d9c0568c0319da058421341238c3e08fc2ef81231ae113864658bb31061051e0a383d180960c7e23282a3845a1aaa0a4c0ef01ea24b20a3c2850292051c230813b0cba003c07f82a3167e13820acc2a3074a0d9c3528461050a05641bb83d0854711841514147863e0524169869908a6322c0a383a70092306c09c83f107d602b4228869f086636e432582c509fe317c1a28d8713e51a7e6458139015a0d9c1ed8ced022630f410b824711f629741ea8a52828f1a6422981490d3e297c28a81530d66051c263469f82920c7c34c845314be13840e4cc3d05fa094407f8223011609a40e446998a6205241428b3f16860c7c270c98d11f629744e38d5114a50c7e22e814905470a1458a427386ce0c9c1bb84ef09c20c7a10ec37d064e0e5c1128d64829309cc1d38049191604e41b38c1b05a6300c213814919e636e410e427384e623ec531898b138e11045294273843a296c2418a5e812f23ec5318a6114a6025c52e426595ea09cc1328506812f025c0f6838b19ba0a8a2adc04b04821aac1c5822704bd138e07784e283ab0e9c0ea434385220d0a1b0c0f706c110fe07b843e82e705d40b94411888a104229fc46f0a7d00462318010877300941dc420f879a083a213c4270ab516ae04285aa8a571034295468985120732343c289162911561ab84548d070a2400a442f88f610ba167c05b059d0c3e231830e8cf3118c60240ab81ea02aa038c01b00e119de1f38b90843b08744f8467588ba2ca210ec46500961aac11382410d6e0e2c33a89b8812f0c2410e8bbb012d19d64bf825f11dd18364d4825f1209104620880a306d1087634e860d043919ce4d288631766257a338c02d1859193e421802511b1110612484408b63021407c864e82b70e1c4dc40c98a6e2b840ad85b080d701ac06482b680a70c0c029466f81ea26e202fcb3f0a2a12d402f466b81e20772334c045011e2d92333c0f71a8919961f189b88cc703cc0eec54b03b919860428037060617a42e88ad115662f5416d4659810601dc456465781122b1a32ac08f01fd0ede1c783b68ca30c0c567464f8a82179c567464d86122d722bec3030af9192e0248c1b074e0fc41b38cad0a2d10ce5b58327086e089421942398a9608e20a5cc1b074e0fc40a58cec880b2dac20283268aa7154c1b34199981606642ca838b15a20dac1ed861e82b30e94352865306ce113c13c8bfa82af055c37f81590e6d19261c58210818b01f401780c48c8f06dc2b24067807e019a321cae10b632cc430f449b85ce265a033cc1b074e05240b083f100cd05861d38210818b07a4062849b083205845c844a9861203720b1c30302c617a2251c38716663442196c5b105cd058e5688ace80272c6c61c8227155a079c25184a9068a004c196842919dd03160f4816315ee03140ae815f15a5058e2d085df02c62c2a0abc15d02ae1c6231bc0f907c6326a0b1c1631ad10f2e14283ca8c4b089c57045c7850a089459f851508c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f443e85450b0a168c06182470432089c29b8a62818705fc07a807d0c7e059445a816d12ad02ee0318627197202ec061416180c60274232804b06ca090435580a50bca0e2c113868f0b86058446a8b4108da13820b0c09d00c611940258365048212dc05285c300de1a3c33e86ab044e0e2c2ad867d0c1a265c6bb85a10b4e186c34e8885123e193c1614147856e0fbc163412380ea01fc44440c387ea315426f82b30d6902ee03183f5063611dc04e8c290236141426181e30329018e0618063013a02ec54a8483152502ee03180bb013a2a54111869314d502ee03183d114b10276477818d0412058405d8147013a322c0e38987024606f450341c7827625fa091c987038e270204ec02f05a20a8404e8217137a0b9403e8122813b185404e842f048e10e44e04217850a066c23083c11469066e4e085ef140d051e05d8161031a082406a82d11496294409d809d131228242f789c28177051c0b08209031a322c16882a1042e066c150818d05a2322c1048161028e085c06a84cd025a065c14281ef0a4e25fc1d38049183606f409c8203002a02b439882df05e21e7415b80bb06a21a6a10bc0d5099a04b401780a9137a01f422b80f502fe0e2c2a6854706d616542c383db177e363c0b581e7182a0b920a3c18d041203541688a4b02c2322c4e1814713120e9c0248c1b037a04e41b38683141202b416f869305e20adc1628cae828f01f40a34161831a322c0b0821708c20e9432e803f04e62f8210bc2ef0036171442b4161831a0b4410480d5099a04b411c8217015225fc02480a50b1e058469d421785a2145c00f803f0243029444f40a98456047c0cb81ef0a4e2b8424c8591071618b41b5836707b613f412382170c2a02a410186d102421cc211cc1d50036171442c420993e20634060c0c11469075600f88a8838f2bd41248690825b36040968534837b0a9c0c641b781ea08e20c6c0631439051e07a822b0a6d048e0f48094823307b404a40c380c623fa060c46d1681028e2078450813f092435c409581ea092420c406f88ee2d02036c01b1099019e25f821880c70b4c033806d014636e4031868f0cfa0ae401f8397073e1a0c04a806f08a210442078c2f028d01be2268cf107f20da2036c2d300ce028c6dc80630d1e19f401f8683012a0d542af406780c6028c169858f1732019c33a809480cf028c031858f007e34ec6458161031a019c1b382990c8d019e03180a3061a0b4c4dc858f00ce34ec24f8c8b02c206344bf817f000a000c000838b072e0e7c036845117ae0dec20983db0232050409585710b0a05ac1238219044e0014001817f178a15c42c285e102ce187c16c809f118501b65cc844d058a0fe46db8369015201ba033c0a300c6163c01f8d3b17320c34169828509e215cc5a58c8b1372025403381bd08f20bf4113828104da191c0db8c7f07b60fc40a08639053211441b38337058a0e2c03680d90246001400180010b0605fc5e28571164616142f080bf0182059c30f830704ae092c2db85b50c2e18f410485290e8102f60bf83e7047d018e05180630cfe1a3c16980970146018c00d8854812f10cc24f4063814600fc64582850812000c1698097017a030c1d38c1b084e2bd409c8b8906ce13dc1ed8db9044e34ac20684ff03aa0d1c031827b038e1a4c16c81d11b762cea061c0970146030c6dc82ae85730dac2818366855f00844b04279804224920d0c02112a505ee010894a8187025c051803f050a10244dc81d509360634695817b068d02f6300803f050a102404b8b4b018612546dc80bd06d20dac6808cf10822052e12784208187322c01f865d014626e4695834703aa1a4c0bd849b074e14c40a58af506ce114c26180c282f7197421284a903420f341c5845d0cb502f601f82d3017a113c1cb850904f20ada05ec1510aee2f4a04bc68f007e0b4c0bd849f191605844dc818d012e117432d8397073e0c5c5eb837b08260f6c08c814112fe028c47a803f08ba196c1cb839f062e11341c5800102fe32ac2b88b230b0a2d54123821904da09a401f8003000206dc05e82ff055e349406040bd88ba320c1de84ba812f06340bd803f1916058432e828508122e6405e809706d20dac5eb837705320e7c158845101ca12ca04bc2d31372127c1ed897f11ea05fc04b823f0d7a292214cc0a91b6d02f601f8b990cb60e5c1cf80bd06d22f5c3058450817b00fc32d839f07160a14204818d040605ec16980a31372127c645816107b6300c1fc8413190e046415c814100c623d44bf8003000205fc65585710bc20b6416d8299017a1a320c6c03f063d05ee6db8221191605842b9817b073e0e5c22882c51b6e2e6407284b3015206341b4417b97320d9c1bb817b0c170b140728db7022612ca0c6c18d007e2d2c1cb82b117a603940db806c831b0fc42b98b4b0d0e00fc5cc82d30cb60e5c5e982c501ca36dc15c84b300da36ec62f818d016d145e00d88528937008448744258042251a1e6c02112890d1e01088c883ab008449d41c9803620aa0acc01f1181051e00f88be82470a1431a801f007e102443f40dd809600fc5f140c983ce0f9c26840a381460324062cdb9120502be2ca85a71ab5028e16980c9015e028c6dc81588147075405780c9028e065c05180dd02460d5434781c906120d1c25580c512d90d1e01784250935) (ReplayFast.packedGroup 6 0x140423f824700cd072e574889e836326e41438a351472072c50080930c2a10bc2f5824707b6227c00f827f0362250c4bf80df064e1a5c573856683970b9c34a894301e2008468f41bd949a04ec4c2403b943a00ec4f880d51372283c51b8a3d01f200dc0de8a0103d6020c67282490832169c2fb81c7853a2e8a0dec0d5147a00dc4dc80f9050e024c23d8615048e06f40e3897f071e176c61088ef1a7217b444f41c7850e2b9a0dec3e501f228dc428801b058209644bf81a1158e23ba0d0c30b00fa2fe20c6c5e9058622a201dca1d141e28a401d89f083030b0c2f4403b807628dc06a8287137228f4477830b030225fc09d8467031a28ea0c0c1ef0616068201dc28700763002026c46d01220c5417682e2807706040268851137228dc477803b061607bc4bf81a18342181450041b3861636320d0c615085e091c1ed8af8809f23d41a38697044a0c9c1be84d70991013606a8287009e013409d8467137228dc51e88ef14760c2c0c6c3bf0d5228020c5c8f90a4e23da0c0c0d50072010442889b9146e28f44bf801b013e28040b0c53f1469053e1f08527182e153c26e414983be310a0a3c3091795038e1f0859e8137250c44f83730b01012614b8252802b28a4005c049008a026c1d38367002a0c7400580e3041e0ada00ac09b074e0dac00a836681c7026c1d38049008a0c7427981470015005600a8049180606041178af4815306544f84015850a01240228b5f0152038c54a80e30092026c1d3836b07b60114142814f158200542d581610292230443289e1076200a434785e704ba25820b0c0e314e5053e0718a3880d7007c44a40158092026c1d38367008a0a1400a868f00d5052604d83a70482297a071cdb90092011404d83a706d60fac1b383750632132c15b83490a62114c1a78d871469026e04d8049008a197204dc0e301362a82071cdb902c1026e0c680e302c236e404d818b152a36e40248045050a2b042d5814e813705846dc80a9152a05846dc89a7009201141428161158216ac04d868f0cfe038c6dc803303420e2c1b58ced07b6142415b82ff02922e420d0c22b0b5619fc53989610c021a84339409b81c601240228161013636e4341853d00e62a540a7c049008a0a14560868f134e00cc0a488c1003e0bac2a285e113c2052e1218aa2826305b402c40e382c2053c0ca409b809201143418db90d1e026c09880e306ce01ae676850900d5038e2298049008a1a0c1cb82b10966038c084cbd30501026e1428db901362cfc1f58109029506566dc8a5e82c305840c6c669009105ee426808702f5062e29e804882f720d442986a11075059607a860682c3058451a8a0100922b3444f801f00f225fc1e58a39146e0874350894282c327c40a7c0490273011418f40c39b0210d415e40bb810e020c4ed40898112346a054c04901220c741fa8d5c81370124022809b0cb502762368cd881370e7c1cb804908920aea031cd9b1469012604e806319160124061806305a2026c0c589e28137030c0c5896d11be027403182d10272058423d80930176026c347814f0186081433f818b025a322c0b289c90152279a0b2c9e9139624dc44980750d3d0586061818b11be04e4061896d013a02ec04d868f0186018c168812d1916058433f816502f601fc4e280a913a5062e6dc809c82f70594016812d02f505964f489d5139624dc03f869e82c300b404e80bb01361a3c061806305a204b464585c5024605840b2817b925a03bc4e380a903ba274a0b2c2790152008449a416193aa272c43e86a1126d04e6061809b0176018c04e846500960d9412086ab014a0e2c113868f0b8625b409c88e111c6231c27188288273048c4968bb3108d030e0318c8b013a030c024c3a70092306c09c83670d1e36e41f483888187030c062809c8187027404d81610d1e030c03182d102ca11ec30a8093085e081412383db070219fc0a781b11106140448d416580fa027405d809b02c21a3c061806305a205941c0867f02f6263c4d7899b123607a412480f1083105ee03182d10176026c061816102ca0e0404e868f0cfe01f407a854d0b2a062c5548a651b1e29fa0b2c09d0136058434780c300c60b442e28165131e220c4cd891b005e15820b2c06305a202ec04d80c302c2027434785c502ca36e403e802d02f6062e538818b012905ee0d0824902f606cc1158aa482cb01f455489af14ca21f453f802d01ea152c6c741618136030c03182d1013a1194025836504821aac052838b044e1a3c2e185e50ce5026e031809d08c20e9435283671b720fa404d827317f6194a061c09d018a02740b0868f00c60b44061847b0c2a024c2178205048e0e040a783db0cfa06c448b85011101053e0ec81ca818701f404e80bb02c21a3c061814f070219fc4cb816504920f0c078891682cb24843358990829f030c04e80bb02c21a3c031803f0b8a265c4d48d770b422ad44c58c0b035e04c42b240c380c60b440b0820300fa02ec04e868f191600b4061814f02ca06340f6867f0129063607a809d0d1e19fc5298d75045629d20b2c17f01ea00b403e867f02ca07b40ee86ad0a46216a0b2c0f514aa2a041158d74818705fc03182d102c2080c05d812d013a1a3c64585c51b72030c0b281ed0e62149c55041659b720594529822b1541059607a8a53094e35d2061c0f5005a)) (q (ReplayFast.packedGroup 6 0xf6c04a830b03da352c4228da5058209b409282a8826f110c08c830b03da105424e8d4b092e019c08389b0823320ac46d82c119b5043e13d8443186e0604087811907b6048404a830b03da352c42282c11a2e2fe415485d3024a09dc20a89b1048e32d204ac4431056236c1608165049203d404a8bf90c6217ea090c83b12ca23341858d7715e6345a08cc44304f6173409b846d13760464478410f830209ec09083db12fe043c47b867b138106064e188f90cf62622090c5cd08da29144dd88f10412290a066c057024203320aac29d007504861448186819b015c02e82a1019a0a6401d40cd8d4e0484107897f019a0f6c087819b0b1a27da087c527137203d41248ca71729033604886a7024225fc10782a106d20dac2e6810f078a11b41da8a43137610b4293808301ea0254124818d03ce033209bc5cd08da2602090c20f131221644e182c1010617bc07a85ff13f20e4c021810714a1017602b828905420174000801b004204844268d41127e2b144758273048e180c01d4121803e006c02b828905ca04ec0908ae70b7a14446d2830d114e082445441218b1e072442288570c82082442c405d943a048408f80570b7a0b64152813b0a2204b402e82c5040609e40aa81eb058e04dc0c084bd03790b1664582c511dd017664588f9058a01743248162858b08cc5c4821907160b1216cc1a3024108164d880f1127106362a081dd0c6613f44f983db08da173202ec9f9006e0172090c0570542048401d418183d6322c29382050e62236c0af828a82ab26c4472820913ed04de0c08137040a236c07888c8826f26c40c688e48243011c1198c8b171204dc1cd817302a901764fc89c3129207ac04180f1058d015e51b8a2900ba015c5008121010e050214ec03d020d048615081210075058e14e89f88243058c63c8079143a00f4090416392f600f40b142b78bbe2fd2115c8e5158a22520b1c0a5113e01e40a0cc7912fd01765148a010456015c04382d9137203e432883e3056e17742f18cc9046e139c2b585870436091c0b1816b02fa0c9402e89391a5605041b9810a85b30c0c18789b918ae28ea16bc6850b610a46181838d000e23e4018834315d908ae50e8a0105420b7c150822b01f203cc01d82ed124508ae02b85bd1b3e16f411581a305210a9603f807910d50a4651d88ef00620682146c03106162df2115c083045509ce18581ed17420ebc20a41a18a82174c1c682ab05222f0a02bc1a1145a145c02b8853005626f4024c0490489015e0d08a2d1406015c4c182731379015e0d088530582145c5168a03054226f404180f90076011c01584070bfe15641c5838d00ae29220d0ca0103420c0c043828d041e26e434085b1109e25f407a8070851b06844dc828d13720a94427816310910a964dc8087060601c468b80f90ba217a44f7428d810e1a044288303005601c42d882f11965096e181823d810e2fe414682d6834308f40d08a1b109a02ec4bd801b05b10686107825b109e10f44be89b70582020c07a81a10bfe23b41c98a31053227bc06a809f14650a66021810684b70a9412d801b0c6a072414c884484b7110c17a80f9042e096c14c82c110550bd6422896505b30b0412d42a5841e163416c801b05820a94041825b12ea03e40ee42a5858225944d8838f09ea07ac15289bf06e6089c34b892285b320ec4228273810631e211ec23d143621344dc80bb0056006c16080f905b217fc20388eb07160e342ac8041144a015c0ee89ec847b0b9c1398443047a213c476843d136e0b0418581ed18460aa40d085cf02ba0cf211ec27310a208f407c80f311b6248c17689b10d2a26fa11ec2c10036110c11e8bf90616077447242f184661a5c51742ed84661a5c4df423d861e08f41c68a3a847b0b0401585ff010626e202bc23d00ae19e2173c28705cb024456342d9861601fc61184c50b9e03cc2d1893f0c7e0b6451142178c6a20ec46682c1042d08e6113823885c70a842c6803a85bf0c3c01d42d9848e10da163c407156a0e7420c42c5848e105215ec3c9010e0c0c6b485e7043a212449c82bb175908761818d690bbe2ad42cd8bbb04390aee5ec8974841b021c1e485ad06da2acc2e785a3038a07ac4248975041a24e215bc30318ae058c4fb42b3800e23e2158c24909b90a7624e88f885330c2c0f684a2852f0064331427b806200d44664279806200dc4724273806200ac415426d802e0d6212ccbc91371094e03c889a8497315c4dc42439136001c45342418bea2e8a11cc38d0d3908ae03c8886843b07ac5564217861601fc262420f805600d441d420986160efa0c6c03106160efc4fc818d1291081613b861303c70c2c2d741b1806e34b20c0c9f7128e281c4e088a7149200dc0c040ad938235dc47b40758c520d72026c07706a500ee507803b143a27c402680d508e60a1c5908a3b00ea02b451e88ef012213945618a3907b6214421b8225075a091c19c850f0b9d02b651d838d146a00dc51c86951402024c2f589b9113e03e46d14075964228ec1c68a35006e11cc03a88ef1286024417a80f319be227c69c89b880eb2c8451d838d146a00dc4a180f306e600845768bc305fe01d42e0889e80cf294412489c0809b28a44f88037137206c447784e508760c8c1ed83e907de28d451c8b2105ea013444f80ad06ea037c1b389431aa6) (ReplayFast.packedGroup 6 0x13c15080530075015e0ea85551b25014e1448052806b00440018001000e0a240278b63006a2f840c4853f148100d6027800705122d8c274806c8023001c02782a1006a195407f82510c4e30f464589b9065e01cc045812d002209ec06986270caa23ac06789ed1a5e25ea008c007009e00d432a8627025a03fc045807305420cbc17e82271372322c61e825108f208cc2eb82791b82055c008840711d635c44f64035800e035c01a805704f626e404285750021015e06b80350606001c027813b191626e404280570962177c2f38abb156a182468b805d04f22bc4008825d071604541088c8d040a18944644115905621240f1885680bb08cc126821880af021447c8031002203c402b403581ae001c08a805d137212c42f3897f006a2f7a02ec303131200d44dc808517be017208ac04f011e001c1448ac680af015c4a4405d851201745d7885905d62b1445440df879e136a02bc057149d035e0b18a1c81a715f42d6811502ad033e32a8627025a03fc03982510af2180c5128b8312f5025e1448134812b07bc0d98095070d014e340803d081216fc6a04041877624e2008c30305a615ec08c4007946e28a40aa8163009e0104003865501fe0484096827b00e6022c4dc838f0b72025c6a040078082058c0278007137226d40298cff12f6260416b846f002206c2029c04f05420c0c0968d0d0075001e06f8035071e04946c589b5027a014c6c4824319d6001a020c163009e0a8408f812101a60c3c2738247137226d416f8303159e02142f1858702d605f4020827905ad010611b808f008204fc0fb83ab019e035a069c11f024204dc069812d02be00c40bd89b8826f047c0908165137226d409b817302f600dc4f68c5713ed05ee57582d7144905ce029803713f104de08f8121026e001a0b2c11f02420c0c5138a25071a26e44da8b9b182e17c4123861b047208620b1c4e9009d057e513829114a105761a18bca82b709bc2cb8886800f29145218007143d048631389b905fa089c32a812102b608dc4bd88cd12ea1234328415b825a056c62b865113ee123447b415b91d627b41fe8a248243189c4dc82510af2180c090415581f226e209ec9b9136a01dc2cc4137849a3652029ca5100a6289a09ac04316bd04b6181830b11d5049652886af144904864c38d9112f504661468b7d060623aa069c0d311ed037e4be89871312001c4bd40d3856623aa04bc3e3159501c613b832d0ba6136202ec5d31a2d015e34b8327026a037a027ca371402015c02e80710232013c04b81ed06060b4c4dc8c8b05420cbc4bf8d2702fe091c179872c812f26e413d88cd01ea04dc1a3843311e9025657b828f056d013e038811904f6017404380570b5a025c027809513ea0df469582bb04b5025610e8bd50939013e069827b010e16b446688e511ea02541be804f0d42232204bc27b010e0c0c09081ed012e0a7411a86810432096c1238415174204944bf409783da0c0c04b81ed0606262452883d30b9e2c8c0ad412184f616b4466811b19ce08d42318491098223d208dc5ad05420b4c1978303025a062c47b83930f86150c1b188f505362dac17088c882330a8402e82d300e20cbc18180571372322c33082c5040609e447281ed0e5a046409b8be31a5612f451c411982be05741ea40d393f2058c5ea821c812b09e447b809511c9025e58089b880e3017402b809700e204641448ac501a634ec00f84331149034e4dc8575010e034c2be411985122b1404381190362046c0908136823719bc0d8808712ea21fc10e82eb07b604f208cc289158a0c0c14c897f006a046c0ea811905dd046e08d8137810e0c0c5be8bd5040d048669d801f03122292069c03512fd01c6107808700e2006c5f0818910a901c610780d3010e01c40c48a3880e3083c038830305a60af415d817b07b607ac160836b0c3a0e2c1138da7041901c6043807103ba2122069c20f0512010c069825b023719bc4bf4119819a26e2087cacb072625fa069cac10b1d025e02e80570542025c06989b90cc227c2069c289158a08cc11d81e10466086435b845300820b4c0b98c8b04c62dcc6708b8918ba0e8c069832b06820d142438a34812f015c02e808705a604644dc8661021e0f245f1857d040a025c4fa410f8512180c123865705a6043c04b8a38821f043c4dc411982760c0c08c89b90cc227e406689f682330104119821904c606ec670410f860628d408783db1ad2178c4a185870395043e235836b06d2046c28284171a01033629383e70561025618181eb043a2f5424b405d943a017402b80950002000c00f82e3019a190462a8c370afe0c3443f838b02fe0c2c0f68b350559033615082e30d02007c0008289021e07b4066813702320e2c1c9836b06ce0f6c2688120823310541248118826f07544e1808d0c0a2e5c4fc40cd85120a84066887e821f0a24150830d019b02345cb803a812b015c066809508ee0fd462a838b026e23ba04ac0cd00ae017413d809505420604477830b021e352c08c838b07260dac1b38121938210c401d411983da0c2c24e849713620a744e0410f83020a844b2820902aa261a04ac05d019a09ec02b8443021e025423b83f518aa0e2c0908119026f1054123827c8243110c41d8965119a085c160830b03da10540ae82a8812b003c13d84430302048409b838b06d6))) (q (q (ReplayFast.packedGroup 6 0x319a092c0f50ced030654880c108d22a3a090c24902410016002800100eb01d415541218722360a08dc047046615a2071c081005a03dc0714119809631ca08ac39104bd0276504809d13f9044e3448a1e821f287404e8a3c820b0c14018823c820701b444b40fd814a221a07dc9770a72281a06bc0f7076d0336143845f163102b61858d16813f0c1430c409d860a2e3204dc07d0481025617588a0811f000c4a2407b8006284a032c003146d00d65a5803480bb0db40a9850a80af0e3429d40418006292a01aca290082023c032809b136a26e41fd8465159a010c0428107018628f404a8a0108ca17f42c580f9049201ec0f385a902d600d4453898700ae049c69c403581f200d44c1805d1145025604780650136025203dcc1d059215442fe807a813714f4047c0430b1a041c020809b0402117c63182331372027c04e89fb1416285c4bc80bb0c56023a04ec0ad13fa02744bb40ad8176050204fca271432262404ecd8b0ccd026e0038a0e812b0254510408f8836128417f8525077a2842042c0850cb101ee5128527144101761c8805785d601ec19a4041815a114c20e403587ce092429380cd09120bfc2478c4518ca1f1a013c3030199004631d836880070044005848b0006283a008ca290916014c00880271372010432a828500ba00d41f18056806b00d450e405d8022009c01a89b90082195450e805d01f6022c07f405d813e23ba020c48b00a6009c00889b90caa013c472893900820c2468c404f88f22d02020c0350022122c04e8052806b004431380278022122c0298285011e009c01a89b9136a0104027805791de08fc04f817f1a76155424d404f832e2f8402785b106120172020ca1d006b26e4245805300220a1451e83e50d52118430a8a3b048e2e3c31885f71926250a013c48b011e00440298285006a26e40428057004e368404d4027891600d416989b9011e32cc4da801100a60a14013804101f6012c20440279372021406b84650096167c3118671004e037602584650b5208cc0d58bfd1a05035e42480ed11c9004651480111401027e184802f0b61004606e809f0022287406b88ee81bb122c029828501ba027c50e8ac51286227c1b982eb04b10376500809f00222874043894310a200a414b401193e2122c02980630021035e1848665065902f607688568173021c129409f8916004406a89f10916014c0378010806b023c0088053143a0a9c04f80b9009603745f289b112ea00d406b40b9854e027c05c80bd11ca25d401a8d2b01af0ca466a40bd87ca024c23d8c4f05ba079c17f80c1017a23bc56c8387084a158c3088b7a81830a1463e40bd921e261c5bd8b8b192502e6049847b124626c44b28c4f05ba0dcc0f382ff020e27042ab8b8b16f5027e1b289f8811f0044029809f137202e450e80c1011e02f42308a3b06c225fa05ec2850d51023e0478285158d02e6029801113e21194056c22d03e5027614289ed08ca027204fc0450b7d02766048a1e802328a450080ad0022110c04f805313e202744a180f3004200bc1e3409f929223e44fc80f3005e00840ee409d919203cc0f5844311b60f9467282490592169c292818b0b1217dc1d4816917462334081809e80af27e449c803511ca03cc0a3404f80ae0dc2008c0ad00a6027450082d3136a26e402280b9050a02f408f81050492013c23085fd0b1615446728939006a34ac57482450456004205ec045018202f4027c249022627dc01a804e818325241b98bc905d62b3445440bd88c203f42fe89750aa2339204ec0ad1402014c05e80c108c204144f8809d127e26e4010809e813b011404e80d7013e26ea082c9491386020c0108104818327c451e80c11382109404f40bd80a6043c23080fd017a25ea087c9f1147a043c4dc8113851628ea087c3db136a0f9432f846d137500460088848820b252435089f881830e4426940bd813a2602056c053017a0b4c08789b51402012c23280c1020e26e42fe8551020a02b45284105820a0e441bf88f8821f02f402989b9159a026a082c249050503064dc80f90096041c0678989130e09240a740bd80a602f406088eb144e27f44dc89b500fa07b412482c909a21224292897b0752289206bc0a51a750306060805281a7110c4c488cd12ca35fc4c340cf814216a205ec053012b012c083853d144e27f451289b9136a092429382c90506079c2d4897a80db00f4052404f809e2e8a035c00b141d01765f088eb1056232402b83730489015e012802911c9014e0078a0e809f17cc3168b8e806b0dcc49c40279a9e2332008c029004e25d2007ca370007001c02780110002000c01a8053060616b402b82fd01fe30f4113800f011634ec2c7830d02262d2c035819903de06bc69f861c80af014c01a801100060004003804f00ba015c4dc806d09622bc42ef838b156a02540c480bd020a089c4f88ae111e902f600380110006014c0008035009e017402b89b900da2bc4067897f017a046a067c975072627da04acd2b068e02f424d406d8606000c47c89f9012a262202bc04f000e004401a805300ba0004144813b00ae322c4dc83e715e20e2c036821103922f8c2dd8d7a80db34ac1a385bb0849017600180010b5a0a2402e806d13720f9c578838b06d610c40678da1021e0bba067c635072635ea036c1d51b42364a029c011000e) (ReplayFast.packedGroup 6 0x2a7206ec0f1194d036e22d82310a66316a06bc01f004221ea06ac01f004221da069c01f004221d2067c1a30091030e5438515150902ae05580c28197020c19040c984920f9c13f40c388b633bc296840d0a56037c1c140c181e60bac037c373095e01ba05ecba313b502ce2b68ade81570a2458e409b8136045a052c4b90696113428f8c2e813f065c15a409d9b7229ca012c0370049026e6cb811c8133026405285c1019631d204cc2cf0b8231d419984f8812701e400f8ca4810b01e40e04081806e2b8c0ce822703ce09d203ec0370066234a036c02f00d901c604285ab13b501be1f08ad480db00dc2ec4067806606da032c00b03090126024812c80c7002c633404d81e20132024c07d024500d62268410805b00d400340258d0a0122009c8ef004a28a40168013141e1a8c03280630d4628e40338251086d019e06a802f0b8e1a5c1128227137228fc55c806d13f9018e51c86a300c600bc0338003008225144de83cd06e60142033c697044e01c4033806f15c216542fb81c7137101c651b89b901f235d2037c2850a2e007c01f8d1280db2b84598829280cf0a146c9851b03a9018e3518a3900c6000c0208945140603cc1e681e900fe00bc20c82491379018e34a8a0080a303e404d4013804a28a40168a3900a2018c009806702aa0c141258a07020a1a54212406780ce09444dc8437084a18da033c3050495004e0288063001e28e4296801307b61ac451a40138a5a116c2388081060a0b4c15082db166e177c1c58ab50025018e0aa8a3d01020c140ae40518542001c01d40258016283c0288025140228d400784711472094428a852f0a0d0146003800b0076020416980311372043c2f3825d147210144a1402d800e27c2012c0070016283c005803b13e2006e1828070800f23bc00d8007005a018c50680510049018e016806a80a30a1422e8c0f145500b6016800f08be1adc4bf402d801e006c016805100c6033409389fc80c7014408f800f05a60c1409389b901f6173c2f08b4b01390146028800f08be0c144dc80f502fe018c340803d0d56089c2018b4b14a2019c2a44063860a0ca42e985391475014600780cd022500b60038a288037001c00d88ed001623a40078289197623c200dc30f000e006c016804f92fa002c4bc402d803608d42318007005a013c005821900f61a2c1338c5a809f0c44506402d8036001c20f802d13fe002c4fd402d996e006c003802d0016033450c89b3053a282c3408440805b32dc11a84cd141a28cc4db82d1018203245ff401b80a2003a003c01b061e001c4668107053a012c41588e909ea23d41b9868b1191001e0168357000e041c025807b0d162852016c04f005a0a7434080d700c5014611a846303fe0144088406396422872027c30f12fd00b6083804b141d006e4778357004a006c01689c10416261c5a5807d14a2176c1f28247049210fc50382ef08ea07d404581ce805b117c50b828505a228944dc820b130e2c541f1804b050a294407182ef0bfa10242c58a0700ce2d5200dc35700da009400d802d169626e403e8357136a362c21f402d88be26e41c686b7013e25ea00dc357169601b4012845f1372006c016804f0d02075c031806f0d0a25ea037c45f137208cc037404f86ae01b45a58025137203e400d89b50126082c027897881270d5c0368b4b0036009422f89b903ae018c037823312fd01be0d681e7141e28f41a68a1c80c7075c4dc89fd13f625dc31180bd01b900b608d897e803701b44dc80f900fa2d2c1fd89b5004a117c08f802d072205fc2c98aaf0be217cc57b856f0b0a04cc0958b5502ce089c114824704ae3104031804b03062ffc39e81e7070e02fc17f8099003604640b784450e76335c34b8d0a80db03340124063936627ec0908a18809f25ec2d2883a804b23bc0078a0f145228dc0128465007a000c05e8183009e01b44dc8063144a281c4c383e303da0b52031c9b908ca00f44bf817f00c6030c4da83fb0e7e149c51e406d809e009400180bd173201cc232803d00da01bc50382ef0156261a037c02500da013c5cc8073007a01bc049810303aa07b46be801f01f9024e0278025000602f45cc807308ca00f450080ab01a5013e0128003017a2e640398465050a00f402780930812030c4da83fb137203e44bf80b3005a2894177859e817b00f41198d050b5102ce0c1897f02fe164c39f852703a900960078025141a284c03d884b0d0226cc5e6807d01da373450585a7169a27ec0f68abf048e10dc50a402588ca033c4dc80b3145a213c50d8681004a02f435b897c817b0c2403e81251aa228cc02789fe816702cc11981bb0ba902ce06789b900fa02f442989831492288428b83e3016502f64dc804b08ca02f406d82270d5502f65128d7b0179036e340811512f603b441d40cf819e036c4de88531306292451685170722097c1dc8a47044e1a5c04740db809602940ad858f06ca28040f680f7136e25f444e884f01ea05fc01680db1a52101a07bc04b014a163c0ad8465015632e406940ab83da000c052802d0b3a03dc322861308320bec12384371972019c2c98493114a074c4df859d0bf2155c07b82fb04aa07b46a581a901560f7c18087fb04520dba093cb4b024d04b62f288dc824f117c35b800b03ea11d4093810106ce13dc601842b18a5049e005836b037e)) (q (ReplayFast.packedGroup 6 0x1c466081df035e022412780d90a5e14341ed8b7f00fa00440cf85950bee016454c407181be00241e58c8f01761a3c008838508d6093c06c852f050208641d98507044e09a428c8177085212942408191035e2a6422a8071006e00cc4cf4071833e30cc2ca80d5173a21c2017c02f0066235a037c56500de01a202cc68f19262582014c0df00b200a202ec0f301f224ca024c95d01e22772014ca73009200a4019800901b22102024c04d00e21a3c33e804901320182024c0e30091016602c8cc08093037c1e5807f009a002406f868f032e027c02e89db056a086c024409f8d1e002402680710cfa036422a85410bf2258464983e313c1026607980a2812700bc468409181de25aa046c24f0462084a004c009011a088c6658b790126093461a84ec811b002454e846f03b61214052824d03f232fa042c02910c90206227815080df2da407340099b720022006c09918ea077c2368acd012100265398db9010201bc0048085001a2b340468b990d1e19fc0798129120502460d380ea810b00240068099153900366dc800c80ff00dc014885e801b0204037800d0012068c079868f1206035c094400d81021a3c33e806f00120034042807f005e00a429e8832810b14f403c407f81e6153416880af153d01e603f80ca80db0a1c1e0406183ba2a7a00bc837002e21da006c09f0d1e2584030800900de1a3c33e806d01e604a40068907010a21ba006c06f01e60184004868f0cfa086c036828701222b1c00680851181003607980b100f200342b583730216219c0a189ac8163209445c818f1105028e07c892c80c3020403780f3001201b4051812900c22c84239854112062a84048840b150d01b601b883f05ce01b2051c01d0032208a049c44b079e148464c406f9b720132028c08300f22232004cdb914e636e4347804d001201bc049850b159a256c54b8901004200bc02889da812701bc004804d01022b341b980f30042024c094890a8127108c017890280df2a54026868f00de258203bc29f17ce0d6a037caa301822302004c04d00ee2a54040837301e600840498a8d00de108c174802f00522a2447e800910c1024e01080f306e6021c01b8ca5084615342fc80af06ba2a9c06d8aaa80ef0134347807712b61a3c02680770a1603cc5418a97117a024c2fc80bc80ef1a3c4b0837301e6008403b8a8d118a206440d803701260bac2ae85cb053e0f7404381a1047a2f0c63c817880ef008407983730182108c01b88ba809b004454c404992b622f401ac0b300990046008803513c2088c66589de8023002c04580350022094417e8c3d0446099454e4011806a0044144868f00ee2d8c6dc8961006e03c446080491a720ae42e98a951a8e240a03bc0110d1e19f403b8db901031a3c4b040779b7200dc040807705822192040c0111181012630a842f048e100201ac09d1b72278405180351b721a3c04089610d1e00446dc80d7006e020c07880dd0a8e174c2f3856d118201241c582ad05fe02d40588a94816b36e401b81dd153e11c400888c107620f6c14040b187ea031c20780fa81031a3c0088db901ae25840088db9006e230406e82c30bce169c0408aa3152a358c0d1890281030bac0a5407780ee03c402685ff0ada0e2c02440738d66131a024c16d01e20d9c1b5836d07b6043428e8500806b0044347800b1b7200d46db821b0102299c4e880370512012433e885d12aa22cc16080f1009a05b42ff856d07160afc086404980e62b1c02440818102028e005808b9b722a1a040cdb913c21a3c6dc808101e22582040c083006e00d4008868f0cfa01640c881d1038608bc6d34059832e06e201acdb900221a3c6db821b006a01644e88077116501664aa89d1133a217409888b2806b36dc10d8db900221a3c0058035072a276400588b712b2267c0b6805910c100d60088db9006a01860418079112100d606f8db7043636e4347803500c224cc077897280c303d4078891c806b00dc008868f0cfa0a240ee89a713c200dc33e84070ade258401a88670262230a01accbb154204bc432401b81de24a2008c01109d202da008cdb905121a3c071801b0aaa076404580ff0162004415c80f701ca02d41cc83a10145006e0718db90d1e006c09d80c31982077c00880d900c1006e14480e3158a322c00d8db900161a3c0cb80fd018633040ef81af002200d407b8063167e11ac12783f108ce0864070852f04d2133c28384a503ca02d40398081129e27344c980bf14d1020601b8955010200842a540359b720a2465d8c8f057203b401a814881fb12ac07780f5124d036611781448187006c6dc8a78816f36e4539801b8036002c04c80de80370a240718ac51b72002c347819701fa037c66081df035e0044030846b167e093c140846704320fc4297822f04d2038428384cf094a079405b80d90036030a05fc02100cd006e10c822f191602ec01b80810b2a158c48181e9003602fc4ed817f1341018664582b901ee0e8c1cd822f00c20be405b40fd9b720a24347813b191e0ae406f83990742077c65d82f9002203b405b84531b86121201ac0350a3d0046658801081ef018c00581010571018e1b48cf300c5038600580e081db0ae400580f7020208c41cc80ec81ef0da467983c501ee018a07dccf706d503de11880ed89de1242071c19701be06e466040df9b72) (ReplayFast.packedGroup 6 0x5822d00160004008800317d22a72001cbe900060094003800d0cfe0e1400b800f059a0054002801300aa19b40e64005801200144328a9f0ba602b200bc3cb000611940258bff00da09c401f803118b60b2c0194011801604e40058001045a001c0068035002e2fa400780191a6621945508055002100660018a98802f2fa400ac00312c203cc54c4013800634cc54c4011805601d2006c00d01bd001e003801d1539001e003822102ea2c4404d400d836a3304006400b801600060018037000200260088019001205840094011813a2802007c0210116003a006c00d0029003e001804c801b000c0168039036a07f4670400b80120652003c003005a08842894003800e000c06f4007946a000e003800b00061a24014800e8007002c6dc8003000227c2005c00b006a000c0008a5e8017000c0008a5f0016000c0038043154203342c68aa313c22a7c104802480172a540018001000e010c1448a5f1542073455189e1004e2a7a001c00300a6294c34480030016297c00180508017001c0078053005229ca001c0530005001e00f80490016003400380170021003600d800b009200a4006803a803701240058689006a010c169801b0d1e00a40ef8b110082011c62186b68037012400b8007001600461448ac080170124005822d0429002e024800b002200a400e805700f50046029804503c2014c5a381d1001600bc01e868f045a2d2412381a504c600446de8ce10036008c0e1805c808b010c020800b00a60a24022868f039a2dd40088c430d6e006c1168b490d56091c1ff8023004a299c1e18a8a808f010c07b4045808e117c0224047802e0a8a022c0430082310a01ac107046a339c01a80168077002c541402f808a00bc0058a0b00522a0a017c00b0b1a004c645868f00b600540178233008e01645c4839b007500be00580130d1e00bc012806307b6013c4b083791175013e1ab804f0052269a02ec0530016299a021cb4b0085015643282c1150d010e235828900aa1164004805d14be1454111804317d1017602a800914be054c28a822300e5015602a8b4b13e1016e231806c80b310b41d1855280af36e402b86891469015e4f8805580a60004500405380320024005805300320024009824d03f5007e004806a803300646dc80190152007c54e4033889e00ca00cc019015101466dc89f0809b00b44f540498016295a022c00b13ad010e26a84c680832dbc6628368802f010c00340118022005a01fc26b02e100f604385b2807736c41da4037805a27c201ac223014e099c10c403398e22fdc032403199f2012c2328c810662111c61d8c70805f001c014c22d17d1005600a81b5014236f200ac1b5007a144c1108014804b0314003401f849a07c465f4019805a025c003401580d2159404080e8800b00c4624400380122802000c0050012004c0228285180200240098005002a00945668009143a00640048003086e091c00081eb038a169c568889f05d633a44dc4001803200240018225000210dc12380b900260114451801f05d60f8425685dd0bc62c4c2e48ae50c5e13ec03b4003850a000c04788a3144203040208a3f16262cfa00fc0091496171c51f40018012000400f88a3157226e2012c0150012004c0028acd001211741428025181e287a012c00900262ea41c5845d050a303c04a860f137100560048015000b0014010401b8036244c0788968803703d400d40218012283a002c009032e00a400c803b000a007634b8261086d00160438009001e11a401b801d02a614541b680ab004a00140178a28800b00842128295000a2502012c00f08d2054c28a80ab06da0a241ba89430d6626e4263821b006a042444f82f700bd007600e8024805f250c51d80f303410096004802f004a26e2017c00914510076004800f00aa250c51d8a3d005e007444f402f8012250c0098289010e2b144288beb0cae25fa014c0091469007606489b88033002451c40118032007441040098012037c6dc835501be00a4008800d80b60032008c0090052037c23580110d1e00bc02480d90066115401f847d01a6033c0d1828107b6024c669403f8012037c06c868f08aa01b40d18c8f032e119c0ac803f00b201ba019c0090092036401480110d1e0cec026847d019e22bc4e78951132a00cc01a821b032606bc046806714dd013600480d9002201c4008800900a20364017868f067601e4026404994e60124347805d010a015c041888e80af1a3c33e802f00c10126017801114da1a3c33e801100a20214024805680f3087c048892a80af0044026c1c1153500be004802901be11ac008868f05a200bc06c804d08fa034c07e80cf14da068c03e833f0501013600480df01b22c84168846b0d1e013422a81a300fa093c140821907b6089c0ac80790a82015c2fc8d0f06bd015e2a685410b2a18842fc8bbd00ae2422017c02f01b2002202cc1af07ae240a017c02905a2004406f8b2107660024166868f070a2c84235824f050213ac0a6821907e60fb41ec8451062612d425f402994e6002406f802901122c4406c8059009a093c23580110502086413485d70a320fdc21480d1005e1a3c157807e811300a402c868f0012013406c80d700fe00cc4d3407f8d1e115405d806080e300cc4d1405981be0024235868f0796)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18761 : (runProg 6 (evenMask 217) (s18761,get4 s18761 0) p18761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h73 h77 h89 h95 h98 h116 h121
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u31 := (R u95 Z1572 95)
  have u32 := Z1625
  have u96 := Z1626
  have u94 := (R u96 (R u95 Z1643 95) 96)
  have u92 := (R u96 (R u95 Z1644 95) 96)
  have u88 := (R u96 (R u95 Z1645 95) 96)
  have u80 := (R u96 (R u95 Z1646 95) 96)
  have u128 := (R u96 (R u95 Z1647 95) 96)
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
  have good : Claims4 f s18761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6425 u52 52) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R (R (R Z7506 u18 18) u52 52) u116 116),Z1193,Z1193⟩,(R u48 Z2349 48),Z3760⟩,⟨⟨(R u1 Z207 1),(R (R Z6926 u52 52) u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1640 32),Z7687,(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2775,Z4769⟩,⟨⟨Z475,(R Z7149 u58 58),Z475,Z475⟩,Z1987,Z3141,Z5066⟩,⟨⟨Z768,(R (R Z7315 u18 18) u54 54),Z768,Z768⟩,(R Z2183 u98 98),Z3441,Z5455⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6722,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u89 Z1341 89),(R Z7542 u18 18),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u48 Z2406 48),Z3856⟩,⟨⟨Z268,(R (R Z6954 u18 18) u54 54),Z268,Z268⟩,⟨Z1765,(R (R (R Z7840 u52 52) u58 58) u116 116),Z1765,Z1765⟩,Z2834,Z4861⟩,⟨⟨Z519,Z7187,Z519,Z519⟩,Z2018,(R (R Z3208 u94 94) u128 128),Z5212⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7374 u58 58),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2227,Z3519,Z5599⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6776 u58 58),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1424 32),(R (R (R Z7558 u18 18) u54 54) u58 58),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2469 48),Z3884⟩,⟨⟨Z322,(R (R (R Z7024 u52 52) u58 58) u116 116),Z322,Z322⟩,(R u34 Z1822 34),Z2988,Z4945⟩,⟨⟨Z565,(R Z7208 u18 18),Z565,Z565⟩,(R u112 Z2058 112),Z3319,Z5309⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R Z7409 u18 18) u77 77),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R u48 Z2255 48),Z3617,Z5822⟩⟩,⟨⟨⟨Z184,(R Z6853 u58 58),Z184,Z184⟩,⟨(R u96 (R u95 Z1599 95) 96),(R (R Z7621 u52 52) u116 116),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,(R u113 Z2615 113),Z4228⟩,⟨⟨Z380,(R Z7080 u77 77),Z380,Z380⟩,Z1918,(R Z3049 u121 121),Z5013⟩,⟨⟨Z634,(R (R (R Z7280 u52 52) u58 58) u116 116),Z634,Z634⟩,(R (R Z2109 u33 33) u57 57),Z3385,Z5384⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2312,Z3665,Z6197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1210 32),(R Z7511 u18 18),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2361 48),Z3820⟩,⟨⟨(R u65 Z221 65),(R Z6934 u77 77),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7788 u54 54) u58 58),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2785 u114 114),Z4774⟩,⟨⟨Z481,(R Z7170 u58 58),Z481,Z481⟩,Z1993,(R Z3154 u121 121),Z5072⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7319 u18 18),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2188 u98 98),Z3447,Z5465⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6733 u77 77),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1370,(R (R (R Z7546 u18 18) u52 52) u116 116),Z1370,Z1370⟩,(R u112 Z2429 112),Z3866⟩,⟨⟨Z282,(R Z6958 u18 18),Z282,Z282⟩,⟨(R (R Z1788 u33 33) u51 51),Z7851,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2839,Z4911⟩,⟨⟨Z533,(R Z7193 u77 77),Z533,Z533⟩,Z2022,(R Z3235 u31 31),Z5225⟩,⟨⟨(R Z985 u81 81),(R (R Z7387 u52 52) u116 116),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2231,Z3525,Z5610⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6793 u18 18),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1486,(R Z7562 u18 18),Z1486,Z1486⟩,(R u112 Z2474 112),Z4016⟩,⟨⟨Z330,(R Z7039 u18 18),Z330,Z330⟩,(R (R Z1865 u98 98) u116 116),(R (R Z2996 u114 114) u121 121),Z4959⟩,⟨⟨Z593,(R Z7214 u18 18),Z593,Z593⟩,(R u112 Z2067 112),Z3324,Z5330⟩,⟨⟨(R Z1090 u81 81),(R (R Z7420 u58 58) u77 77),(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u112 Z2274 112),Z3632,Z6037⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6886 u77 77),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 (R u95 Z1603 95) 96),Z7658,(R u96 (R u95 Z1603 95) 96),(R u96 (R u95 Z1603 95) 96)⟩,(R u113 Z2708 113),Z4432⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z7086 u18 18),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1924,(R (R Z3099 u116 116) u128 128),Z5023⟩,⟨⟨Z643,(R Z7298 u77 77),Z643,Z643⟩,(R (R Z2134 u73 73) u121 121),Z3397,Z5397⟩,⟨⟨Z1160,(R Z7488 u77 77),Z1160,Z1160⟩,Z2326,Z3683,Z6261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6625,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7534 u18 18) u54 54),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u112 Z2377 112),Z3824⟩,⟨⟨(R u65 Z233 65),(R (R Z6943 u58 58) u77 77),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z7801,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,Z2807,Z4779⟩,⟨⟨Z498,Z7176,Z498,Z498⟩,Z2004,(R Z3182 u54 54),Z5117⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7331,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2205,Z3501,Z5480⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6743 u54 54),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u95 (R u89 Z1399 89) 95),(R Z7550 u18 18),(R u95 (R u89 Z1399 89) 95),(R u95 (R u89 Z1399 89) 95)⟩,(R u112 Z2433 112),Z3871⟩,⟨⟨(R Z294 u66 66),(R (R Z6976 u52 52) u116 116),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1799,(R Z2865 u52 52),Z4928⟩,⟨⟨Z537,(R Z7198 u77 77),Z537,Z537⟩,Z2027,Z3254,Z5234⟩,⟨⟨(R Z1014 u52 52),(R (R Z7398 u18 18) u77 77),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2238,Z3564,Z5625⟩⟩,⟨⟨⟨Z158,(R (R (R Z6800 u18 18) u52 52) u116 116),Z158,Z158⟩,⟨(R u89 Z1510 89),(R Z7566 u18 18),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4096⟩,⟨⟨Z349,Z7056,Z349,Z349⟩,(R (R Z1870 u98 98) u116 116),(R (R Z3025 u51 51) u57 57),Z4978⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z7231,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u112 Z2074 112),Z3328,Z5343⟩,⟨⟨Z1095,(R (R Z7431 u58 58) u77 77),Z1095,Z1095⟩,(R u112 Z2281 112),Z3649,(R (R Z6077 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6901,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 (R u95 Z1607 95) 96),(R (R Z7674 u52 52) u116 116),(R u96 (R u95 Z1607 95) 96),(R u96 (R u95 Z1607 95) 96)⟩,(R u113 Z2718 113),Z4596⟩,⟨⟨(R u1 Z411 1),(R (R Z7090 u18 18) u54 54),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1958,Z3105,Z5041⟩,⟨⟨Z715,(R Z7303 u77 77),Z715,Z715⟩,(R u34 Z2141 34),Z3425,Z5421⟩,⟨⟨(R u95 Z1185 95),(R (R (R Z7495 u18 18) u52 52) u116 116),(R u95 Z1185 95),(R u95 Z1185 95)⟩,Z2333,Z3699,(R (R (R Z6325 u52 52) u77 77) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6705 u58 58),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7538 u18 18),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2387 112),Z3830⟩,⟨⟨Z258,(R Z6950 u18 18),Z258,Z258⟩,⟨(R u34 Z1730 34),(R (R (R Z7820 u52 52) u58 58) u116 116),(R u34 Z1730 34),(R u34 Z1730 34)⟩,Z2818,Z4803⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7183 u54 54),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z2010,Z3192,Z5140⟩,⟨⟨Z941,(R Z7338 u54 54),Z941,Z941⟩,Z2218,Z3510,Z5512⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6758 u52 52) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u95 Z1403 95),(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u48 Z2460 48),Z3880⟩,⟨⟨Z300,Z7005,Z300,Z300⟩,Z1814,(R (R (R Z2891 u88 88) u116 116) u128 128),Z4935⟩,⟨⟨(R Z560 u73 73),(R Z7202 u18 18),(R Z560 u73 73),(R Z560 u73 73)⟩,(R u48 Z2032 48),(R u48 (R u32 Z3280 32) 48),Z5261⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R (R Z7405 u18 18) u52 52) u77 77) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,Z2242,Z3613,Z5754⟩⟩,⟨⟨⟨Z172,(R Z6805 u18 18),Z172,Z172⟩,⟨(R u32 Z1530 32),(R (R Z7606 u52 52) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z4200⟩,⟨⟨Z353,Z7066,Z353,Z353⟩,(R (R Z1896 u33 33) u53 53),Z3044,Z4992⟩,⟨⟨Z624,(R Z7262 u58 58),Z624,Z624⟩,Z2084,Z3352,Z5374⟩,⟨⟨Z1127,(R (R Z7458 u58 58) u77 77),Z1127,Z1127⟩,Z2292,Z3658,(R Z6113 u18 18)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6910,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1636 32),(R (R Z7679 u54 54) u58 58),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2725 113),Z4741⟩,⟨⟨(R u1 Z424 1),(R Z7094 u18 18),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1970,Z3121,Z5062⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R Z7311 u18 18),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,Z2168,Z3433,Z5430⟩,⟨⟨(R u95 Z1189 95),(R Z7500 u18 18),(R u95 Z1189 95),(R u95 Z1189 95)⟩,(R Z2345 u77 77),Z3706,(R (R (R Z6377 u18 18) u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6427 u52 52) u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1197 u88 88),(R Z7508 u18 18),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u48 Z2350 48),Z3761⟩,⟨⟨(R u1 Z211 1),Z6928,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 (R Z1642 u31 31) 32),(R Z7773 u58 58),(R u32 (R Z1642 u31 31) 32),(R u32 (R Z1642 u31 31) 32)⟩,(R Z2781 u114 114),Z4770⟩,⟨⟨Z477,(R (R (R Z7160 u52 52) u58 58) u116 116),Z477,Z477⟩,Z1989,Z3145,Z5067⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z7316 u18 18),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z2184 u98 98),Z3443,Z5456⟩⟩,⟨⟨⟨Z88,(R (R Z6725 u52 52) u116 116),Z88,Z88⟩,⟨(R u89 Z1342 89),(R (R Z7543 u18 18) u58 58),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2407 48),Z3860⟩,⟨⟨Z275,(R Z6955 u18 18),Z275,Z275⟩,⟨Z1770,(R (R (R Z7841 u52 52) u58 58) u116 116),Z1770,Z1770⟩,Z2835,Z4867⟩,⟨⟨Z524,(R (R Z7188 u18 18) u77 77),Z524,Z524⟩,Z2019,(R (R Z3210 u94 94) u128 128),Z5213⟩,⟨⟨Z971,(R (R Z7377 u52 52) u116 116),Z971,Z971⟩,Z2228,Z3521,Z5601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6777,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1425 32),(R (R Z7559 u18 18) u54 54),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2471 48),Z3886⟩,⟨⟨Z323,(R Z7031 u58 58),Z323,Z323⟩,(R Z1843 u52 52),Z2991,Z4952⟩,⟨⟨Z567,(R (R (R Z7209 u18 18) u52 52) u116 116),Z567,Z567⟩,(R u112 Z2061 112),Z3320,Z5317⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R Z7410 u18 18) u77 77),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R u48 Z2260 48),Z3618,Z5827⟩⟩,⟨⟨⟨Z185,(R (R Z6870 u52 52) u116 116),Z185,Z185⟩,⟨(R u96 (R u95 Z1600 95) 96),(R (R Z7622 u52 52) u116 116),(R u96 (R u95 Z1600 95) 96),(R u96 (R u95 Z1600 95) 96)⟩,(R u113 Z2616 113),Z4276⟩,⟨⟨Z386,(R Z7081 u77 77),Z386,Z386⟩,Z1920,(R Z3051 u121 121),Z5014⟩,⟨⟨Z637,(R (R Z7284 u54 54) u58 58),Z637,Z637⟩,Z2110,Z3388,Z5385⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R Z7483 u58 58) u77 77),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2313,Z3666,(R (R Z6209 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6577 u52 52) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1212 32),(R Z7531 u18 18),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2363 48),Z3821⟩,⟨⟨(R u65 Z226 65),(R Z6937 u77 77),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u34 Z1723 34),(R Z7791 u58 58),(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2787,Z4775⟩,⟨⟨Z483,(R Z7171 u58 58),Z483,Z483⟩,Z1996,(R Z3156 u121 121),Z5093⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7326 u52 52) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2189,Z3449,Z5466⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6734 u18 18),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1380,(R (R Z7547 u18 18) u54 54),Z1380,Z1380⟩,(R u112 Z2430 112),Z3868⟩,⟨⟨Z287,Z6973,Z287,Z287⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7852 u58 58),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2840,Z4922⟩,⟨⟨Z534,(R Z7195 u77 77),Z534,Z534⟩,Z2024,(R Z3236 u31 31),Z5226⟩,⟨⟨(R Z986 u81 81),(R (R Z7389 u54 54) u58 58),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2234,Z3528,Z5616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6797 u18 18),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1488 u25 25) u31 31),(R Z7563 u18 18),(R (R Z1488 u25 25) u31 31),(R (R Z1488 u25 25) u31 31)⟩,(R u112 Z2477 112),Z4024⟩,⟨⟨Z333,(R Z7048 u54 54),Z333,Z333⟩,(R Z1866 u98 98),(R (R Z2997 u114 114) u121 121),Z4969⟩,⟨⟨Z600,Z7223,Z600,Z600⟩,(R u112 Z2070 112),Z3325,Z5331⟩,⟨⟨(R Z1091 u81 81),(R Z7422 u77 77),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u112 Z2275 112),Z3641,(R Z6041 u77 77)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z6887 u18 18),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 (R u95 Z1604 95) 96),(R (R Z7661 u52 52) u116 116),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,(R u113 Z2712 113),Z4444⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z7087 u18 18),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u34 Z1931 34),(R (R (R Z3100 u92 92) u116 116) u128 128),Z5028⟩,⟨⟨Z644,(R Z7300 u77 77),Z644,Z644⟩,(R (R Z2135 u73 73) u121 121),Z3412,Z5398⟩,⟨⟨Z1161,(R Z7492 u18 18),Z1161,Z1161⟩,Z2327,Z3684,(R (R Z6293 u18 18) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6641 u58 58),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z7535 u18 18),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u112 Z2378 112),Z3825⟩,⟨⟨(R u65 Z239 65),(R Z6945 u77 77),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u34 Z1727 34),(R (R (R Z7803 u52 52) u54 54) u116 116),(R u34 Z1727 34),(R u34 Z1727 34)⟩,(R (R Z2809 u51 51) u53 53),Z4781⟩,⟨⟨Z501,Z7179,Z501,Z501⟩,Z2006,(R (R Z3184 u54 54) u58 58),Z5118⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7334,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2209,Z3503,Z5481⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6745 u58 58),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 Z1400 89),(R Z7551 u18 18),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2434 112),Z3872⟩,⟨⟨(R Z296 u66 66),(R Z6979 u58 58),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1808,(R (R Z2866 u52 52) u54 54),Z4929⟩,⟨⟨Z538,(R (R Z7199 u58 58) u77 77),Z538,Z538⟩,Z2028,(R u95 Z3255 95),Z5258⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R (R Z7402 u18 18) u77 77),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,Z2239,Z3566,Z5637⟩⟩,⟨⟨⟨Z160,(R Z6802 u18 18),Z160,Z160⟩,⟨(R u32 Z1520 32),(R (R Z7572 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2511 113),Z4124⟩,⟨⟨Z350,Z7059,Z350,Z350⟩,Z1871,Z3032,Z4981⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z7234,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u112 Z2076 112),Z3333,Z5345⟩,⟨⟨Z1098,(R Z7432 u77 77),Z1098,Z1098⟩,(R u112 Z2285 112),Z3651,Z6097⟩⟩,⟨⟨⟨Z194,(R Z6903 u18 18),Z194,Z194⟩,⟨(R u96 (R u95 Z1608 95) 96),(R (R (R Z7675 u52 52) u58 58) u116 116),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,(R u113 Z2719 113),Z4604⟩,⟨⟨(R u1 Z415 1),(R Z7091 u18 18),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1959,Z3108,Z5057⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R (R Z7304 u58 58) u77 77),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,(R u34 Z2145 34),Z3427,Z5422⟩,⟨⟨Z1186,(R (R Z7496 u18 18) u54 54),Z1186,Z1186⟩,Z2335,Z3701,(R Z6349 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6707 u58 58),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1307,(R Z7539 u18 18),Z1307,Z1307⟩,(R u112 Z2388 112),Z3852⟩,⟨⟨Z262,(R Z6951 u18 18),Z262,Z262⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z7827 u58 58),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,Z2819,Z4825⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z7184,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z2014,Z3201,Z5141⟩,⟨⟨(R Z957 u17 17),Z7339,(R Z957 u17 17),(R Z957 u17 17)⟩,Z2219,Z3512,Z5514⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6765 u18 18),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u95 Z1404 95),(R (R (R Z7555 u18 18) u52 52) u116 116),(R u95 Z1404 95),(R u95 Z1404 95)⟩,(R u48 Z2464 48),Z3881⟩,⟨⟨Z309,(R Z7006 u58 58),Z309,Z309⟩,Z1815,(R (R (R Z2892 u88 88) u116 116) u128 128),Z4936⟩,⟨⟨(R Z561 u73 73),(R Z7203 u18 18),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u48 Z2035 48),(R u48 (R u32 Z3283 32) 48),Z5293⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z7406 u18 18) u54 54) u77 77),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R u48 Z2247 48),Z3614,Z5760⟩⟩,⟨⟨⟨Z173,Z6817,Z173,Z173⟩,⟨(R u32 Z1531 32),(R (R (R Z7618 u52 52) u54 54) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2612 113),Z4212⟩,⟨⟨Z354,(R (R Z7068 u18 18) u77 77),Z354,Z354⟩,(R (R Z1897 u33 33) u53 53),(R Z3046 u121 121),Z4993⟩,⟨⟨Z625,(R Z7269 u58 58),Z625,Z625⟩,(R (R Z2104 u33 33) u57 57),Z3373,Z5375⟩,⟨⟨Z1128,(R (R (R Z7462 u52 52) u77 77) u116 116),Z1128,Z1128⟩,Z2295,Z3660,Z6133⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6914 u58 58),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1637 32),(R Z7680 u54 54),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u113 Z2726 113),Z4744⟩,⟨⟨Z459,(R (R Z7101 u52 52) u116 116),Z459,Z459⟩,(R Z1971 u98 98),(R (R Z3130 u53 53) u57 57),Z5063⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z7312 u18 18),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z2169,Z3434,Z5433⟩,⟨⟨Z1190,(R Z7503 u18 18),Z1190,Z1190⟩,(R Z2346 u77 77),Z3716,(R Z6397 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1203 32),(R (R Z7509 u18 18) u58 58),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2359 48),Z3763⟩,⟨⟨(R u1 Z212 1),Z6930,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7782 u52 52) u54 54) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2782 u114 114),Z4771⟩,⟨⟨Z478,(R (R Z7162 u52 52) u116 116),Z478,Z478⟩,Z1990,(R Z3152 u121 121),Z5069⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7317 u18 18) u58 58),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2186 u98 98),Z3445,Z5457⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6727,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u89 Z1343 89),(R Z7544 u18 18),(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u48 Z2409 48),Z3861⟩,⟨⟨Z276,(R (R Z6956 u18 18) u58 58),Z276,Z276⟩,⟨Z1772,(R Z7849 u58 58),Z1772,Z1772⟩,Z2837,Z4903⟩,⟨⟨Z525,(R Z7189 u77 77),Z525,Z525⟩,Z2020,Z3211,Z5214⟩,⟨⟨(R Z983 u81 81),(R (R Z7384 u52 52) u116 116),(R Z983 u81 81),(R Z983 u81 81)⟩,Z2229,Z3522,Z5608⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6779 u18 18) u77 77),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1430 32),(R (R Z7560 u18 18) u54 54),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2472 112),Z3984⟩,⟨⟨Z326,(R Z7035 u58 58),Z326,Z326⟩,Z1851,(R (R Z2993 u114 114) u121 121),Z4956⟩,⟨⟨Z588,(R Z7211 u18 18),Z588,Z588⟩,(R u112 Z2064 112),Z3321,Z5318⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7411 u77 77),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R u112 Z2269 112),Z3619,Z5842⟩⟩,⟨⟨⟨Z186,(R (R (R Z6871 u52 52) u58 58) u116 116),Z186,Z186⟩,⟨(R u96 (R u95 Z1601 95) 96),Z7629,(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,(R u113 Z2617 113),Z4280⟩,⟨⟨Z392,(R Z7082 u18 18),Z392,Z392⟩,Z1922,(R Z3075 u58 58),Z5020⟩,⟨⟨Z639,(R (R Z7293 u18 18) u77 77),Z639,Z639⟩,(R Z2130 u121 121),Z3394,Z5389⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R Z7484 u77 77),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2314,Z3668,(R Z6221 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6585,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1219 32),(R Z7532 u18 18),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2375 112),Z3822⟩,⟨⟨(R u65 Z227 65),(R Z6939 u77 77),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z7795 u58 58),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,Z2796,Z4777⟩,⟨⟨Z484,(R Z7173 u77 77),Z484,Z484⟩,Z1998,(R Z3157 u121 121),Z5095⟩,⟨⟨Z920,(R Z7327 u54 54),Z920,Z920⟩,Z2203,Z3452,Z5472⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u95 (R u89 Z1397 89) 95),(R Z7548 u18 18),(R u95 (R u89 Z1397 89) 95),(R u95 (R u89 Z1397 89) 95)⟩,(R u112 Z2431 112),Z3869⟩,⟨⟨Z288,Z6974,Z288,Z288⟩,(R (R Z1791 u33 33) u51 51),(R (R Z2861 u52 52) u54 54),Z4923⟩,⟨⟨Z535,(R (R (R Z7196 u52 52) u77 77) u116 116),Z535,Z535⟩,Z2025,Z3248,Z5227⟩,⟨⟨(R Z988 u81 81),(R Z7392 u58 58),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2235,Z3530,Z5618⟩⟩,⟨⟨⟨Z139,(R Z6798 u18 18),Z139,Z139⟩,⟨(R u95 (R u89 Z1503 89) 95),(R (R Z7564 u18 18) u58 58),(R u95 (R u89 Z1503 89) 95),(R u95 (R u89 Z1503 89) 95)⟩,(R u112 Z2478 112),Z4056⟩,⟨⟨Z336,(R Z7054 u18 18),Z336,Z336⟩,(R (R Z1867 u98 98) u116 116),Z2999,Z4970⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z7226,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u112 Z2071 112),Z3326,Z5333⟩,⟨⟨(R Z1093 u81 81),(R Z7425 u77 77),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u112 Z2279 112),Z3644,Z6049⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6889,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 (R u95 Z1605 95) 96),(R Z7670 u58 58),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,(R u113 Z2713 113),Z4564⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z7088 u18 18),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1953,(R (R (R Z3103 u92 92) u116 116) u128 128),Z5029⟩,⟨⟨Z676,(R (R (R Z7301 u52 52) u77 77) u116 116),Z676,Z676⟩,Z2136,Z3417,Z5402⟩,⟨⟨Z1164,(R Z7493 u18 18),Z1164,Z1164⟩,Z2329,Z3686,(R Z6313 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R Z6657 u52 52) u116 116),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z7536 u18 18) u58 58),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2385 112),Z3828⟩,⟨⟨(R Z244 u77 77),(R Z6946 u18 18),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u50 (R u34 Z1728 34) 50),(R (R (R Z7805 u52 52) u58 58) u116 116),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,(R (R Z2810 u51 51) u53 53),Z4782⟩,⟨⟨Z504,Z7181,Z504,Z504⟩,Z2007,Z3189,Z5120⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z7336,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2214,Z3505,Z5493⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6750 u18 18),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u89 Z1401 89),(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2435 112),Z3875⟩,⟨⟨(R Z298 u66 66),Z6981,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1812,Z2869,Z4932⟩,⟨⟨Z548,(R Z7200 u77 77),Z548,Z548⟩,Z2029,(R Z3258 u128 128),Z5259⟩,⟨⟨Z1018,(R (R Z7403 u18 18) u77 77),Z1018,Z1018⟩,Z2240,Z3591,Z5692⟩⟩,⟨⟨⟨Z161,(R (R Z6803 u18 18) u58 58),Z161,Z161⟩,⟨(R u32 Z1521 32),Z7577,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2513 113),Z4164⟩,⟨⟨Z351,(R (R Z7062 u52 52) u116 116),Z351,Z351⟩,Z1873,Z3034,Z4982⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z7235 u58 58),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z2079,Z3335,Z5354⟩,⟨⟨(R (R Z1117 u18 18) u54 54),(R Z7433 u77 77),(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,(R u112 Z2286 112),Z3654,Z6105⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6905,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u95 Z1624 95),(R (R Z7676 u52 52) u116 116),(R u95 Z1624 95),(R u95 Z1624 95)⟩,(R u113 Z2720 113),Z4656⟩,⟨⟨(R u1 Z417 1),(R (R Z7092 u18 18) u58 58),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1960,Z3109,Z5058⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z7307 u18 18),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z2165,Z3428,Z5423⟩,⟨⟨Z1187,(R (R Z7498 u18 18) u58 58),Z1187,Z1187⟩,Z2338,Z3703,(R Z6369 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6714,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1330 u25 25) u58 58),(R (R (R Z7540 u18 18) u52 52) u116 116),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,(R u112 Z2389 112),Z3854⟩,⟨⟨Z263,(R Z6952 u18 18),Z263,Z263⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,Z2820,Z4857⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7185 u58 58),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z2016,(R (R Z3206 u94 94) u128 128),Z5150⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7340 u58 58),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2224,Z3514,Z5565⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6766,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1406,(R (R (R Z7556 u18 18) u52 52) u116 116),Z1406,Z1406⟩,(R u48 Z2466 48),Z3882⟩,⟨⟨Z310,(R Z7013 u58 58),Z310,Z310⟩,Z1817,Z2984,Z4942⟩,⟨⟨(R Z562 u73 73),(R Z7206 u18 18),(R Z562 u73 73),(R Z562 u73 73)⟩,(R u48 Z2041 48),(R u48 (R u32 Z3284 32) 48),Z5298⟩,⟨⟨Z1042,(R (R Z7407 u18 18) u77 77),Z1042,Z1042⟩,(R u48 Z2249 48),Z3615,Z5767⟩⟩,⟨⟨⟨Z175,(R Z6826 u58 58),Z175,Z175⟩,⟨(R u32 Z1532 32),(R (R Z7619 u52 52) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2613 113),Z4216⟩,⟨⟨Z377,(R Z7070 u77 77),Z377,Z377⟩,Z1899,(R Z3047 u121 121),Z4995⟩,⟨⟨Z630,(R Z7275 u58 58),Z630,Z630⟩,(R (R Z2107 u33 33) u57 57),Z3376,Z5381⟩,⟨⟨Z1131,(R (R Z7471 u58 58) u77 77),Z1131,Z1131⟩,Z2300,Z3661,(R (R Z6145 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6916,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1638 32),Z7683,(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2762,Z4751⟩,⟨⟨Z471,(R Z7142 u58 58),Z471,Z471⟩,(R Z1972 u98 98),(R (R Z3131 u53 53) u57 57),Z5064⟩,⟨⟨Z724,(R Z7313 u18 18),Z724,Z724⟩,Z2172,Z3437,Z5434⟩,⟨⟨(R u95 Z1191 95),(R Z7504 u18 18),(R u95 Z1191 95),(R u95 Z1191 95)⟩,(R Z2347 u77 77),Z3756,Z6413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6469 u52 52) u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1206 32),(R Z7510 u18 18),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2360 48),Z3764⟩,⟨⟨(R u1 Z213 1),(R (R Z6932 u18 18) u77 77),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7784 u52 52) u58 58) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2783 u114 114),Z4773⟩,⟨⟨Z480,(R Z7167 u58 58),Z480,Z480⟩,Z1992,(R Z3153 u121 121),Z5070⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7318 u18 18),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2187 u98 98),Z3446,Z5464⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6732,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1360,(R Z7545 u18 18),Z1360,Z1360⟩,(R u112 Z2428 112),Z3862⟩,⟨⟨Z281,(R Z6957 u18 18),Z281,Z281⟩,⟨Z1774,(R Z7850 u58 58),Z1774,Z1774⟩,Z2838,Z4904⟩,⟨⟨Z530,(R Z7190 u77 77),Z530,Z530⟩,Z2021,Z3222,Z5215⟩,⟨⟨(R Z984 u81 81),(R (R (R Z7385 u52 52) u58 58) u116 116),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2230,Z3524,Z5609⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1466,(R (R Z7561 u18 18) u58 58),Z1466,Z1466⟩,(R u112 Z2473 112),Z4012⟩,⟨⟨Z329,(R Z7038 u77 77),Z329,Z329⟩,Z1853,(R (R Z2994 u114 114) u121 121),Z4957⟩,⟨⟨Z591,(R Z7213 u18 18),Z591,Z591⟩,(R u112 Z2065 112),Z3323,Z5320⟩,⟨⟨Z1071,(R (R (R Z7417 u52 52) u77 77) u116 116),Z1071,Z1071⟩,(R u112 Z2273 112),Z3620,Z5865⟩⟩,⟨⟨⟨Z187,(R Z6878 u58 58),Z187,Z187⟩,⟨(R u96 (R u95 Z1602 95) 96),(R Z7657 u58 58),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,(R Z2626 u116 116),Z4288⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z7083 u18 18),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1923,(R (R Z3078 u52 52) u58 58),Z5021⟩,⟨⟨Z640,(R Z7295 u77 77),Z640,Z640⟩,(R (R Z2133 u73 73) u121 121),Z3395,Z5390⟩,⟨⟨Z1148,(R (R Z7486 u58 58) u77 77),Z1148,Z1148⟩,Z2315,Z3670,(R Z6237 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u89 Z1281 89),(R (R (R Z7533 u18 18) u52 52) u116 116),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2376 112),Z3823⟩,⟨⟨(R u65 Z232 65),(R (R (R Z6940 u52 52) u77 77) u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u34 Z1725 34),(R Z7798 u54 54),(R u34 Z1725 34),(R u34 Z1725 34)⟩,Z2797,Z4778⟩,⟨⟨Z497,(R Z7174 u18 18),Z497,Z497⟩,Z2002,Z3158,Z5108⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7328,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2204,Z3500,Z5474⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u95 (R u89 Z1398 89) 95),(R (R Z7549 u18 18) u58 58),(R u95 (R u89 Z1398 89) 95),(R u95 (R u89 Z1398 89) 95)⟩,(R u112 Z2432 112),Z3870⟩,⟨⟨Z293,Z6975,Z293,Z293⟩,Z1796,(R Z2864 u54 54),Z4926⟩,⟨⟨Z536,(R (R Z7197 u54 54) u77 77),Z536,Z536⟩,Z2026,(R u95 Z3252 95),Z5228⟩,⟨⟨Z989,Z7394,Z989,Z989⟩,Z2236,Z3531,Z5624⟩⟩,⟨⟨⟨Z141,(R Z6799 u18 18),Z141,Z141⟩,⟨(R u95 (R u89 Z1505 89) 95),(R (R Z7565 u18 18) u58 58),(R u95 (R u89 Z1505 89) 95),(R u95 (R u89 Z1505 89) 95)⟩,(R u112 Z2481 112),Z4084⟩,⟨⟨Z347,Z7055,Z347,Z347⟩,(R (R Z1868 u98 98) u116 116),Z3018,Z4972⟩,⟨⟨(R Z613 u80 80),Z7229,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u112 Z2073 112),Z3327,Z5342⟩,⟨⟨(R Z1094 u81 81),(R Z7427 u77 77),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u112 Z2280 112),Z3645,Z6065⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z6898 u58 58),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 (R u95 Z1606 95) 96),Z7671,(R u96 (R u95 Z1606 95) 96),(R u96 (R u95 Z1606 95) 96)⟩,(R u113 Z2714 113),Z4572⟩,⟨⟨(R u1 Z408 1),(R (R (R Z7089 u18 18) u52 52) u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1954,(R (R (R Z3104 u92 92) u116 116) u128 128),Z5036⟩,⟨⟨Z697,(R (R Z7302 u54 54) u77 77),Z697,Z697⟩,(R u34 Z2138 34),Z3424,Z5418⟩,⟨⟨Z1167,(R Z7494 u18 18),Z1167,Z1167⟩,Z2332,Z3688,(R Z6317 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6697,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7537 u18 18),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2386 112),Z3829⟩,⟨⟨Z247,(R Z6947 u18 18),Z247,Z247⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z7816 u58 58),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,(R (R Z2813 u51 51) u53 53),Z4783⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7182 u52 52) u116 116),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z2009,Z3190,Z5131⟩,⟨⟨Z936,(R (R Z7337 u52 52) u116 116),Z936,Z936⟩,Z2217,Z3506,Z5511⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6755,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u89 Z1402 89),(R (R (R Z7553 u18 18) u52 52) u116 116),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u112 Z2436 112),Z3876⟩,⟨⟨(R Z299 u66 66),(R (R Z7003 u52 52) u116 116),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1813,(R (R Z2890 u88 88) u128 128),Z4933⟩,⟨⟨(R Z559 u73 73),(R Z7201 u77 77),(R Z559 u73 73),(R Z559 u73 73)⟩,Z2030,(R u48 (R u32 Z3274 32) 48),Z5260⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R Z7404 u18 18) u77 77),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,Z2241,Z3594,Z5737⟩⟩,⟨⟨⟨Z165,(R Z6804 u18 18),Z165,Z165⟩,⟨(R u32 Z1522 32),(R (R Z7599 u52 52) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2516 113),Z4196⟩,⟨⟨Z352,(R Z7065 u58 58),Z352,Z352⟩,(R (R Z1894 u33 33) u53 53),Z3035,Z4984⟩,⟨⟨Z619,Z7237,Z619,Z619⟩,Z2083,Z3339,Z5373⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R (R (R Z7455 u52 52) u77 77) u116 116),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,(R u112 Z2287 112),Z3656,(R Z6109 u77 77)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6908,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1634 32),(R Z7678 u54 54),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u113 Z2724 113),Z4734⟩,⟨⟨(R u1 Z421 1),(R Z7093 u18 18),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1966,Z3115,Z5059⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z7308 u18 18),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,Z2166,Z3430,Z5424⟩,⟨⟨(R u95 Z1188 95),(R Z7499 u18 18),(R u95 Z1188 95),(R u95 Z1188 95)⟩,(R Z2343 u77 77),Z3704,(R Z6373 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6717 u18 18),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1333 u18 18) u58 58),(R (R Z7541 u18 18) u54 54),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,(R u112 Z2390 112),Z3855⟩,⟨⟨Z265,(R (R (R Z6953 u18 18) u52 52) u116 116),Z265,Z265⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R (R Z7837 u52 52) u58 58) u116 116),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,Z2823,Z4858⟩,⟨⟨Z512,Z7186,Z512,Z512⟩,Z2017,(R (R Z3207 u94 94) u128 128),Z5199⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7367 u58 58),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2226,Z3515,Z5571⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6770,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1414 32),(R (R Z7557 u18 18) u54 54),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2467 48),Z3883⟩,⟨⟨Z321,(R (R (R Z7022 u52 52) u54 54) u116 116),Z321,Z321⟩,Z1818,Z2985,Z4943⟩,⟨⟨(R Z564 u73 73),(R Z7207 u18 18),(R Z564 u73 73),(R Z564 u73 73)⟩,(R u48 Z2047 48),Z3317,Z5306⟩,⟨⟨Z1044,(R (R (R Z7408 u18 18) u58 58) u77 77),Z1044,Z1044⟩,(R u48 Z2253 48),Z3616,Z5773⟩⟩,⟨⟨⟨Z176,(R (R Z6850 u52 52) u116 116),Z176,Z176⟩,⟨(R u32 Z1533 32),(R (R (R Z7620 u52 52) u58 58) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2614 113),Z4220⟩,⟨⟨Z378,(R (R Z7079 u58 58) u77 77),Z378,Z378⟩,Z1912,(R Z3048 u121 121),Z5012⟩,⟨⟨Z631,(R (R Z7279 u52 52) u116 116),Z631,Z631⟩,(R (R Z2108 u33 33) u57 57),Z3384,Z5383⟩,⟨⟨Z1140,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116),Z1140,Z1140⟩,Z2308,Z3663,Z6153⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6918 u18 18),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1639 32),Z7684,(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2774,Z4768⟩,⟨⟨Z472,(R (R Z7146 u52 52) u116 116),Z472,Z472⟩,Z1977,Z3135,Z5065⟩,⟨⟨Z735,(R (R (R Z7314 u18 18) u52 52) u116 116),Z735,Z735⟩,Z2178,Z3439,Z5436⟩,⟨⟨(R u95 Z1192 95),(R Z7505 u18 18),(R u95 Z1192 95),(R u95 Z1192 95)⟩,Z2348,Z3758,Z6417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18761 ok18761)
