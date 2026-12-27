import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 12684992653) (lf 747674507313201164) (lf 12684992653) (lf 12684992653)) (lf 61028197556295) (lf 69826572574767)) (node (node (lf 112160656195725) (lf 927853686511222860) (lf 112160656195725) (lf 112160656195725)) (node (lf 93696104730989123407757334) (lf 1062930883168059412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 121510330671253) (lf 113643749955258445145505848)) (node (node (lf 10256632915856673923078) (lf 9298122875837170237480) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325111) (lf 1125984577426194458) (lf 12819325111) (lf 12819325111)) (lf 138003542139083) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 107759924707361) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 135247850012722) (lf 57729259986953) (lf 57729259986953)) (lf 1810641) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 16040468655) (lf 76973599244300) (lf 16040468655) (lf 16040468655)) (lf 131405532717199) (lf 1974385)) (node (node (lf 95668115996815) (lf 7895963151853741735960) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825639449) (lf 81371645755412) (lf 3825639449) (lf 3825639449)) (lf 52232641372183) (lf 139105067163867)) (node (node (lf 1253401) (lf 8855274919476792344620) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 909818389160411174) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 6241869853) (lf 3457297)) (node (node (lf 270365) (lf 639585921662042120) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 1126007667170377796) (lf 128106595131529) (lf 128106595131529)) (lf 66527500509225) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 954870333855924252) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 882783596854001678) (lf 3288670225) (lf 3288670225)) (lf 5436448785) (lf 958547)) (node (node (lf 97316510998665) (lf 6862999529118679597084) (lf 97316510998665) (lf 97316510998665)) (node (lf 94905178124558541550665754) (lf 82471157121046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5973401685) (lf 1153060608667254972)) (node (node (lf 7969822190145161560200) (lf 9298113875234985246772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 1071964470836232242) (lf 46734412161093) (lf 46734412161093)) (lf 6376087631) (lf 3277083)) (node (node (lf 1324087979945549830) (lf 74774575611912) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8634058124478226456770) (lf 1071984262045827154) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16040960235) (lf 3277139))) (node (node (node (lf 5033385995) (lf 878301994975412276) (lf 5033385995) (lf 5033385995)) (node (lf 1378133375436881971) (lf 1107963581578231822) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6107603027) (lf 69827109511255)) (node (node (lf 10182981059645284720644) (lf 7896017198347805163550) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107357) (lf 1044919782925025306) (lf 12685107357) (lf 12685107357)) (lf 14564368537) (lf 9445881518900173848766)) (node (node (lf 120407194820755) (lf 882790198017556506) (lf 120407194820755) (lf 120407194820755)) (node (lf 1468220762757857351) (lf 1126010965704917042) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 17114587343) (lf 3260709)) (node (node (lf 128104447402121) (lf 891787498513547272) (lf 128104447402121) (lf 128104447402121)) (lf 114912724082829) (lf 1639371844329504812) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 1044912086343630860) (lf 130304812884109) (lf 130304812884109)) (lf 61028197523471) (lf 1648386740299874350)) (node (node (lf 1171471) (lf 6641602564839673528336) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 7305793440084505690132) (lf 105015642742935) (lf 105015642742935)) (lf 118761551593620) (lf 136905775325369)) (node (node (lf 87421443301523) (lf 6862999537914772619308) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292335) (lf 127550328553508) (lf 12819292335) (lf 12819292335)) (lf 122610245001371) (lf 3547567)) (node (node (lf 1302559) (lf 130850541650002) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 891820483862380612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9445732885817342951584) (lf 3547567))) (node (node (node (lf 1543626759) (lf 900827137522073616) (lf 1543626759) (lf 1543626759)) (node (lf 12819226767) (lf 666610813532012558) (lf 12819226767) (lf 12819226767)) (lf 8781650092566125297862) (lf 111225898279995991730552880)) (node (node (lf 1187857) (lf 6715425574329711493144) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 1062930883705405460) (lf 12416639157) (lf 12416639157)) (lf 103367511432038939215052822) (lf 1144052860663447738)) (node (node (lf 84628054252200188107210772) (lf 9150485875051465343020) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564833) (lf 91267250143270) (lf 1564833) (lf 1564833)) (lf 14832853205) (lf 3293461)) (node (node (lf 1319069) (lf 666607517144612872) (lf 1319069) (lf 1319069)) (node (lf 7969930299079227113608) (lf 1062958370959016006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1621361843598065704) (lf 3539273))) (node (node (node (lf 110511187435657) (lf 878301994170105896) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 1044913185855258638) (lf 11879702697) (lf 11879702697)) (lf 14027448525) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 8855247889082935050268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845889723) (lf 891795195094941718) (lf 16845889723) (lf 16845889723)) (lf 5973385289) (lf 115457138711704186634747966)) (node (node (lf 50031738724379) (lf 882782501436162060) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857246212) (lf 108857154650162) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 8523604055) (lf 3473693)) (node (node (lf 12215189671) (lf 747672312719130632) (lf 12215189671) (lf 12215189671)) (node (lf 1679437) (lf 1071986461069115474) (lf 1679437) (lf 1679437)) (lf 16846282987) (lf 3359063))) (node (node (node (lf 42333143932939) (lf 963877534721294388) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 693635709831168020) (lf 29140480991253) (lf 29140480991253)) (lf 48933972369477) (lf 69826975031351)) (node (node (lf 99516339626131) (lf 6641602578033813061672) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091061) (lf 7453367395972985421850) (lf 16980091061) (lf 16980091061)) (lf 9150562459341049888920) (lf 1056881)) (node (node (lf 981886983818403986) (lf 88521021751322) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1468220762757849094) (lf 7785300018) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 778329) (lf 3211559)) (node (node (lf 1044936279962468488) (lf 74774575988744) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 121509793849485) (lf 139104396091621) (lf 3309929)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 7453367388276404027404) (lf 61026184060967) (lf 61026184060967)) (lf 131405666967755) (lf 140203907735727)) (node (node (lf 43433863553039) (lf 8043555114444149587984) (lf 43433863553039) (lf 43433863553039)) (node (lf 855785096552431766) (lf 9076680871163843870740) (lf 855785096552431766) (lf 855785096552431766)) (lf 48934106587207) (lf 9445854497302006923448)) (node (node (lf 118208171532435) (lf 7822230229749414133804) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 107757643005988) (lf 17114325167) (lf 17114325167)) (lf 999920078253801626) (lf 3178765)) (node (node (lf 86441664369572614550765582) (lf 17247928402) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 110514274869385) (lf 909834884653596740) (lf 110514274869385) (lf 110514274869385)) (lf 15705342146) (lf 3260741))) (node (node (node (lf 4764917767) (lf 878300893584719896) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 675618012786769934) (lf 131403384938639) (lf 131403384938639)) (lf 8781650092566125265038) (lf 132507192074417)) (node (node (lf 26939175837705) (lf 8855247886883911794712) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622761) (lf 747680004871340054) (lf 12416622761) (lf 12416622761)) (lf 135804653068487) (lf 139105067180253)) (node (node (lf 101715094462601) (lf 9150666019036560490540) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515697) (lf 1044926379995054118) (lf 1515697) (lf 1515697)) (lf 14832804045) (lf 3293463)) (node (node (lf 1315079681447624741) (lf 675614716399370248) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 1044946171204354122) (lf 50033081294923) (lf 50033081294923)) (lf 128108474212521) (lf 3260747))) (node (node (node (lf 109961364504713) (lf 954870334661230632) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879686289) (lf 1107963581577969678) (lf 11879686289) (lf 11879686289)) (lf 14027432137) (lf 8121131093)) (node (node (lf 84672462880915) (lf 7895963155152276619294) (lf 84672462880915) (lf 84672462880915)) (node (lf 1548349) (lf 1071939182068908054) (lf 1548349) (lf 1548349)) (lf 5973286937) (lf 140204578889967)) (node (node (lf 10404368998033204142090) (lf 88520216166414) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8412670172896167502018) (lf 108859436351538) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523603999) (lf 3408159)) (node (node (lf 22542605918217) (lf 1044909887320375304) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1108016358136594514) (lf 42336231399437) (lf 42336231399437)) (lf 2056427) (lf 3490139))) (node (node (node (lf 42334217805837) (lf 927848737836482614) (lf 42334217805837) (lf 42334217805837)) (node (lf 12617973941) (lf 747678905359712276) (lf 12617973941) (lf 12617973941)) (lf 64327135158293) (lf 140204310192311)) (node (node (lf 954862087250813074) (lf 7896026211044618059816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228341815) (lf 891797394118197274) (lf 4228341815) (lf 4228341815)) (lf 67626341195859) (lf 2105585)) (node (node (lf 85835946946058649289785356) (lf 8657715250) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117661167575234) (lf 1071984262045827122) (lf 117661167575234) (lf 117661167575234)) (lf 1056861) (lf 3457325)) (node (node (lf 15704998062) (lf 7231790286609372577804) (lf 15704998062) (lf 15704998062)) (lf 121509793800333) (lf 139104127590573) (lf 3342701)))) (node (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585039) (lf 909804096046317580) (lf 61027123585039) (lf 61027123585039)) (lf 122609439695047) (lf 1144046262788374734)) (node (node (lf 96217938927759) (lf 7379400274593406222360) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 891794097865015316) (lf 3825655861) (lf 3825655861)) (lf 65426781003847) (lf 69827243499579)) (node (node (lf 963857191877664914) (lf 9150395803058917769260) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499761) (lf 1044943972181000228) (lf 499761) (lf 499761)) (lf 1126021967331803290) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 630578720125583368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147913) (lf 1071964470836346948) (lf 128106595147913) (lf 128106595147913)) (lf 129757943210180) (lf 3211591))) (node (node (node (lf 40133852209159) (lf 954870333587488792) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288719401) (lf 693632411296284686) (lf 3288719401) (lf 3288719401)) (lf 5436465225) (lf 9445818464106941382832)) (node (node (lf 82209907429036952849072136) (lf 6641539521041959993372) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 891795194289471510) (lf 16711622809) (lf 16711622809)) (lf 1108007568621101206) (lf 1153060609606910172)) (node (node (lf 6789122479188201341064) (lf 7822347327737772490804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 891820483057057842) (lf 1614019) (lf 1614019)) (lf 14832738461) (lf 3473689)) (node (node (lf 1368103) (lf 74770146426888) (lf 1368103) (lf 1368103)) (node (lf 1486230763086635018) (lf 1126010965704982602) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1117024664621449416) (lf 3457357))) (node (node (node (lf 1812045835) (lf 900827139401121836) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 909805197839646734) (lf 16174686353) (lf 16174686353)) (lf 14027399313) (lf 68727597867093)) (node (node (lf 46732801155093) (lf 7600833264370896437278) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 747682203894595610) (lf 4094074909) (lf 4094074909)) (lf 16711885015) (lf 140204310388959)) (node (node (lf 102814874558611) (lf 81369363652628) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276964839618) (lf 1062960569982206002) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 14967070879) (lf 3522847)) (node (node (lf 57727112224777) (lf 7453367386077380771848) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 1071986461471785068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727060930605) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 981891933633462330) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 882786895388885012) (lf 34638307680295) (lf 34638307680295)) (lf 102762089264516544363790356) (lf 139654554370230)) (node (node (lf 30238650343447) (lf 7896161319033439420456) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 1044919782925287450) (lf 4228309039) (lf 4228309039)) (lf 67626072694811) (lf 3260675)) (node (node (lf 86322065875085) (lf 10805477426) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 129750157590578) (lf 48933166964805) (lf 48933166964805)) (lf 1827033) (lf 3359035)) (node (node (lf 59926403915789) (lf 693631316213841932) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898132620) (lf 9298240007368015970476) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 15906349229) (lf 882782497342373900) (lf 15906349229) (lf 15906349229)) (lf 43435743043599) (lf 62129856700463)) (node (node (lf 112161729937549) (lf 954875284275494988) (lf 112161729937549) (lf 112161729937549)) (node (lf 101717107859607) (lf 81371645493268) (lf 101717107859607) (lf 101717107859607)) (lf 120960776315076) (lf 113643749955257345633878072)) (node (node (lf 10256777031044749778950) (lf 6641611587432091074604) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325103) (lf 91262820859940) (lf 12819325103) (lf 12819325103)) (lf 121510733373595) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 111061479604298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259970569) (lf 137447141703730) (lf 57729259970569) (lf 57729259970569)) (lf 1810593) (lf 3473729))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 12819226791) (lf 1125976880844521484) (lf 12819226791) (lf 12819226791)) (lf 131406606491847) (lf 62129856946281)) (node (node (lf 113260302041231) (lf 9371702677753190219800) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825541145) (lf 1125981278891032596) (lf 3825541145) (lf 3825541145)) (lf 65426780905495) (lf 139105067032763)) (node (node (lf 13745439023113) (lf 7896107278036934131756) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 91264968441894) (lf 1564861) (lf 1564861)) (lf 6241820749) (lf 3522833)) (node (node (lf 270361) (lf 666607514057605128) (lf 270361) (lf 270361)) (node (lf 128107132035209) (lf 909835981883523142) (lf 128107132035209) (lf 128107132035209)) (lf 1621361844068098120) (lf 3424585))) (node (node (node (lf 79791760605864921497911300) (lf 900827138461597726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 891790796242960398) (lf 7583703081) (lf 7583703081)) (lf 7583965257) (lf 958515)) (node (node (lf 114908697043081) (lf 7527082315773431414812) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107355) (lf 1107967979624480790) (lf 12685107355) (lf 12685107355)) (lf 5973401673) (lf 2089087)) (node (node (lf 1269787) (lf 666607520298729480) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 107759924707378) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8523604059) (lf 3375389)) (node (node (lf 1324087980348203014) (lf 747672308289945608) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1053955576194228418) (lf 127551134302290) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16846266603) (lf 3342675))) (node (node (node (lf 1155085) (lf 900827139937992756) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1125977980356427790) (lf 1482805) (lf 1482805)) (lf 6107619411) (lf 69827109511223)) (node (node (lf 10182981059645553156100) (lf 8043591150937750011934) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091067) (lf 1062934181702942746) (lf 16980091067) (lf 16980091067)) (lf 16711885001) (lf 1056895)) (node (node (lf 120409073868947) (lf 891797397272313882) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027664488512367419398) (lf 127550328815666) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 14966972575) (lf 3309861)) (node (node (lf 128105521160329) (lf 909801899304763400) (lf 128105521160329) (lf 128105521160329)) (lf 121509793849541) (lf 1639378441399271468) (lf 3539297)))) (node (node (node (node (lf 1589394) (lf 3449251) (lf 1589394) (lf 1589394)) (node (lf 1062952877965025420) (lf 1071933684510507020) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 100948774286038799349235726) (lf 140203907735787)) (node (node (lf 17043571204107) (lf 6862963493724590800912) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802505322663) (lf 7453367392674450538516) (lf 135802505322663) (lf 135802505322663)) (lf 120960574849172) (lf 1153058410315186392)) (node (node (lf 118207768879251) (lf 7379508371979579588652) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292319) (lf 129749620244516) (lf 12819292319) (lf 12819292319)) (lf 138003676356763) (lf 3178761)) (node (node (lf 17044242358287) (lf 7785300001) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 891820486144081988) (lf 114912455614661) (lf 114912455614661)) (lf 1925349) (lf 3178821))) (node (node (node (lf 2617368583) (lf 918841536031588368) (lf 2617368583) (lf 2617368583)) (node (lf 16040583343) (lf 666610815679496206) (lf 16040583343) (lf 16040583343)) (lf 8191291231262545068174) (lf 111225898279994892218925104)) (node (node (lf 9346855575561) (lf 7527082313574408159256) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 1125981278891311124) (lf 12416639145) (lf 12416639145)) (lf 135804250415303) (lf 1135045110511911098)) (node (node (lf 84628054252200188107210760) (lf 8043708252224643252268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 1107976775717503014) (lf 1548473) (lf 1548473)) (lf 14832853197) (lf 3326229)) (node (node (lf 1319065) (lf 666607519426314248) (lf 1319065) (lf 1319065)) (node (lf 8560226109437932765320) (lf 108859436449862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905372803301) (lf 3162443))) (node (node (node (lf 110512261177481) (lf 878304193193394216) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 1062927584633176078) (lf 11879702673) (lf 11879702673)) (lf 14027448521) (lf 1007699)) (node (node (lf 10134659219) (lf 9297969746852769595420) (lf 10134659219) (lf 10134659219)) (node (lf 138001528610971) (lf 909809593604456470) (lf 138001528610971) (lf 138001528610971)) (lf 8120901717) (lf 115457138711704186634616894)) (node (node (lf 50029859659787) (lf 88520081948684) (lf 50029859659787) (lf 50029859659787)) (node (lf 117111747322053) (lf 1044943972181000242) (lf 117111747322053) (lf 117111747322053)) (lf 6376054815) (lf 3490077)) (node (node (lf 12215238823) (lf 882780298319118344) (lf 12215238823) (lf 12215238823)) (node (lf 44535388921925) (lf 129750157590610) (lf 44535388921925) (lf 44535388921925)) (lf 16040943819) (lf 3424599))) (node (node (node (lf 42334217674763) (lf 981891933230809140) (lf 42334217674763) (lf 42334217674763)) (node (lf 64324987412517) (lf 882786895388770324) (lf 64324987412517) (lf 64324987412517)) (lf 51132995625029) (lf 140204444672215)) (node (node (lf 117108525670547) (lf 7895981175048344272936) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 882790194863439898) (lf 12684992669) (lf 12684992669)) (lf 1794139) (lf 2105599)) (node (node (lf 981886983952621714) (lf 10805198884) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 118211393167559) (lf 135247849734194) (lf 118211393167559) (lf 118211393167559)) (lf 1056863) (lf 3227943)) (node (node (lf 8560118009301034123400) (lf 1125974681821265928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 130305886871693) (lf 139104396091597) (lf 3342697)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 882782498282045452) (lf 61026184060943) (lf 61026184060943)) (lf 114912858300559) (lf 132507191861423)) (node (node (lf 81605370651179753903570950) (lf 8855211853688846254096) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1107989974287310998) (lf 9224254823753788719124) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 65426915254355) (lf 1153058409375531192)) (node (node (lf 118209782145171) (lf 7896017206044386557996) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 1044942872669356068) (lf 17114325151) (lf 17114325151)) (lf 1126021967399051418) (lf 3244301)) (node (node (lf 87421577519247) (lf 137449758998610) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107132035271) (lf 9224281871739832057924) (lf 128107132035271) (lf 128107132035271)) (lf 15906709733) (lf 3293509))) (node (node (node (lf 4765048839) (lf 878301993096364056) (lf 4765048839) (lf 4765048839)) (node (lf 131404458745999) (lf 675618014934253582) (lf 131404458745999) (lf 131404458745999)) (lf 8781650092016033906830) (lf 9445818464107210014928)) (node (node (lf 44531361882121) (lf 9297969744653746339864) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622837) (lf 747680007018823702) (lf 16711622837) (lf 16711622837)) (lf 135804653068439) (lf 139105067180221)) (node (node (lf 119307280507017) (lf 7896026217641687826484) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 1062940778772971558) (lf 1515681) (lf 1515681)) (lf 16980353237) (lf 3375385)) (node (node (lf 1315075283132653572) (lf 8559964864919107715080) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 50033081278475) (lf 1071967769371230282) (lf 50033081278475) (lf 50033081278475)) (lf 136905372803273) (lf 3293515))) (node (node (node (lf 109962438246537) (lf 963877533915988008) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686381) (lf 1125977980355887118) (lf 16174686381) (lf 16174686381)) (lf 16174948557) (lf 8389566549)) (node (node (lf 1220629) (lf 6420241643651337650206) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 82471157383190) (lf 4094124085) (lf 4094124085)) (lf 8120901657) (lf 140204578889951)) (node (node (lf 10404369013426366930954) (lf 882786895388745748) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 954875284611965122) (lf 1107994367903711282) (lf 954875284611965122) (lf 954875284611965122)) (lf 14967070935) (lf 3440927)) (node (node (lf 57727112241189) (lf 1062924286098292744) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625469003) (lf 135247850012754) (lf 59929625469003) (lf 59929625469003)) (lf 1925323) (lf 3539291))) (node (node (node (lf 80999653353768227677749252) (lf 981891933365026870) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349513876) (lf 7231871355800711905300) (lf 12349513876) (lf 12349513876)) (lf 64327403610181) (lf 139654621749462)) (node (node (lf 954862087519248530) (lf 7822338313941447966760) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228341807) (lf 9224263834251578359834) (lf 4228341807) (lf 4228341807)) (lf 52232909840411) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 17247649842) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661570228418) (lf 127551134302258) (lf 117661570228418) (lf 117661570228418)) (lf 1056857) (lf 3359023)) (node (node (lf 1417261) (lf 666609716167868428) (lf 1417261) (lf 1417261)) (lf 130305886822541) (lf 139104127393965) (lf 3211631)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 909804098328018956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 131405532717255) (lf 1144046262788374702)) (node (node (lf 113810124972175) (lf 6198817661073102192664) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 909808494092828692) (lf 3825655849) (lf 3825655849)) (lf 47834326425623) (lf 140204713140459)) (node (node (lf 963870386017198226) (lf 9371756731943835041836) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 466993) (lf 108859436351524) (lf 466993) (lf 466993)) (lf 1810525) (lf 3375377)) (node (node (lf 8191210140627843104910) (lf 5534662808028219293704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035269) (lf 107759924822084) (lf 128107132035269) (lf 128107132035269)) (lf 1908841) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 878294296783290396) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 693632415725469710) (lf 3288719377) (lf 3288719377)) (lf 7583965263) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849055752) (lf 7895963154052764991516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 82468875419670) (lf 1531963) (lf 1531963)) (lf 1108004270018969750) (lf 1153060609606910140)) (node (node (lf 7969714099905612644488) (lf 8043735278220454035508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 909834881834975282) (lf 1630403) (lf 1630403)) (lf 16980353181) (lf 3490073)) (node (node (lf 30239321546759) (lf 882780298319003656) (lf 30239321546759) (lf 30239321546759)) (node (lf 1486237360156401674) (lf 1071967769774112842) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1117024664621449384) (lf 3359055))) (node (node (node (lf 5033271307) (lf 918841537910636588) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1062927584633438222) (lf 32439284441139) (lf 32439284441139)) (lf 16174948497) (lf 66528305913909)) (node (node (lf 46732801187861) (lf 8043555122140730982430) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 882790193923768346) (lf 4094009373) (lf 4094009373)) (lf 14564384921) (lf 140204310388927)) (node (node (lf 120407060603027) (lf 81372518170644) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1071967769371164722) (lf 1630279) (lf 1630279)) (lf 14967038159) (lf 3178789)) (node (node (lf 97318121824393) (lf 882780299258789896) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114897932) (lf 1126030756914561134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722466349) (lf 3440993))) (node (node (node (lf 112711552868493) (lf 954873085252239432) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 891794094777843732) (lf 30239992635415) (lf 30239992635415)) (lf 102762974726248130400632852) (lf 2039929)) (node (node (lf 47830836387863) (lf 8043735271623384268840) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 84670180638746) (lf 4228309023) (lf 4228309023)) (lf 67626072629275) (lf 3293443)) (node (node (lf 121506572230805) (lf 8657993778) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 1108015258624950322) (lf 57729259987013) (lf 57729259987013)) (lf 1827025) (lf 3522875)) (node (node (lf 11068532865974057410572) (lf 9224065668171392303116) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 8707854109071898083468) (lf 9298240007367613317292) (lf 3342703))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 15906218125) (lf 909804095509250060) (lf 15906218125) (lf 15906218125)) (lf 61028197556239) (lf 1648379043718479918)) (node (node (lf 112161730035853) (lf 6715371526736136437776) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802102669479) (lf 1107966880112853012) (lf 135802102669479) (lf 135802102669479)) (lf 990910679573102740) (lf 136905775456473)) (node (node (lf 10256777044238889312262) (lf 7600842279266732589100) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325087) (lf 882796790993436708) (lf 12819325087) (lf 12819325087)) (lf 138003542139035) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 129753177489490) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99135164195684672269221896) (lf 1126035154961088562) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1777873) (lf 3506497))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 1044912087149379596) (lf 11745419407) (lf 11745419407)) (lf 122609439662223) (lf 111225898279995991999184976)) (node (node (lf 113261375783055) (lf 6641602569237720039448) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639529) (lf 1044916485195890708) (lf 8120639529) (lf 8120639529)) (lf 103366625961301253300994070) (lf 140204578660539)) (node (node (lf 31337759301653) (lf 8043681230626878980140) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564857) (lf 1044926379994791974) (lf 1564857) (lf 1564857)) (lf 6241820701) (lf 3178773)) (node (node (lf 270353) (lf 666607514997129224) (lf 270353) (lf 270353)) (node (lf 128107668906121) (lf 909835984165224518) (lf 128107668906121) (lf 128107668906121)) (lf 1621361844068098088) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 878296496611885096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703057) (lf 909805195020877838) (lf 7583703057) (lf 7583703057)) (lf 5436416017) (lf 1007735)) (node (node (lf 7674638256168252850316) (lf 7822230220953321111580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845873339) (lf 7453367393773962166294) (lf 16845873339) (lf 16845873339)) (lf 8120901719) (lf 69827243728991)) (node (node (lf 32437673631771) (lf 88519813513224) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459208065542299652) (lf 1107993268392067122) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 6376087583) (lf 3391773)) (node (node (lf 100617059377319) (lf 7231871349203642138632) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173263995074) (lf 1108013059601662034) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 15906726091) (lf 3391829))) (node (node (node (lf 42332338626571) (lf 918841538447507508) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579237) (lf 675621311321653268) (lf 31339638579237) (lf 31339638579237)) (lf 1522266157846528083) (lf 66528440148023)) (node (node (lf 86321931657363) (lf 8855364983772758523934) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058221) (lf 84670180376602) (lf 12685058221) (lf 12685058221)) (lf 14564270233) (lf 1056893)) (node (node (lf 837756402579759250) (lf 909811795781828634) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1468216364308684806) (lf 129749620506674) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 17114587295) (lf 3326245)) (node (node (lf 1044936280432255142) (lf 1062924286098554888) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 130305886871749) (lf 139104396091627) (lf 3178857)))) (node (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 76973598982156) (lf 1433647) (lf 1433647)) (lf 100949364644900102929432590) (lf 132507192090831)) (node (node (lf 25840603766799) (lf 7379472327789397770256) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322647) (lf 882786896328556564) (lf 135802505322647) (lf 135802505322647)) (lf 990910679573102740) (lf 1153058410315186360)) (node (node (lf 100615985504407) (lf 7527082324569524437036) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 7785037860) (lf 17114325175) (lf 17114325175)) (lf 138003407790235) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 10805477458) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119310502125765) (lf 9076689904751377694788) (lf 119310502125765) (lf 119310502125765)) (lf 1876163) (lf 3195205))) (node (node (node (lf 4764852231) (lf 954870333050617872) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 666610817961197582) (lf 16040452239) (lf 16040452239)) (lf 8781587041621250719886) (lf 132507192107241)) (node (node (lf 26939175854093) (lf 7822230218754297856024) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639129) (lf 693636809342795798) (lf 12416639129) (lf 12416639129)) (lf 119311441649815) (lf 1144052309766652090)) (node (node (lf 84628054252200188107194376) (lf 8855392013067104190508) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548465) (lf 882796791933206566) (lf 1548465) (lf 1548465)) (lf 16980353243) (lf 3211543)) (node (node (lf 1319057) (lf 9224038644374604775432) (lf 1319057) (lf 1319057)) (node (lf 8560262138234951729288) (lf 1126008766681727046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 900827139132686376) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 1071934784022134798) (lf 16174686383) (lf 16174686383)) (lf 16174948559) (lf 1007667)) (node (node (lf 10403094675) (lf 7822320292945868685340) (lf 10403094675) (lf 10403094675)) (node (lf 16845856923) (lf 909809595886157846) (lf 16845856923) (lf 16845856923)) (lf 5973385241) (lf 115457138711704186097745982)) (node (node (lf 50031738740763) (lf 141296640081932) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 1062958370958917682) (lf 125907840344261) (lf 125907840344261)) (lf 8523604047) (lf 3522845)) (node (node (lf 1384489) (lf 891787497708077064) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 1108015258624950354) (lf 51132458688581) (lf 51132458688581)) (lf 1958123) (lf 3359067))) (node (node (node (lf 42333143965709) (lf 1144021519816441908) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 81369363677204) (lf 64324987412501) (lf 64324987412501)) (lf 64327135158341) (lf 140204444672183)) (node (node (lf 810733705035423890) (lf 7896017203845363302440) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16980091053) (lf 9224254827052323602458) (lf 16980091053) (lf 16980091053)) (lf 51133398212635) (lf 2105597)) (node (node (lf 1286173) (lf 91270270304294) (lf 1286173) (lf 1286173)) (node (lf 963883583378350274) (lf 137447141425202) (lf 963883583378350274) (lf 963883583378350274)) (lf 761945) (lf 3309863)) (node (node (lf 15704899756) (lf 1044909888126124040) (lf 15704899756) (lf 15704899756)) (lf 114912724033677) (lf 139104396091565) (lf 3178861)))) (node (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 61027123585063) (lf 891789697536802828) (lf 61027123585063) (lf 61027123585063)) (lf 131405666967751) (lf 140203773485263)) (node (node (lf 81605370723237347941498886) (lf 9150359758868735950864) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107986675685179542) (lf 891794095583313940) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 48934106488855) (lf 2056315)) (node (node (lf 118209782210711) (lf 8043591158634331406380) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 107759924707364) (lf 516157) (lf 516157)) (lf 9224371956933029609626) (lf 3211535)) (node (node (lf 7010483411371519295630) (lf 5460866824533992112136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128107668906183) (lf 1044942872669470788) (lf 128107668906183) (lf 128107668906183)) (lf 15638241477) (lf 3342661))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 675618017215954958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 82209907356971112272592904) (lf 7822320290746845429784) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 747680009300525078) (lf 12416524441) (lf 12416524441)) (lf 135804116066455) (lf 139105067049149)) (node (node (lf 101715094446217) (lf 8043618184630142189620) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450145) (lf 91267250405414) (lf 1450145) (lf 1450145)) (lf 14832803997) (lf 3408153)) (node (node (lf 1315079681179164676) (lf 9224065665972369047560) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1486237360290627659) (lf 111058459705418) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 136905372803241) (lf 3342667))) (node (node (node (lf 109962438312073) (lf 1144021519011135528) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879653521) (lf 882783597793673230) (lf 11879653521) (lf 11879653521)) (lf 14027432081) (lf 8389566517)) (node (node (lf 29139004497941) (lf 6641602572536254922782) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 9224443976037650251798) (lf 4094124061) (lf 4094124061)) (lf 14564384981) (lf 140204578824415)) (node (node (lf 10404369013426501148682) (lf 891794094777704468) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1026932878649893058) (lf 111056177938482) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 14967070927) (lf 3473695)) (node (node (lf 57727112241161) (lf 74774575726600) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 137447141703762) (lf 59928551710733) (lf 59928551710733)) (lf 1941613) (lf 3318163))) (node (node (node (lf 81000834017446539126980612) (lf 900827140340645946) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12617949332) (lf 747678907507195924) (lf 12617949332) (lf 12617949332)) (lf 64327672045637) (lf 139654621749430)) (node (node (lf 954862087519273109) (lf 7896125290236420390952) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228341791) (lf 909811792627712026) (lf 4228341791) (lf 4228341791)) (lf 67626072694859) (lf 3195139)) (node (node (lf 85837127663781805736280076) (lf 129753177489458) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 1108013059601662002) (lf 1646665) (lf 1646665)) (lf 106390194915959185433296928) (lf 3309875)) (node (node (lf 59926672416805) (lf 9224038646573628030988) (lf 59926672416805) (lf 59926672416805)) (lf 8707854109071898132676) (lf 9298240007368016167116) (lf 3244399)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 1044912086343893004) (lf 11879702695) (lf 11879702695)) (lf 113813078204559) (lf 1080995317913600174)) (node (node (lf 113811198713999) (lf 6641539518842936737816) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 909808496374530068) (lf 3825655833) (lf 3825655833)) (lf 65426781003799) (lf 140204713140443)) (node (node (lf 963870386419859607) (lf 7379535393577343860780) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1056825) (lf 7785300004) (lf 1056825) (lf 1056825)) (lf 6241869909) (lf 3408145)) (node (node (lf 8191210140627843072142) (lf 6124958618387998687240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906181) (lf 1107993268392181828) (lf 128107668906181) (lf 128107668906181)) (lf 66528037642313) (lf 3293511))) (node (node (node (lf 40133852274697) (lf 878296495806578716) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 747675606824828942) (lf 7583703087) (lf 7583703087)) (lf 5436465169) (lf 974965)) (node (node (lf 79724190736521) (lf 6641602571436743295004) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 1044917583901769750) (lf 67623924949019) (lf 67623924949019)) (lf 1108007568553853078) (lf 1153060609606779068)) (node (node (lf 7969822190145161576596) (lf 8855392017465150701620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 107757643006002) (lf 1663171) (lf 1663171)) (lf 1826911) (lf 3522841)) (node (node (lf 1324087980348211239) (lf 891787497707962376) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486237360290619402) (lf 9224444004624952574026) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1080992018976014504) (lf 3162451))) (node (node (node (lf 1812062219) (lf 954870334929666092) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 1071934784022396942) (lf 3691421747) (lf 3691421747)) (lf 50033618231379) (lf 2023543)) (node (node (lf 10182836931263069331460) (lf 6715425577628246376478) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685107381) (lf 909811792090644506) (lf 12685107381) (lf 12685107381)) (lf 14564368585) (lf 9445881521099733975230)) (node (node (lf 120409073885339) (lf 81371645354004) (lf 120409073885339) (lf 120409073885339)) (node (lf 47834058006599) (lf 111058459639858) (lf 47834058006599) (lf 47834058006599)) (lf 17114587351) (lf 3195173)) (node (node (lf 101716168335497) (lf 8560172030501967134728) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 9224480053213180903534) (lf 114912724082885) (lf 114912724082885)) (lf 1639378441600868428) (lf 3473761))) (node (node (node (lf 112711552966797) (lf 963880284506996808) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 81369363791892) (lf 65424633258023) (lf 65424633258023)) (lf 102762974726248130400518164) (lf 66528440393833)) (node (node (lf 47832447000599) (lf 8043744278822639026216) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 9224443978236673507354) (lf 8523341879) (lf 8523341879)) (lf 104576584825608357357961242) (lf 3318163)) (node (node (lf 121506572181645) (lf 17247928370) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 1126029657402867762) (lf 40136939708425) (lf 40136939708425)) (lf 1826977) (lf 3350935)) (node (node (lf 11879686285) (lf 76969169682444) (lf 11879686285) (lf 11879686285)) (lf 1695823) (lf 1957999) (lf 3457393))))) (node (node (node (node (node (lf 141837671120900) (lf 3408249) (lf 141837671120900) (lf 141837671120900)) (node (lf 130304007577741) (lf 76971317280780) (lf 130304007577741) (lf 130304007577741)) (lf 52232104501263) (lf 13503584177088541343790)) (node (node (lf 918828892453732493) (lf 7895963147455695224848) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669463) (lf 1125981278890770452) (lf 135802102669463) (lf 135802102669463)) (lf 120960776315028) (lf 136905775456441)) (node (node (lf 10256777044239291965446) (lf 6715425585324827770924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325179) (lf 5503336484) (lf 17114325179) (lf 17114325179)) (lf 138003676356811) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 130849266352161) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99135754527527676485877768) (lf 7453376426261984362564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1712289) (lf 3522881))) (node (node (node (lf 4764803079) (lf 878294295977984016) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 1125976880844800012) (lf 16040452263) (lf 16040452263)) (lf 131405532684431) (lf 111225898279995991998988336)) (node (node (lf 113261375897743) (lf 7822194189957278826520) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639513) (lf 9224416953340374351892) (lf 8120639513) (lf 8120639513)) (lf 103367511432038939215151126) (lf 1144052860663447770)) (node (node (lf 84628054144109948558278664) (lf 8855337969871575646252) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564849) (lf 1062940778772709414) (lf 1564849) (lf 1564849)) (lf 6241755165) (lf 3277077)) (node (node (lf 1319071) (lf 7231790284410349322248) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769540) (lf 9224281872839343685702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1621357445551554600) (lf 3490121))) (node (node (node (lf 92919001391241) (lf 878300894658461736) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 78070828908558) (lf 11879702701) (lf 11879702701)) (lf 7583965201) (lf 974931)) (node (node (lf 7674638256168252850312) (lf 8043591149838238384156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393243) (lf 882787995840184342) (lf 138001394393243) (lf 138001394393243)) (lf 5973401625) (lf 69827243663455)) (node (node (lf 50029859676187) (lf 666609719321985036) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463588810756) (lf 909835981346619442) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 6376054863) (lf 3440925)) (node (node (lf 11678318759) (lf 7305658325498614562824) (lf 11678318759) (lf 11678318759)) (node (lf 1053962173398212802) (lf 1126027458379579474) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1941739) (lf 3424597))) (node (node (node (lf 24740957888523) (lf 954870335466537012) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538661834789) (lf 675621315750838292) (lf 33538661834789) (lf 33538661834789)) (lf 1744981) (lf 7986667575)) (node (node (lf 117108257235091) (lf 9298086841542593069086) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058205) (lf 1107970178647736346) (lf 12685058205) (lf 12685058205)) (lf 16711884953) (lf 1056889)) (node (node (lf 981886983952629915) (lf 88521021472794) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762355195910) (lf 130849266352178) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 778333) (lf 3162407)) (node (node (lf 1044931881915957384) (lf 1071931485487513608) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 112713566560397) (lf 139104127639757) (lf 3211625)))) (node (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 7305793435686459179020) (lf 26941189316623) (lf 26941189316623)) (lf 114912858300615) (lf 140203907735759)) (node (node (lf 43432789811215) (lf 7895981161854204739600) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968320663) (lf 882786898610257940) (lf 135801968320663) (lf 135801968320663)) (lf 1761367) (lf 1153058410315055288)) (node (node (lf 118208171548823) (lf 7600869300864496861228) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 891820483057057828) (lf 12819226783) (lf 12819226783)) (lf 1126021967399051466) (lf 3326217)) (node (node (lf 86441664369572614550798350) (lf 8657993810) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595147973) (lf 909834882371895364) (lf 128106595147973) (lf 128106595147973)) (lf 1925315) (lf 3227973))) (node (node (node (lf 2617434119) (lf 878294296514854936) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 6124994650483552600078) (lf 105015105872015) (lf 105015105872015)) (lf 8781650092566125297806) (lf 132507192074449)) (node (node (lf 44531361898509) (lf 7896017195049270280216) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622839) (lf 82468875304982) (lf 16711622839) (lf 16711622839)) (lf 135804250415255) (lf 2072701)) (node (node (lf 84122774184073) (lf 8855419034664868462636) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548449) (lf 882796794214907942) (lf 1548449) (lf 1548449)) (lf 14832853149) (lf 3277079)) (node (node (lf 29140078370853) (lf 6124994647185017716744) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1044943972986585158) (lf 1663051) (lf 1663051)) (lf 136904835899561) (lf 3244363))) (node (node (node (lf 92369178460297) (lf 918841537642201128) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686313) (lf 78073110609934) (lf 11879686313) (lf 11879686313)) (lf 14027448465) (lf 679987)) (node (node (lf 10403111059) (lf 6715371534432717832222) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261210) (lf 9224281846451064619030) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8120901705) (lf 115457138711701987074490430)) (node (node (lf 10404224882845128286218) (lf 88520215904270) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125908377215173) (lf 1071965570347876402) (lf 125908377215173) (lf 125908377215173)) (lf 6375989279) (lf 3359007)) (node (node (lf 31338833174565) (lf 74772294025224) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 130849669234770) (lf 59928551710789) (lf 59928551710789)) (lf 16846250187) (lf 3391835))) (node (node (node (lf 42334217707533) (lf 900827140072210486) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 81371645378580) (lf 64324987297813) (lf 64324987297813)) (lf 46734814781461) (lf 136905775308983)) (node (node (lf 954848893111279762) (lf 8855247895680004816936) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16980091037) (lf 7453376403172240179226) (lf 16980091037) (lf 16980091037)) (lf 52232909905995) (lf 2105593)) (node (node (lf 15944730714125) (lf 10805198898) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263121064130) (lf 1062977062656868402) (lf 113263121064130) (lf 113263121064130)) (lf 761937) (lf 3326247)) (node (node (lf 15704998060) (lf 639588116256112652) (lf 15704998060) (lf 15704998060)) (lf 130306155323533) (lf 139104127590605) (lf 3244397)))) (node (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 891789699818504204) (lf 61026049777679) (lf 61026049777679)) (lf 114912858267791) (lf 140203773255855)) (node (node (lf 81605370723245044522893318) (lf 6346382606463792283672) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974220062870) (lf 8560181044298291658772) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 65426915254295) (lf 8523833403)) (node (node (lf 819742003801809042) (lf 8855247897879028072492) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 516145) (lf 108857154650148) (lf 516145) (lf 516145)) (lf 1126020867820175514) (lf 3244303)) (node (node (lf 8191075032088930599054) (lf 630578717978099720) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 119310502125705) (lf 1062957271447388228) (lf 119310502125705) (lf 119310502125705)) (lf 15906676933) (lf 3162439))) (node (node (node (lf 22541666164743) (lf 900827138058944536) (lf 22541666164743) (lf 22541666164743)) (node (lf 1450033) (lf 6125012664882062114830) (lf 1450033) (lf 1450033)) (lf 5436465229) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849072140) (lf 6346391615862070296604) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 882787994900512790) (lf 16711622825) (lf 16711622825)) (lf 999917878962077846) (lf 139104127525053)) (node (node (lf 119307280490633) (lf 7822338320538517733428) (lf 119307280490633) (lf 119307280490633)) (node (lf 9445588753034933305504) (lf 1107976775717765158) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16980353229) (lf 3424537)) (node (node (lf 1315079681447600132) (lf 747672307484622856) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12175256455500821782538) (lf 1107996566927065162) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 132506789159081) (lf 3391821))) (node (node (node (lf 1006739467) (lf 878300894926897196) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 909805195557945358) (lf 16174686377) (lf 16174686377)) (lf 16174948553) (lf 7852433461)) (node (node (lf 46731190542357) (lf 6862963501421172195358) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 1125982378402938902) (lf 4094074925) (lf 4094074925)) (lf 14564384969) (lf 140204578824383)) (node (node (lf 102815008792731) (lf 891794098737430548) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026937276696404162) (lf 1044946171204288562) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 17114587355) (lf 3490079)) (node (node (lf 57728185999397) (lf 1107960283043086344) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 1126035154961088594) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930637) (lf 3375457))) (node (node (node (lf 81000834017453136196747268) (lf 927848738104918074) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 747678909788897300) (lf 1499191) (lf 1499191)) (lf 64327135043605) (lf 136356019486902)) (node (node (lf 1237015) (lf 8043699242826365239336) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 909811794909413402) (lf 8523341883) (lf 8523341883)) (lf 50033349713947) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 7785037857) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453701) (lf 1071986461069115442) (lf 44535120453701) (lf 44535120453701)) (lf 1827037) (lf 3359031)) (node (node (lf 59927477723173) (lf 675616915422625804) (lf 59927477723173) (lf 59927477723173)) (lf 8117504253868195217548) (lf 8855504637150434525356) (lf 3285391)))) (node (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 11879702671) (lf 1062926485121810444) (lf 11879702671) (lf 11879702671)) (lf 122609439694991) (lf 1144045712696787118)) (node (node (lf 113811198828687) (lf 6715371531134182948888) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 1044916484390404116) (lf 8120639543) (lf 8120639543)) (lf 65427317907527) (lf 140204713140411)) (node (node (lf 963870386419851410) (lf 8043618180232095678508) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1056817) (lf 882796790993535014) (lf 1056817) (lf 1056817)) (lf 6241869901) (lf 3440913)) (node (node (lf 270367) (lf 639585917232857096) (lf 270367) (lf 270367)) (node (lf 119310502109321) (lf 1126007667170099268) (lf 119310502109321) (lf 119310502109321)) (lf 62129453998121) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 878300893853155356) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703085) (lf 7453232281387094294542) (lf 7583703085) (lf 7583703085)) (lf 5436448841) (lf 1007733)) (node (node (lf 97316511015049) (lf 7822194192156302082076) (lf 97316511015049) (lf 97316511015049)) (node (lf 11585104751533025091634) (lf 1062931982679687190) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1777753) (lf 9445872513899808129212)) (node (node (lf 7969822190145161576584) (lf 9150539922645040398388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 1044942872669356082) (lf 1613893) (lf 1613893)) (lf 6376087639) (lf 3244315)) (node (node (lf 1324083581899038726) (lf 1044909887320260616) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 120410416455883) (lf 9224480033421971603530) (lf 120410416455883) (lf 120410416455883)) (lf 1117024664621220008) (lf 3195219))) (node (node (node (lf 5033287691) (lf 981891932693938220) (lf 5033287691) (lf 5033287691)) (node (lf 3959857203) (lf 78073110872078) (lf 3959857203) (lf 3959857203)) (lf 5839167571) (lf 8121147447)) (node (node (lf 10182981046451145187332) (lf 6862999530218191224862) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685107373) (lf 84667898675226) (lf 12685107373) (lf 12685107373)) (lf 16711885013) (lf 9445881521099197104318)) (node (node (lf 102815008776339) (lf 81372518449172) (lf 102815008776339) (lf 102815008776339)) (node (lf 47834057990151) (lf 1107996566926999602) (lf 47834057990151) (lf 47834057990151)) (lf 14967038111) (lf 3227941)) (node (node (lf 128105521160359) (lf 882780301540491272) (lf 128105521160359) (lf 128105521160359)) (lf 130306155323595) (lf 1639378441600868396) (lf 3490145))) (node (node (node (lf 94568470151309) (lf 981894683016511560) (lf 94568470151309) (lf 94568470151309)) (node (lf 65424633159703) (lf 1044916484390141972) (lf 65424633159703) (lf 65424633159703)) (lf 119311307415701) (lf 113643749955258445950812216)) (node (node (lf 47832447049751) (lf 9150548923247225389096) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1107970178648277018) (lf 8523341855) (lf 8523341855)) (lf 104576584825608357357895706) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 107757643005985) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874311) (lf 130849669234738) (lf 57729796874311) (lf 57729796874311)) (lf 1810649) (lf 3375425)) (node (node (lf 15906250925) (lf 1125976880844144652) (lf 15906250925) (lf 15906250925)) (lf 52232104534087) (lf 69826572574799) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p22947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b406440c7835a031a0c1c1a903050d5619c8354818b06b40624181835206020bfc1a902fd06160d4818487870cf41e1419d834e06720ccc1a7033118e637886388c6f1bc431b46358de218d2319c6f10c650d4e19c835286b30ce41ac46eb8dd22f7a1a8c33906a10dc619d837086df0cec1b743c1867a0f021e3c33d078d05060d58140827706ac09d413d835604f21e2c33d07891b0637686c08d271bbc34946e18dd61b82348c6ef0d211a3e377868e8d1b1bbc346468b8dde1a2a0cbc1a7032d066e0d3819a8dbf1bac36f46dd8dd61b7235ec6ed0d791aee37686ba8d731bb435c43ad835a0eb2627c339192d20261758c4e8f0f0c842ba88090f0d1dfe3bf832097af0c843c48786970b109c1b94645817a020a219c4330c8a2e143278bd68c8b192c3268b6a8867191c324864516d910b6219857b08591c5e02e87168ee720643b94cd993221d725fdc02d17f5335e2e3820503dd2fe65fc83bc8df31be40034cd5844a072a647cc8f06c9334e00f83468e331f5438c4cd1805a01746614ccf89460da2666c01f06911fd640187f48beb0f242fa4ccb80c213ec1de4cc983861bee00386fb0ed9331e00b81b2998b126c0188cc386d21e66003879910261bd23f9c8130fe533062478368980b0dec1a24717831600a404b8007180a1c5a3d4c1a101ae0a8c096473d825a0e1c3d4873c98c30944062474f8f661fe21d6c45b04b2031a1d5c3ab0b0a0eb235fc2ef0d7d1c6e2248c608633063c3a788190e361d0c05b831902e932fe228852b0b1118a63748628997b06ac087819c9977116406241878352061a64bc595192d32e62bb857b07f1327e26b855b089616221edc341087e0f6a0c8c575193e064216ac1a105aa05240b94cb7898e03ec0944c1f834a01b4293817694f709ac1378a7a829f001c60f814e8e430a9c26985750e4204a265ac4db027932ce069848686af0d4c1ab859707f132c611281f08e8b1d141a34caf87ce02023d4c7890f5132b606b8525193532ae1228447016d1d2e3f0874a9953174c2c8475986960fea384c7090eb1329e1c880508e6b068439a4ca58996068415380d70e6b04b439a81729937068c64d4781864204ac3c0873790161cda651c781064131e663c83208e3f068c09680bb0e6e202c38f477790321dda629cc5302e91cee3f0873a8c5708f43154ca1819a002a64fcc9d0fad1c8639b880b0fb51c163828720993b20643a74c9b825a1cd40bb4c99825e032c08d4c9787420d5264ac3490f271e4c0da47238e121c8a649c59709051ff61a287458f2606ca39ac745102a1cd22fdc7050ff917e62fd858b0bf11e963ff87a49923033c0054c8f868e32363c5879699170914223862a991330840e047938ec61d963ea87928e03007c3b287010691321e384873c990b017c1dc4c8380861d9c385c8110e152f961378be499031bac2b0858898ff16d43494c7d8a4214fc63b42f9898a1b9c14f82f90cca31ee190868118f31c0c3c04c6b88a231aa63bcc5302ed31d6225800b18760ce41d447df8fbe15d2639c6e30a3a1a64637c57518de1b2a638c575184e31be40b87d698cf06a42978c6698db06a41708301066d0a46184829098d70d2c1d44c698c9e27ca633c5550b11319626e848698c70ce4225855518c631542c483bf09ba0d621fbc34b0a620fda31dc6f10c75318e294852b06b131861df842a98bf03340764c5d8c46181262dc64f14d131562258c550b1131661df83f898af0ce41ab4c55871a10aa404c7090fc50a460e282908e071c0c4044c538aea1d1440a87d898a330f40b84c4f835214e403e81848fbf1f643e2c8150f891c1e38387df0ae931362bc842a98970d2c24648179032205a624c3bf0a211cb6409872c86e70cec1b949fd8c9a27f239fc8030e7d311e2ca8356988b170c621c5930b2104e60d58138832b069c0ca4c418b86164261fc40306c930f63a583210e0e1e1261dc33b001504fe0d584e5027d30e60d5813e986f100c5c44c35834e0c140ca47158e2a204c3d6479b812e30bc3cd4c338ba21642618c3390015284619c833d142130be4018716985b0cf42e983c698571b4433c477990321de2614c5c90b210db619d836c8d9f1b8c2a686ce984f1b8c3674c25902a1d123c1c6e90c520c843fe87ff0f051b9637286e90bbd1f2640c87c88f7720643dd47ed90221fb2397c7f70e5d1e763ea879c980f301c1de46f78dee001a611c1b518431d6c3b34c1f980a1cfa380c7010f291bf600386fb8dfa1bea3b7c7010edd30763b783690e021e7a60dc8130e2930660c4811e8f7f1e6440987be8f5f200c3d74c17803e06da60ac7010ec91ef63c587bc982707cc5f4c00717d206da392c8110e49054e02c816f02a51f063fb87c0982300cc0e04c0f8196002a606c02b042e070a605c37b06c900560b7801501c51d6e408875a8e2320443884c098776301e00387af180b200c37b4c03803e06ca600cbf506891ece3ea87b297ff0f3c1dd4bfd80c20ef25fdc3bd06d22fe64c887ac97ef0eec1a48bf58f561e2e408878a97e700741a44bf1817a02925f7c02f04fe07025f6c1b517d7001c5f4c75b10221bca5f3c3cf06912f9600d81b69323204c3cc476990261da24bec40106d125ce4b9864f0c8225f24b9c9910c8625ca5f1c03303852f86247846497bf110c121859f0c51) (q (ReplayFast.packedGroup 6 0x377610681ec97eb0f445fa83489bb70b340b44dd98a72061a6ebc4570c7108c611881ca9bab2d2c1be8b3e9ba711242174dd18ac21b7a387c70f0f29373e1be83449a5715846954dbb9b7632c216fc1f105be07b26e6c21d04ae071a6e5cdb103de17342164dc983c2071a6e3c4d7193d371620283bc9b87174416686ac9a7b17441138d3c9b830abc3494dbf84060b1616281ee9b73071c6dc81f09b7b0f8c1c683369b77071c6dcc1ed06020aac6d74db783e236bc0f64db5861604542af819c8e2b0ef438a80969b67158c2b2861e9b63174c0f74daf849e0b7c13a4dad86d610aa6d5c1ad034e08940504cfb83a206fc67d87669b531134309824d0c71369e1bd85a706ca36963ce87e89b47115c3194da18abe065a6cfc6d10ce532de30d861f196e071a3a2c01f0e8934ee13d8d3a9b3b02f432280811b370bac0c14d99849607b2337c5cf07890e4e33783929b2f135425c4d95821a04f2338c55d061a19c436e4d2d87ca34b26c9c2590191364626b84e50235363e273813c9b1b050462784889b1712d41b94d8989ce1a4a6c3c137073e01426c2c2271a7d360e316861c9b0302140408251018d32fe0148c1b0e5a025c655810692e7077c14281c8929b25cc4a642c792e60b1a64fc973197d31b64b98c9e98c725cc6314c6792e6319a62ac97318d916264b98c54866f25cc2c4427592e60cda139c275065609ca6bfc6390c6609340ffc1ff03d935f601683649af713ac1fe83c698df0f24465c3fd078522ce4a088b301ae232a3c9c01f0f260d1a46bc55105fe31ba45bc8b711b6052446b4d79817a01426bbc5d11aeb0b340f745d98bb224f26b9c1751ae331ac6b7c7050e9135b615384d30d0218a46b5c5fb101935a63b283469acf174469e45d98bb224426b2c48706a5358e00d8d4e9ac3007c1a24d5f8e061f5a6aec59b0b31356e0bc80cd01e533de2478cf69ab31c6404b4d5780ba33e26aac3e707851c7e01e871e8b63013c2d8805098a7201440b86ca85b7068416d807118a5354e0c687090ae935460e981be9a9f09bc0da47fd803e1ff26a6c2cd19ad352e2e085909a93062c04b4d4783a634326a2c217005606fa6a1c05d0df935063ad8c029a7f171c10281ec9a7b0b340f84cbd80ae32f269dc6fb038134e62fd881e9a6f1d8c32b81b69a6b17141f583c29a67009c6914d31991a0d92697c5c10c3134b62e283c29a57185c37042e7834a1f643eb87050e6e02e418d812c830306040c282e701e134a612686369a4f0c3c0cd4d25809a0ad40a04d238f320d92690c3750b79347e20083b89a3b048402a4d1b8ac210a268cc3fd0c3d345e0148d049a2b18ec19686c09a271be43a08150929b0b941238336929725344a583369a23114c31d4a7788da29da687c4e102790a5e01682969a1b00bc0e0400f804a003a685c01d19ca2fca684c375091e0dc2683c3b90bb61812682c6f719f21ebc40c4d03882a33c2680cbeb0365205635686a705c61b021c9c2af0d1d0c961c9836e852f100c40a4295852e0c9414a4815902a0d9267fc14d012d0e3e2ca838f06a933f6672834890330dd440c4cfb8eb632b267ccce5068933de3ce83688507077c14181c899eb188c2d346f18b6207221d0c3a10de130061b9837107fa0dd460083b899e70a9c3c34cf187160dba656c1d1195931fe0088c7e99df1c0c40e4ced80660d9a675c4d90d1d33a619c85950b21339e097805497eb2fd41dc4ce58f16001a671cc770d51338662886cc99bf09dc0e681c885971abc2f1400f801e1bfa163c2c705960cda66ec4e701e1336e29d82ef030d333e1e78013068932f60558074997700c41b34cb7889a32da40cc81906dd32de12b863a97e70f3c2378bf2996b0764656c011036532ae2478ca587fa0dca63fc0230df931f611881c698ef0bb43604c7388ce0d4a313c5fb0c4d3146383882090330ff41dc481587720dd41e4835490271bd44c88366902303340bc816890170cec648480387aa0ee23ffc5fb0fb10c660d083188e7b134439e47f7834231da3f7c1a118a11f9e0d08c7c8fcb0bdc639435786720d5a390c1a30e410a4615582908fc300c466747d5899a32b23e8c52519491ea626687a88f13068c65b43db8a460f6a315c6e90c551bbe3778c7e8d071b9c34146818dce1a020bac1a102e905ce0d0817282e306840b84177834205da365c6e30d951b3637186cc8d931b8c36440b5834a02d233fc6e70cfd02ee0d280ba816f069405b46258dd21892096c1a30259049e0d181268253068c094412b834604aa313c6e90c4d1dee3c4877a8e9b1e243a647a78fc21f423bec7e10f4d1d5e3f087568dff1df437f472b8efa1caa387c77d0e1d1cc63ea87308e531f5439447b98ffe1ee23b8c7ff0ee11f2e40587ca8f8f202c3e347a390161e8a3e7c8150f9d1ede40a87b68f9b20643e647418fee1d02393c7f70e4d1f8e40187ee8e27200c38947dd90261f9a386c8130e191f6e40887e48aeb1f8c2ba47d98fba15d23ebc7db0ae91e163ec85748de71f5c2ba43218f0a0c82003c6f3000d1bfe37f80068deb1bd4003418d833e06320c7c19f031d02e60d280b88e37157c65e46ed8aaa1c6a35fc6ed0d7d31860d68c60992f06b465d4c8b835632d2635c1a519550b5629082d4988f1ba46454bdf89ba31aa1fbc45107ed1bc619c8c468193) (ReplayFast.packedGroup 6 0xc0c0e548e191c209d274cc5770af21232749c5810b0a1232499c6d10d4d238614281dd039123762c586190bd21a9a454c93311ba03ec45448af8ab2065a44ec89d11c203e445742ad855a04f244ec0ff01fa2272309c30f033916fe1b58e9306d616fc22686130c6d3a4e12685be9cdf14b435c4209844e0b7a103c209040e09d26f4c1fd04e9077e2c58e6f03da071c0e581df1bd236ba710c28f039216bc33b4d2989ee0eea4c1c58b078e38847498982873330241cc8e0b03c2103c0e381c91a520e4c2df46f19caa0a3c3784e97883630b233ac28f0da230ac0e48675095e16bc15b86929d2b1b444c14e938ac210c2748c7631a9d12b61ca84ad06e13a3e24184e101d93a36294853107893a2e1e783b49d1304d402a4e8789be1a2a742c0610dfd3a0e1bd8cec882310441f083c29d0307cc6ee4ded98560b146f68d9e98130e641b8448b89ee01846044489891615fc2444e7f80c2204a73ec1b50cb616a273dc1d306f61e4a73cc2bb041a07c20b1c3eb19ae34d469f8e4b040a396c1818163059e184c17185f89307392c4c14e77878a0f246664db199ae34d469f82050c2636e24c1c58b13060f12671c58b1b62335c67142c584020b1273ac3e9066d092e125807e9ce7371c1e34e5f945611dc52f4e5b8b1a002a4c1c3e9130528b6236846f145938c60718be502da07cc0424e0d83fa08840f64c778a5a31da14bc05f052d0f660d283d899e7068c67947ff8dd21ffa3c0c1a30f0131ee0d18c7a994706946514e0780be381a69dc02f1a7536362708d8c91af067c46b42db8a4e0b6a39ec1a30e791f962a187e49abf068c6af4dbd887238c26dcc5c31c1935961c58dbc997b36e40e547218dce1c8217dc4491ac90a0617d828092db0f944b64c0b805a302a006c00d197938fe15b8e5e9b07134c72d41e989c238fa0f3c1e90662079a2c1c5c90b0517062e08d829b2b0ab46ca4d978aa6365a6dfc5d11b7d39c601981be8ddf0adc3774e358ba60f126ffc30b1c6937661758dd886270c4c6ff4d89857236221c9c4d90725364e22d8d929b1f0ae46c74e6f8ba607c2692c4e51a491afe29d86be9cdb004c1c183469cd7002c02880cd019e0ad409e4e69867616422ddc62d0b750b162e882c49ccf0dec6b04d658b0216142258d648a330f9c657815b0789145e28c85770a2d39963fa876a9cc70a3c0e54e61899e16743404e5f89be1bba72ec23d0c51395e72b86c09cb70a9c3404e59811210c272bcc450d79395625a83709ca71a64729478189a60a9c3c04c478bd216423ffc4470ffe311a1ecc44100da1e143db83d89ca70bdc3654e51802a1c9400348c7828a231a727c5c10c5a186a621c5c118850a0607c829d050139362f2859099e7134c6794e4b8b8a0fac1e2491d807a2472724c1ad035201fa723c6c11c85328e1518ca298f70a9c2698c7a9c8b034c0b94e438ba21aaa23ec47d0c8211e2651c03b0482328c09644a78fae1f2c2534d5f8dce0a9c2698d5f0d0139062da863a866b06b40d4832f066a02041054e3f81ce04f271ece2700661e7c1b24dfd9bfa0cda71dc24704152c565358a6f08de2c52535c46d08e229aa71cc553096d344e0d0819f1a2501ce0d081a5000e1c440394e37844a071a71ac1151c67157c0cc4e318986151c2ba4e2f80aa031a716c5d30785376603e8dd89c57017437f4e298b9a08b40f84e2780661bfa712c28f0461388e1b8844b06e538861e28449078d387e1c883709b9f004c6e74e1d804210146034e1b8f6a0ef270cc46701e5385e2378c8e9c2b08a410f82749c270564042499383e60aec0f749838b9e20523b0c7270ec125b66968555078925ae09a804e8f7f00143df495183f2331a4a5c1b718422f8a3dfc3690f7e11922c1c6d10c310ca6194864f085319044bc432992a20ccc1978335065210a402c894a8853160c2144967835a069c20e80a292a310a44b3895100ba160a4b3c57d0851251661081b28b0f07443fe457d835a069c0d4857d0101160e4b3850d132515f61df80a2885310a44c1805f12a110a62148333065e0cd4194898300b6252c0d681a9010110a60d681a701460ff4050857d0b0e36ac11684291306018470981ad079215f42c38583035613ac4b3850f12da25ac1668d7719ae07cc1da83f50f56329c3ad8cad1289384e02d8333065e0cd4194894a9327264c31f898c9adf05cc0c68c9d0e85328e39b8ca285ff154417f818e816f05d46b780b69c230bcc1904e0f84e203d2706c3eb0bf21a8c1e24deb889e37aa154c2b10552072201cc7290eca1bf40708039068d061e0b2852f030d382e1cc836e9c13013c02a845918c1381e0168e058806330a605c409181512f612284470c5112ee25e85790975380e19c833b0afe16041d34e0186760cf4225842a838b0aac12481c503d537fe2b2819c9bfb137426a8370845f08bc050830b039537ee20e83c29bf309346d48dd706dd37de2e5842107850a2614481ca9beb11dc1a380e11be71cac3ca4def8a76060a6acc44d0c652d6e6ac87f8969f37bc5a7840508122d1a5a7cb5b08062d3a6f8c3130aca066a6f7ca4d148610045224ded855e09d26f5c24b013a03126f4c5d306120c040f84d2b862234aa6f3c2e303dd379630c8de38c3e3786126863a9bbf174c616c3c3185a0dbc1b98dc78aa6371a1a2c3d10689))) (q (ReplayFast.packedGroup 6 0x5821b3c9911d6d06b61ad83670112162c20383c3078a155423580d30a32113c21881ad07fa00b400f8e1706f611bc3df848f0932193c325864117022dcc5c185011b3e1a1419b446b98b63344065846a99a3193c3208a8298b7126c00f858b080e0f0c1fe835b06ce00b40048eb5198611b4327805d150632845724a8780ba348a533c49b19a125ee068850d150d11a624d8d7a880f0d6c1b38161079200b400f840708d211bc66687950dfe017423580cf12ef19043278ae488d719043278ac088d3101c00f83c9005a11a402e86ff0f2a3334236864f1ac511a623480cb019e316a234c00914ce32843278aac880f007c1e4802d0b16002424d8d7b08de11b4234846b1da63284646837d06ee193c4bb897b080e2b92646cc8d1ac13b4e3278a82880f01740c58cc30df2101c39785750206041c6438ed29af71efc6bd87bc9dab231c113828503953b4e14e812c9da3359c16686170d593b2e2578d9e9bcb162c6f24ec383a6304267ac1d319e939f655e80cb14fd388655880cb14e136ee6d58cd58b1608961128dbb19a90d9e0b08a2d079204dc75886411cfa35843c6899119763aa40138367091e1264327858b17023b0c7108ac09cfb0df473e4ec39ac21e343b48b290b0e074475dc1f31bbb37740df4ea98c8239f632789d49b4b0dec4df4cb1839a013a559c03115652c0e58481d5160528b62be8d9d0b160f0c21083fd026e1c2c74f8ecf1cfa28b40138bc317362f3c0ec83810b2e0d946588bca945b162c1e1842107fa36942cb8b95145a2cf26d2c643004e2d9c5b28da516c539f62ca8b9b0b2a107a385c58b07860ff419f8ea90b323b3c00f8e9f004e0df41b287970e161d6c0218e7d166a089469f4e7d86fa009c1b287970fb61d6c00f8c8f1cfa190c5b14e7d83b239f2754c58b07860ff4767801f1d3e009c1be83650f2e1c2c3ad80431d76190c7548b349d773aa45914eaf8c862cd274fc9cf1c6f190c4f44df58c862c1a6d7c26f024637d22becd9d0b160f0c21083fd026e15f40b0864f0c822dfc4ea8b43004e16542cb8b7316f236961c081d91a1b0d94658cda519e915f62c583c30842104c1fe83c50afa0cfc686801f0c9e191c325864117022e0c4ea802706fa0d943cb870b0eb6010c5948ea91962335471b85991afe36e416482851b5d010e0e88cad1d66010a73bc0271d85358e54180cb1581343632789b9161a009c1be801308da323a3fec04f06ea07343fe45e18bc2167c601475f8ebe1782516c26b03b20e040138011145901e61e283c30a32113c0638d81065a056c03c4b1b851e072258bc1ef03920aec13b82609533140419b40e18186038407280808a333b24041808105d63a7a09bc0a31b3a04dc28c4a959756190c5a44a7b8c9e2d4209bc0bd01961634650858b1d623abc2d883c7035604dc6b14519817a162c1e283c30c8a020420980e518ce16c46c382050b31107e3218b3c87c303940738caf00920d4a099c47f1d750386061844b00a1028e2c58133019e367405e85191d920f2475885b1024206ac05183c707fa107c1f083a500a607340f08d0d01c22c5c54a8bab1d7a2e22070cb1b01c22e2c54c8b51003e11bc1348c9481c329ec0708a89003e39dc64a4d0d9d963b3c7688aa115a62da459a801b04d209ec0da8c211a193b463218a7d1d7a2cf2767cb071d9b190c58e4ecb8b160584320864f16862a0c560846f1d69038600d826f08e203820b0c6410c9e2c32051c3bf02c2028a764c3c502b602026cec7611d8d04ce6ce813301a13abe1df8eae866b0cd47244d9d9b3a3b1e5238ec58c86297a75dc39f06a5367606881330ec319043278a4e8267162c05e87611d6216c40d581090266028c6b1c41f07c11d8605e83c51d763672070c0e10ec2358a58dc64116352e963208ba49d870df41b24df586fa37d2533c64114cd3b0627b8e851c353afe24d89349d7b006c137847701c237cc6664d3186f634c473349b1804e00c44d84e658c0a39946a84ebb8a5e0202757c0bd1d5e1564051470f88de011600f81d90046048c1c18e6d0e1e011275cce810bc1269e008801b134d378e2c586d11bc6160a3decccd0f7a119275bc49b00620da275ac49b00621efa119c0a304660662759c1f30152020a758c3e707d61662718c26f1c6139de236846f15311efe00f8cc306d21efc3cb84eb0f1639da754cdab1d513396736802319c93abe05e8bf101460c3c0cc4ead840a1912755c22d17e13aa611281de9d4f13dc2328e850f853a96237837b1d4700741a38c8d991a32ea750c3fd1d4132ee24d8cba9d430f1c27584649d3f060c03e8e9e80f3060c03c8e9f8a5e0f1274ec5770afe12da29cc07f010614e40c145bf83fa07ba172ce0b03c2071c0e483930b7d0aa62c582a905ca0b740f74e9b87c20cdc20783c29cff0f3c6824e7584a609640414e5f88320f826cdc76517cd123626a848c99b300c437e42a9855209c22f1c1b70bc61d7e3f1875e945b06d466c836487df0fbc0618082926b00c473f48e394be28d452c8a3b00620f3c245415d82ba37ba46fc2230395231e2c58209044e38340e581f1060209d21f0c3e11ce923061f083c3089e02046cd8082917328b472f414d86023a6a0a3c147029a22e40a488e2829b05344634147918224d40a388de9bdf0b840c145f98bf202141718dee9d37) (q (ReplayFast.packedGroup 6 0x162c0bf41b184de0164728417f957a09cc5b98b09019e09bc570817f036126a60168033145236ec538497b80b229a21f0c64f12f60f841bd846a88d30f5c234497b81ee0064327858b18b60dec65d87970c961e2c60283c912f60f124c1c0751da206ca462c64f0e17028c3208a0c8a3328046dd89ee87c311bc751433596fe0304594406784de2f9403380e285c307e45f242cf826608260678ae4836305bc462417f82fe0b840d6c2eb03dd03062c580c0826728d46dd8ab481d7015c37e40c1844e08240f681c7049e082a051c1ad03622c1c0d680a3018206c41f081430b2a162c6aa83e7078a15544c1808906b603ac218800307fa165c19a801b002229f406589cf15763834099818b0c760cdc746850106a60b3c1ba820d0f350f861cf8a7d00362c1a1cfc00919422b7a0d8c1ad014616542c58d5507ce0f142aa898301120d6c07584310182190c2c58d5501d60f9c1e285550b2e0cd42ca870b163a2f0c0e9801b00222a844f480cb02660f84569833718ce351c746852f01ea1d9c0f982630eb606c2060c1ad014616544c180c1073e162c6aa83e7078a1554044835b01d610c45b18597066a231c5838eb516450e7e0d680a30b160f9c1e280c116d22b7c2868edc8183162c0518d5507ce0f142aa8595130602241ad80eb086200b41fe8597066a0e7c0a1805d1c561bd4661879f1836123c1b2837506a63a3419b847f09c2034428c807900aa02a40608093012a18ec0c4820d023a186c155830d1b6d0e7e321858b014635541f383c50aaa16544c1808906b603ac21881ad15f60e7c76d498386b63ac451648e78c7a2daa3cdc02d0f360d92465c37b0b161e743b2836518de3012396c50d07891a960668aa08b0f0f1c20fc20d07fa1c5a1f5c58b0d5e01740c583fd0dee2fa41e3873f03e613ac0f782bb02a9058e10b8716826f190c5cd40e18b16164c1f58d351c96081466b8d3f1c2615546d4852f1b72144a051c0a3035a030e20f8b9a8147028c06181ad1be9030e0d68b1c81470d6c0b180a307d634d47258205145a33dc04140a38146032c0b180c3035a0d6c2cc86a501c2367451681371b760f244d8858b0c86273c591837d1b9e07442c3878d03e61da46ee40e1805a022400f81ad06b6162c321863f15be2aec5b38b6d1196062c20482c5130614041be86af0d8222bc28389cf0caa038447346a5803e06b41ad8b6915a61a946ce8a2d026e36ec1e489e9166a373c0e8827b0f1a1da460840a382c6030c24480a28d4b2f3c4c68afb15a6102438b820d042e077c59a4407840a335c69f8da90bf1028e0d6835b080e1a946ce8a2d014636ec1e4801f0e5a1e5460a864314fa273c59181d11a9d1cb61a48dcf08ee26a2352c407005a0224139801f035a0d6c208805d1a861be43b187270c8618fc53e8b6716da11dc1378409130638c41df89388823190c56f4407803e06b41ad8bcf16d22a8457d8269080e367451680a31b760f244f48b351b9e07443ca8c151845101e2c5802d0812017437a8be918363b6c0f982c503da101c29c416382c6030c352802d003e06b420880cb0e5a190c31f863d15be2aec5b68b6b00ba062c3688e950dee13ac280873f02aa0aec671472d81961a94016801f035a2da457d8ad30e1609ec02e818b0dea34ec465872d039a07441ba81011a3a27a2208c59901861042385c98d118e2cd2208c6a5005a007c0d680d108222da456f8a7d08ee01746a1857d99fa1be43b183c90e4e38c2208c58b082206b432186491db626345e98e950a02141c19b86851d95030e2be8daf019a06b41ad858b07d6081406186450e1536be06780cd003e06b41ad8ee5011228b405183e91c8e3b6c5b48abb14fa36bc4e74e478a1a0b141668e469dcb06b41ad8ee10a1a260a2bec1ad0afa3b82771cbcb0c862d92770cedb1dbf2da476ec63f16d93b6e321864d17a93b263218aa09d7314341e346af80ba162c3574e81806636c2611c01b04d206d2563c1d3019a033c5468ac7003609a46118d46956700cc55948c18b16385c38b87f11d711bb628685e281870f141e180791d92142406184308d5f2fa4740871681c31bb421880e11181178e6bb82cd03e6390c35785e29db3009c67c4ed78a1a2f1a769c26917d13ad60168eb49da307340548052859f162c1674bc796c619345e348cb805a162c02e8e1719f21e7c1e488cb06c9299e1bd879f0f2a0d946378e668afb162c28683c7073f162c2868ed0835b0d6c2c581ad1aaa0f9c1e2857d0aaa0224075839f086103ae1f380ea873f06b4320864f0b160f9c1e2864b1706143457285010c8e2e040b0835b0afa02246aa855507fa165c19a8411066e299c069807901a20e7c76584df06a5299e6b18a8314ce04cc00889d4835b190432781ad16853ad66a18db08a5f0fa41e2852f01091a966ce86a506b6162c6ce8a2d084208b41f483c7014e156428946a58b161084714822d078e1a9430f4d43805a350a72cc6fd1b6133de22785551cb10c1e019863b0b16378c36883fd0c3608341158d511bda33dc3b642cf83e20b7c30d8307059d36c60e9858b0ec61db4657c1b31d023542075c44b089e0bec1a980eb195d058e6d881629a8f09ec6a348c7918e089c0e582ab038d385e0168e2a9af719046b14c5b8c822a923dfc64f08d719045b94407841a02a404a41ad835a) (ReplayFast.packedGroup 6 0x2acc321813395f62b4c0308e85126a33e43ca84a1092a0f341e58133068d1de63218bb48dcb193c764447b8f8e11ea2efc64315390de632188c480e701cc3278643003e2c72099c47b131e262c3ef407380e604cc55983cf1582193c32185df079e2b040308cfd0dfe1bf43da87631a3e190c32780d30b162c7413481b703e607b445c822d179d01ce0998ab3079e2b0403088e30c9e190c3bc80cb0e2633f437f8cf90f6a1fc41bc837707720eec5108b1d07fe13b40fc847b00e61b943ef47798f8a00cc3bc47c580c233f437f8cf90f6a0de41bb83b907760ffc276847b0f8a257c4ae878491c7190c4714ac1805a38ac56048e382662acc03083cf0286019c3278aa101961c4c37f8cf90f6a0df41dc8d1f07fa100c4718bcf1d5627a2563c6ff1583100c3da8c84956b1ed468f4ab38c8628d2554c3d714e300546f9834894df09a43b1894519be308a534c64315ed28e63278a20946b019c519c64f176904ce32181331327193c58e413382661dda4a2c58b0ec61dd40db899304c104ce09986431289252e2ea833f1ab9251600f80670c9e0b3c5da805f019a193c55082691db611a46bb8d6704f607cc106894a918330840db413382661dde321864f15f504ce32181328e67304c6bb4133819e04cc066801f0c9e1934550826917d207cc6bb8bd4826700b4019803102651c9e3218aa48b0f190c51240df83161be40a78741057605440f884eb0b0d019e393806701be2c1a393c6430e4d1c4e01887128e4f037c0338b1c8d4b1a9457d42e19576032c53e42cf94662b4a0b7cad301962a82051cb790b262dca034cbcb0b2e2e6a033c0df01460a0403480df059e028c32a8059002e05bc03386fd0ec62aec0658a7d167a0b842cb8b648cab2aec0678ade850300b401981d7964636ec523416f81be2da4051c643014601a416780df1182251432a816f00b209a400b858b0dfa1be45f487630eea3a0439381f31846192400a80dd03de07640eb84cd057604ac130814f0e661ddc140494581be2514519c0cf15f5251616780df15a5230616780df1182032c56948c181be2a82051c64301451c4e0168a331b762aca051c0df0146195601685df806611a2051c06901be0b3c56980cf15f601644658017000e1d6c389406981be028c0348a06859f00c44a280170146037c46082cf146a28e4534859714de2b7c02c86f70fc61bf47408b65164607e40608be916ce188c32a85de94df054c76e4a6981be0b3c4608b3c9473037c4608b68946b2cf42ca8b62928b23044a24a2d8ac60662514c3fd198128066a381d30ece1d6c61148c18c860b3c01880df0146232c51080171402336437a876d1836351c5cd8edb08d22cd42cb815301822f2c57d8bcf03160fac311840904be2304049806d029d280605180df1442232c02c80571402165c57d81531db528065758a55158e36ec59648cb973616545e142cf8062232c06f80a3059e019c50349a99b762c8a4a2c0df0146281a465c01f0062037c05186430c9a01a44a28cd9119601644c1cafb1786164c0a98bd4928b1db43b180690c86007c01880df0b161c4c5338d470dfe015c2344713803e037c4a28afb00b21bdc00387130f162f0c2c98bcb07ae07e467c8dcf00ea331c1ba8ed113d125160668aa104d206dc0fc88c59786164c5e540698c86037c0518a2080cf007c06f858b00d21d8c4628a670e561bfc02c839f08ee019a034c01f0e521d9437e805900d20e7e1cf8a7c80d3007c1378068918b23144a2897b8b262d8a4a2cadf00b2007c003878b0dee1c4c5b283d703f233e46e78075198e0dd476889ce918b033453e8b6305c2164c5b2406988ee038c03483488ef328ac6dd8a748e173a04514446994be36ec59a42cf81be2da20d8c6d10d59037e0b082cf01be193c05181b10c82283400b8b430b2e1efc560820916f201640fc84910c82191c5c080070dfa1d6c4d881b31652073458d41b18b2a2d0c5018ab708d2005c06580cf14f206c456d4491805a00cc1694469805a00cc5208dbb163d0b3e167859501be0f8632783358c822d0a0d8c47103610b3e018849b01be193c051864b0c821efc5a18a0d1706165c586801702a62b9402c86fd198626c419a840905a505fe0e989451aa1054e2c58d77059a359c2868e3b05da1aaa06fc64f01be054c0698d7a82a7037c066864f00621c2c00c81530b2619045bc8b0d15ca0f5c0fc8059191a1bdc37e837506fa1c4c3b1898313a9054e00c80310f7e0dec65d879f0c821bfc02c8ae481bf193c06f85930e16054c0bf82cf005a00cc1b0c64105a7293c6dd8b28859f11bc00c82bf00b2001c67e872507ae00545bc826f16150afe320820984122b020bfc9a91ac611b400c8a8114ca0f5c067897b19f9054e385858b02a611bc320803116f211a40b0415380621c2c2c581530c822aa42348a6e82a711b454140df8c9e028c2c588c500320f846bd846f02fe0dec1a3878d0f1e1e543c889910e7e1cac3e082cf000a00b4019802706c2037c50080cf1451037e231816f002a054c06f82d305420afa1b0cea106c10afe0b7864b0922118c095815102a61ccc17a8779057d28a656c8dbb147128065588dbb14610b3e32788c507c235ec2378019014605fc1bd83470eca162c64783fd078619041e48cfd00b2015c16789b19d0205820bfc33f0912)))) (q (q (ReplayFast.packedGroup 6 0x4ce2c58132861b19dc1868dd086bf0e54140c4ab06e104ce7468dfc818337ec20e836f1ce60dca03fc06109ee2ffa039c64116f1019e0308d288063019c0188073160d019e0b08031818200c4099807300ce2d545b2859316d22d8c03f82e104de1954030801b08ee0dec73d83470f261e3c3ca81cd0f5e1cac60a8e17002a18f45038e310792347c5b382811646291c7128b6a85032ac463e8a30826700c4060847300e6019c00f828108de0dfc1af837b068e1e3c3ca87910f5e1f0415f846f00c213dc09986fe86bf0d7c2c987be86bf0a04237807300ce2d6455f80cf15c6018427b864101460dec1a3878f0f2a1e443d786ff0f8204ce232835f077900c606083d3006201cc5b2807f8b2e2cf2018c01f07a62acc01880c100e604cc248837b0f7a11dc1378045068e323c73d879508061cac60a86ff01c62f9402d816d03e6146403f8ec7017a273a248c07308eb25ec5b24133803e00c407b8073073e25c40308e850f3e1e543f5813316ca164c5b1837b1cce24d41b28347079a0f2c250849508020ec43288d130b4616a43ec82430c4d04ce039839f0286028c1bd813287a70f4c060847380e619045a183ff8b2e2de21e9c3d309362acc018801f06f63a9456d8ebf197619043ce80731506033438543d3818201cc183c641014508ce0a78b06818303040398b07018205820a7c641161903060a780c1046601cc32a859500ce0b8400d8b5500c22d8c5b483d304de1954030801b005a100c6a18e17000e2fa43b1879f0f6a1c940fc83650772281c1ba83c918e638c2119c0c1029e16543df8233060e006c51a806109ee19041f680730fbe0b4a1f6c0610806385c70d437f8c822d72183c0c1050301cc6bd423380e60afa0fbc0cd01962ab2060c0c100e6053c2ca823306fe2d8c0088017060e07dc0a18a47140e273c01880f700e6162c6dd8b23050208341168d5116ce1dac20087f518b90a0605e8bf1014207c42b18305033103060fb818b060e100c044807304660dfc00b87bd028603dc503863f0c7a2db45b583ff00e625bc0a7859516c61754033835b0b1603045b3842d0c46239431a8d7f07da39d2060c07300ce162c3688e0d01820a0459143ff8b1622ba1d9c0d301a10dfe119807312e207dc183814f0b2a08cc1d9837f00c20f4e0398a4700e61f7c4d4437f80c200c437a8c1b1d0a1ed43cf840303161c6456d83650772024c250849506fe0e041e983d5034a08ec05d87230ae90ece0398b62860f2b64119c1f7029e1654320823285030c1c2c0857b0a220de2119c14301ee126c2ea807300ce162c5ae806109ee2bdc57c86470c96293c1fe840117022e0c5bf86d11bc6160c30f857b08b608ca0fbc031029e1654039806703ea07dc1cf8b6916c618fc56f826f003601cc5b68d771ace07cc1068be517d21d7402f8769148e35444d441f78c82126c0338073029e16540fa803116e62b940668a8300362b6c039864b1706293c1698d67136208b43ce897d16fd07d60fb8b5c829f01cc0a7828103ea01cc0a7828116850d9e0e98d0085030d9c1d983cf07fe1904030801f00e60b8423b828119f90ffe03986410ca90ece033836700e607da1b3c8e3079e01cc1b38b69003e01cc248848a86cf01cc10441f78c822d520a7c367029e01cc0fac6411679053e2ea83670b32166c55983b3079e007c018858b00c23a1437e8cfd19f21ed43f8847708ea11cc69b865306ee0ee468f81f303f207dc0fa85dd07fe07bc374862905761fdc400814f033e1c1a1d9c367003e2acc1e786410baa16642cd803100e6019c1cf80d304de11dc75e827317ce33f4090878d0f2a016c4c8872b182a281c0718be51c6205b40f981f700fe11541fa851b0a6214ac29b8175116624ec3a385d907661c0c2d587e11b0624fa1b3c36700e62d0a57ccbf91d6d2bde2018bfa95eb188c7324adb80be38121b3cab306ce1ef60398b6886cf0f3c00f803100e6126c2458ae5019a2a0c2378bf31a161ef43c683b306cd2b66039806716a92ace039806716aa28d632088e380ce01cc5ae48158c9e3b32039c6430c9e01cc58e43798b162052107c3c90c8901ce32183790c9e083c0398ab315f6232c00d8067176a238c03087de86f305bc107c64f041e01cc3218068841f190c1078a3506f22b6238cc4030e2d0de6500801b0c9e0de21b4c64f171d083e2ea8ad90b36166451a864f15423b6c0668afb00c22b6c6a387df0eda005c008879d0e321ecc51089e9041e0ff4201840114be3aac5e7420f93d2033457d8061131e262c018836906ca2ff41dc84a1092a0dd41bf84ed079215d41a9872301ce083c6bc8a5e95b72bec4c6859b0baa03dc033835b0b162cd42348dbb0182100c0c5842d15b62f3a107c18b012e024c10780ba95b7188c56d88e5115f22bc61a83130d592b6e6e686348183231c0604ad980e62b0632788ca82df193c0b74ab3819e2b4a54fc0d313252a7657c80cd153d264e0a180d091733b24065864315a51c4e54d80cd15e901ce3218073003e264a039c64f1d9a2acc45c806100e6193c38986430fbe238e2348d4311c522e632788b912bf190c16748e394de3aba45cc71300e62804559864f0c860de6234837916691f7e01986fd1d010de6537805f19b101ce327807306f11f163818d828e2701cc327837906f61b9406680cb0e26) (q (ReplayFast.packedGroup 6 0x24c23441ab884a105c19b41558962040621283728127007c23983cd07a20f2c00f806100521bdc61786f90e5e38ac3da818b0086263c08184050e2e2ff404986af0432084c27981a504ca099c12e8787020e131c0804103966a26345e788c71441037e169804312962ed40d48043131e007c014805d0dee30bc37c87410e5e062c2c583eb0c4e037c131846702da149407a81210356040c0808ddf091e130412d83fd06e2055404983750a7e0f642d14325808a007c0218031118a17545d58325176a0f3c103806114be34140118347166a0b944f443479b762cc2192c03100862eac0608a5f0062010c5d5801f0b162cd44c6841f18590116022836085970ff462e404580862da40218347059601141e780cd064a351c50087670bb219340f98d7715450c9602183470596011401783cf003e00c45d5820704f61a941348649077a263476d8bd314be178c1af850b0a0a0cdc20b8324877b2f1c6b38d77041a07cc46081c2859703344628aa114022da2022c04300620b2c0228b4906672d540608a46808b0b2c1a3804300622eac0228a0106650b2e0218b69011203341a3801f008600c43268bab0666074c6a38a011a761d9c3898aa300ae1fb4286832907920b2a199c03100862eac32686490b162ed4199898d1db62f4c1af850713050d1e1a3804316690d1e1b08347008603345508b69077a11a21ebc7650f6620646b043bd803e00a402f86fd14dd0d1e1a3836180862bea1a3c0430b160b4c1a3859b176a2da44c68edb0c921934616850d17a60f141af8e5f13050d1e169804303520d1c00f8043067e00a41b08b68872f1434725436194de1bf402b81df83be1662194c0cd0b160f141e185030a121434194840f066e10cc511839700f10d1e066804315410cce00f80430b162d8c5da8a9d118a2f1c76b8269078a0f242f142d3808608be0188baa840f007c1e7847283bf2ed40708a2083532ed40a9c0c114bd01160668a9b018228aa021c1610c82007c0d481530062193c5a88b29005e011457280610ca6122c37e86f5040e0f241e883410ec61c344ea80431419011632781df0c962e0c2c987bf02a6181c237804513aa081c02d8d4d1419081e0d481df0c9e2ca4017803116a2164c3df82070ec2007c0a983671a0a07cc1e483d10c8a2832103c1610c8200a40a9805f003e1bf40d481df0b26193c3df8db1165106a60b08641068e054c117864f05a606a400f834703be164c0a980f701a21efc3b08ae512f2339427b89d517ee0f241e8820714190b4e1eb81a9003e0d1c0a980290c9e194c57241a9868e054c23681a9045f018402f8dbb147506a623681b90c9e06a41694207817a19141178333040d06a623086470c9e17742368467003e0d1c0a980f7005211cc37f83d10f6a0ef420280d103522e045068ed516fd0d1e0a9834700be19040dc864f05a50d1e20e81b9068e193c1b043478d4e077c2c98153075e00c4004808900521bfc3da8795068e0dd432786470c9619043df897917062e045a88ce506de0dc44ea83fd0ab612ac1de84eb082a10bc2278e6b00a51a9e236846f0c9e181a329c4f70dfe3a9c3da848f194a2ff2303c0cd1505077e0ef864f00e5054e20e8152882b162c36888dd0d4e108c20a86b1066d160e10e865282a7160c0a983b50be303043b0433383ba25aa197c6c30c0d06a60d5832f03520ccc707415382a60ed6327837e82a705842c183b50c4e054c327864b0c822e0c572850d059a35dc2f88e4282a7189c0ef858b0e56193c323864b12ea1c2c5718b7b16fa1c3c0a98507072e274a395c1df0c9e0c1a1dac5830e560384237846d076a193c014858b150625e450680cd1bbe015c57283fd0dfa1c5c6d8820d197a2ca2395c46f0b06077c327870b8b162a044ba80cd1bbe3a5c57183fd16ee1c5c1068217197a2c9a1dac46d07691776018846d14f50f4e3208a7a876b077c051c64f0145077e1e983cf03be2fcc3c787af0f221f043f186410c9611bc069864f01ee03442ee83b509d60b2c5c143b5876a32ac23243d38c9e0f4c1bf465384462382328c7c30f2a33f41a383c906ea0f141b884eb17c10f5e32785dc87a7190407b81df01a6264c2c180c103be11bc00e85d5067e162c32889690b3228ec6ef8029081e10641eb89f90c8e192c57f8b0106be2a641e946518b0603043278a4f0c9e077c2c1846f003a175419f858b00520f5c4bc8a0d0b32191c3258b8117060d7c28683d287af0f5c02b8cfc8c6b00bc67e46278b1600a402e818b0df233f43a083c9078a0f0c27583fd02aa39e438b45e185da1aa22eec03116a10d0e5ae8ae500cf0f3c27b80670f561ec43c587c10686342423240c18b1603022ecc78b1ac21fb43ad85e08a0f0f4c28385011d350d9e017836689432d6c62e441f883e32f2189c31302cd077e32781df079e334406684a102c2007c23985d90c82122c01782d28bb3190457242e585ca30220efc64f0baa0cfc2c185990c822a0c0ef841d803e05820efc0cd0b162b944bc8b5d1d2e377c20e8b7f07fa293c38b820d042e077c59445a38052355a2c1c64f094300c424ac64116a10b2e1668d771c8607cc16544918e8205520afce29045a109c0af80a688e7017c68b43d3878e397c1e2439789560e5c1b840c192ce03021cacc3d183d0c162138e29170a08b405383051c65) (ReplayFast.packedGroup 6 0xe66030805d14ad0d9e3278eda8223032c067811086c3017c70e4347991206ca1a1c64f02c50cce1378b6886531d7c0d9432598f219fa0bfc1f3041a05fa186c00918650c1e0e98cae860b002461442bf80ba00a40c584910df10a36186867284cb09945734267844e173465e4265819a2a120f8c60715c904762e881f0814f1de45aa4045814e0112088c11d1cc604446c585631a4d092e2e58e96841f044c103cb6b0c7a2da20efc643179d06ee31e8bce83532d7c31e8b5c82df2d8431f8b5c829f00bc13d8cc8822719243218bd281c70ff41e48e2c8087191c5a9401d8062010c00e80e1892a2d22033c031006d010e018801d006f193c0db401d803a010c01b814e80b307cc6bb4037803a010c089801d006e016402e806701c6030452580e113dd038e00e803700c201741bf833280cf007401b806100ba0ccc03380c100f319045274067803a00dc030805d066611bc0a1816e806f2a7c0a180d3006e11bc03c8067003a191c320816f0182038c5c0416f8c8200741a1407980f200dc00e830680cf00dc237801d00ce06a4060816f0c82293c0158b28835300741bf4079806e2a7c0a180d3003a01e40d4808901c6058a0d4c0370ec201e401b8a9f01a6007408881638c8e19045c041119b16047404f8e6280f300dc00e810300f2044400f82e480f300dc00e85f100f2040e3208b2880f300dc2378a9f0222007c00e81d3037619045278b5d09ee2fdc32383c907a227545c08a0d1caa0dd401cc64503e61d1201bca9f01a6044400f801d067e01e45b4847516c611dc13785d5095a09cc2448aa9140e058c0818b2304ca0a0c103803902821d8c45680371a9d040e01580251d8e099c4e74079803a2a7c4b7814301a6044400f858b16d201e40608e97148e2d9c0498b2311ce038e25a811d051e040a03cc111003a034c4a58b6516d22d540718a0702c606a44e7826f08ee0cfc24482730b3625bc0a1801f1a7e335c10283ef03be2c8c03c8cd51b0a2d9c6fc84050bf224e41e4863d085e30042588b6a83bf007c0e9802b192a083c76341bb88de39b40078794835309bc23b801f00720764748416f8222007c2c586ff0ca1024e0e9802b0125058e23b801f02c5053e6bd82e082270afc32a4111803a053c583801d8c9e0074021895e803b190c00e8110820737c433c401d8c86040c2c9801d01a605bc03081430c9e19241d98bd3096a362c60083c907a2101c51041038c862a7c0898815003a034c0b78061075e193c324864d118a2f345ea84b51b1639547118c0106ea0f241e88a1f058a06a42348103166602242fe811d0ac610ba0d4c98503a60b946118a5b0eba1d8c3ee86fd0b52009433d89e50cee191414682871bd1044e40a8269003a05bc03083cf1cfe019c0ef8c010ec6308c0e68a9f096a044c0e489450c9206ec59b41a78c922f4a033c46f00cd05be327824b0c9e190c0b78779003a034c0218b1d118a050c32481a905ca2cd40d38ad3023a2f4a125c0431171047614784b5023a39520b7c64304960446021816e814f109c1168b850222029a172c05d00563962125c64304950b4e3278b348497193c0a180d301a2092c2ea833f0c922cd42cc86f117a5069e060858b034e377c65e84191a4d04760e48d2502390b2e0e681f3162d092e125802b0432190c060864f14bd099e05e8c09021616c2125c6430432007406081430c9e092c02e8a5e8497193c06081b901a6162c58e826917d207cc0fc81ef03da28841818e490a5e3a5c6f7824b046908663218a3284271bf43fc8c5c840f0b942cc41d79bca378c2ae84b882bf1014250404582be0c12021c1d7008a010c6fa41d78086011458e41b78c862eaa071c01f04de11dc07141638dfa15f2091c20d0595038e1e88a7080f3146403c8dbb138602f407183c9079e020c1028b2681c711dc137801f1d7a32540908cb080f314642c5894f147a267c65e863d0c7e29441098a52808b01e410c804300622d24022805d00c20cca022c0e3005e010c01882191692011400f86fd0dfe1d8c3ca8123148e03045aa8d0507920f3c1e88b65140e164c5b181d306ce06d40f986570c8a39b44e7412381c600bc03c8043043225bc0188b49003e162c6d88b630b262d941038b551bbe3a5c1fe816316cd038e10c8043164601e4021821912de00c45a4801f0b1636ec65e8a47041a089c38b8b6707fa10146ef8b5480f30864022804300f200bc56f839f01c600c45a4847704de007c0918a4701822d5402d8a070c7e2db46bb81f3040a06dc5b28d9b0ec5048e56f803116920e7c137801f0112015c02f8a0716aa03845b2863f16da0ca41e486ec80f3010c10c896f16460b4c0188b49073e034c022833f0b16075c6dd8cbd00ae017c1138a0716aa03842cc82670732048c03c83c91d790b4e0218219073e0114071802903ad099e0188b490b32099659182e5139d038e23b826f003e1bf40038be919fa1d8c39283c901c638c40388a068433190c0224213858a160a0efc3cf07ad037e0308c7e808b010c0228b6881271bec6a24045808a007c021833f012609ec06f859b03a634ec030805903bd037e017801f008600c44628bab01be2ed40308e7e81bf00c40218bab005e007c0608a5f00ba062c37c86f5197e1cbc10b8107091e0dcc20d8bce812701140a180f701a2010c19282d301be))) (q (ReplayFast.packedGroup 6 0x2e20c8c19f087a023c0c841e988ba14fc25341918a9e0642084c10903d102de18b8315016d1236298834b091919ee27382b90d1d19a633486ca81f319ec07c88a101fe227a07cc0f901f623c233dc8d1113603f4467440d8a8e10320d1c1a309a61c1a294c5e30a52114c1e1850e8cd719ac6754447888e19ea456c4c908ce0dd401a833f070a315c1ab803109611c7e2248c588543036415043d581f604aa150c44505421c7a16ec2dd060609d2194c01703f20f543118328915318b46974473803e11ca44ec5d30a1a0b3435543eb8b260faa44bc9c3139209ac4db44999572126455d4895960607440ec8b249127074c4dc489193ae191c4e7488f83a627141bd89c6911b26f46d289ba9117210c4e589cd06f62742421cdd507020e0c59c481984b6299225dc55f022e12ea401c64f14c11ffe07987f5962a2c4458e847714d91fc63208a7c8fdb09a455046838c7a1a0a3f3c7e704d209bc5b947e7954a09ac53f47e388de2da239ec5fd0d991cee190874b02e511ee29f845d098211ec3eb42b38a8210dc37c4271856609c22e0c0c70947128c04d809d11a5128e46c80991209127e11e8e10863b12fc2bc85850346123c18e80d501ae245448489111216245c29f814909be1ba42ba87d712321d3464387030f460a9c2ce81751cc2018c2e0812b09460e1a18ec4bf0b0a127c18e80350e7624bc3f686e9018e032403187f70a96151c46d809b12551cee01a84bf0b0a068c29f873b0fce15d4031874d01920b5448e888a8e770484374893109be03d4496845d12b50c7625f81a30e7614fc39e85750dd20c7449081490e691cf63a68c8705aa04b415089088e7712fc2bc81a3123e2454492892f05421ba439a812d0286051439c8c87116e1c146de819b1256022404d88910cf7091405c449f897e068c37382a70cf604b439d8737101e1f5c29f8925125e1674730849f0e7919ee373867b091e12fc2bc8585006a170403187f70fce152c2a388db0fda24ac04d80c68b83068c01a80c90b821f8c3f685210a7e1fc43738785184a1fd406a890b007a22223fac72101ee03ec0b98143033222da3f8c929007a22523f6c925007a22423f1c7e3124e111c44647e3807a110c44945c1924600f4447411983260462161c0310b2107762568e010b8106b616181ac83b7076c0ee8274830714ec177818284db1f8c4dc89c104da268a3f1c7e313aa09bc4d247e384d609a44d547df93da26fc13589d0836317240d8418586560ac40c24507983a39c2214c4290a0d11fe214847e89f710a427d424d88520932353c4290d4d178e21485e283f710a40fd42678852099a2c1c4290b0506ae21481aa826710a409947dd885237b2125c42904951f6e2148e148f8310a46e347bd885236da3d8c4291ac91eae2148cbc8f3310a44a642c788520b1a3c9c429193d1e462148c6c8ee310a4631476f885232022c4c4290b110cde214833684eb10a413a470f805a1c3a3b5c05b17e91c5e0628c611b310d8e37f879f06c5140e2018c84857f0f2424542bb857e1c5c15d85028ecb00b437e475f81aa22d23a2c6fd060d1d0602d88028e5f074464181c08df700cc37d8e708e2710141f744298e2610a44b7472d917a225c06c88be8e57182c36f4725802207445f647138c86193c4c6470f8f3235f2007c00f0f691c360108beb19691c060168c3e896b2f9423b87008903009425a447f88fe120419b42b5856a322a25cc55b09711c2e26f8cdc84ab095406444fb89aa14cc19b441f89f62bbc20f8ba289f71c2c5d684fb15e11c2e27b84f515e51be61d8851f0f0a1f3c27f440d86ba1032378c5ff0c5234e436646ed8b2e352a33fc3b109fd056e0ad800a8cbf117427e465b9086002a128c53b0d81054627b8150847f08fc4bf895908ee262a11fc23f12a611c44c0423f88da11bc4ae40eb805603aa0fdc2eb04ea093c128804e80d700cc0e9801f06f634c46d386ed06ca323c3cb879f0eb61f6c3b781b50b52070416b829f0996196c71e806b03f6203432f867e83f708fc3b881fa8ddb34c42ed8da68a6b04bc704418581da03c429a8184808b011400546af913a22a2353c5290aae0cda33bcc211ce1195e2e886ac8a0f08ac28346538ca613e632b84f709f22e4a32bcb9f09f62e3a329caed15d613d457446518a560efc28a41ad835a0592052c0a5165a2cbc2388a72814b029453b8a74814b11dc2378b348143028451680a48c4f116c31c424d8612093413a44ad8b2612b2303cd9f185230ac15785950d2517e62e489328be30e0469945e38a5213542a983368bbb016c1e883ba8bb305942ac81688b970f9c1aa452f848e14ba2ddc1d11d7632b20d2c1a50ffd16c637188d68b47164c2dd45998b8a25b22bec0bd00a514be0b5830f046914660bc81648a1306240b54507844209d2112cdab0449140e106811c868f074c1a344b597d632b2258c33d00150f5e1eb83d8895b18b42dc44a180c210047604473806611ca1ecc03313221da41b283d91ce112462e7872c88eb173c75c44078c96193c203447386f635a4183446995ae032c55544338b8a172c31b43078ec61db418344278ede0c1a20fc4f9174d107602f80571409106e2e38203058607ba20ac64b080f19045c143ef89ee2ff21f5c62d0b790f660e68d2087af188430243bd8df630321d9c20d0b81) (q (ReplayFast.packedGroup 6 0x40617482ed10ae012419680c7009a0cdc09f808900c614f417482ed114a0bbc45e82e312120b44042815512220c5c26681770e861d1c64e87c7028e244c080833f07e611e422e86b9122a1a742ac891b11aa0bdc0a2818e820304041d441478a7a24242af855311aa051c1fcc2f5031d0556246810117bd04fe29e82ed05d20bbc19580f5010a2f7c0aa84250d1e243c1b9891901fe157c46a404986561394024813f181e0502026c2ef05da0ba445e82e312120cac168832d0afe14dc35a85330a5a243448a8149077e1d1c3a48c250e6e1c1402683f9009210821fcc8bd122222941fc808501910fe601a804b0f5223a2026c8bd121a0fe448a89110342021c444806d0882013407a88a513ea251c266878509e227ca026c04d084304fc0a080cb01e5013601a804d0176090447443f981a60c5c0a08d25006a0124474888900da110412080ba877f05d40b9806d01a60c5c4448049028104e60c882ed05d2049407f890f05c6242417a82ef117a05140d082d10ea21d5c612882102ea05cc2b083bf12160f5419b85370a662434488806d027222221eac4dd09ca0c5a1dfc2d103220bb417182e912120bbc45e81450ea230940ba80630e12049407f890f0dce068419684cf0aea111421f84431112243448b80c50a6e17ac31b842107f1064617682e9024a03fc48782e312120bd417788bd028a1b9c0d0885705a20cb428d856d0a4a149c2908911121a24542aa83bf0bc60cdc48984e109ba229448580fb054e06343a98c9d0e6e1dfc1ea8035007a010444488e9018e0274481823d0a1e245c35086b31a2216b42c8412585da0b8c174890905ea0bbc45e8145064615ec2c281250a4e148448689150f26115422984491216222448b890f0b3a023c0c787550bf612f42fe85ff12361a7436f4125886a0bb417182e912120bbc45e81450dce068419582d102e204943a88c9d184a1bcc0b984cf098a134c069890b122622942288c8b094e2432092c4350b02242417a81450dce06840c78125184a1e1426784c51216244c3c88459121e023c444412592120bd40a2818f031a10d437382d102ea05cc069808d114a33cc2698125034602b4407888908b6116448b890b0b3a1a0c73041719212051437381a105a2244426587850aea3094384817301a6023418b40ff85da0b8c174890905ea0bbc45e81450dce0684168832d02e2244c07f81910e86309440b8c9d0f9a063c044808f1112031c01a843b1222132c3e88785114a10e4024890a88770bb417182e912120bd417788bd028a178c27d89150aba246c156c6990d9a101427f40ff85d20bb40b8891305de22f429280ff09aa24420c8c2e905da05c448982e312120bd417788bd028a1b9c0d0832b05a205cc06982ad12220c5c2658c8b011a03dc09c819111110ab617482ed02e2244c171890905ea0bbc45e81450dce0cac16885330bc6135427d89150aba246c15684d3114a322c07b8484855b0bb417182e912121a6417a82ef117a05140d082d1065a0ab415986cd121a17f42ff8917052317ac31b417185da0b8c174890905ea0bbc45e81450dce068419582d1065a13140b88751193a1c2461284a902ea36f43798063121610f421d84371112245c48680c9052217ac29b875889530cb4168832b05d20bb417788bd05c624240a282f502e21d4c3e584c5064614942908911122a03fc2bc84e109ba229448580fb06ba12a432e866112361a7436e40ff85da0ba417788bd0a42245428d80ff066d05c626286e70342063c0c68089011e03dc07d8889114a0314063804700c600d402488e91216168421c835d070e1e843d28c250fb205c429280d31a1e2442156c1a11036208461287570e0e05d40c7843d00c6022429840ff85da0b8c174890905ea0bbc45e814505a20cb42a985571226246c26286610f0e1b3c40d8821184a1d5c0c7818d0112023c07b80ff01f6222448388a5018a0ab403180d302e11e1e17682e305d2242417788bd028a1b9c0d082d1065a17f42ff89170c6e18e42f5859b121a149c21b86f30f0a357c64e8c25114a391404645618a7a15842aa855b1236245448986990cc21b2a242c18d0ea2309464e86e7034235bc0ba80d3090a1e1c37984cf09a6242c452834b02822434024806d11111e1e21c843712160d2c48644a781ee0bb417182e912120bd42c2858105de22f41688527196635ba0cdc1450292235448a8559033504e61688751184a05d403187530f461c2464e82ed05d2036c42b8467062e034c195832d027204f40a08049121613241d085750dd2245c22d8c91094e14dc2f588ad07f50e8617682e9065a10d421f8443121a245c148c5370bd634441d083fa8273161427384e509b6032448c890b1226011c37388e91b7a0a94487877f1bd608e4481408d92120bd40a2819f06560b44196818d031e03dc044813d0272363c6458585097e139448c891312161b9c07f8907011a222402380c511d2018c15285a102ea1d1c3a5874d0e060c846de86810472243c32e8661120634ac48d408d8dce242417a8145033e0b44046844512061e146128175015a1e1c152829111d1226e21f8785184a05d4031806d0a63031444444a7862e036c4868751193a30940ba8063019201241a9890b087e0d0426489610de50c5e18b88a501ae244218bc0db01aa229a18ac08d0476) (ReplayFast.packedGroup 6 0x1f5a026c32d01720c8c0aa804c828f0ba41768857065a0c8c37486e30dce245c48d8919009a02e40a381558d0a1b7434d8590828f0cb4095c0b901ff18e46a5863a817316ac047c5e90c7501361958323066e1ad436f86930c1616ac2c8404b85da0ba4024890b05de22f4171890905a20cb42bb857902aa012c486808f009a1ba43718917123615943b78557121e24540b383b112ca10cc1e0408f8af215dc17682e90656132426784c309a2244448c8913114a1a3c34984b31872313c241404d887e055429e81a1113615d4044870907f223542ac85650ac6245448d890f0d321be2025c2e905da0b8c48482ef117a05542bc853d0aee012448581a105a20cb40258889009a235417a808f104602e407f85750872110c48789170ede15542f5891b122a18dc34c873c81ff0ba417682e312120bbc45e81550af215dc48586e312361dbc2ab855d121e059c489835d06da258a05cc5790a7a0bb417182e912120cac26784c31232244c34785530aba197448a891b0d321b2a047c2d1065a1d34384817507f2018c04480c4809b055429e81a10ab215942b1855f122a246c48789130d321b8c17b84391b7a130c05c404b85d20bb4171890905de22f40aa853d0092242c0d0832b05a21114025804d114a134404788d50ab215942b1855f122a246c48789130d321b8c17b8dbd01731c1c0f5408f8af214f42bb82f50172023c487876f0ab6246c48986e301f6354a05cc18f0eaa327438286f3063e02e2026c2d105de0bb417488bd05c624240aa8049121601340b980d30656012c222853d03420cb409588d5011a03fc3aa81390e0a246422380b9122e09042f58e4111d104ae2bc853d0ab215942af8d95122a246c48989070d321b8c17b84c318a219a207fc4450af214f42bb81a1011e02344878c9d0ede156c48d89130dc6130c379404d888a242445e81550af214f42bb81a10e861d3409588170f9a051c46a808f121e1dbc2ad891b12261b8c26185748097242445e81550af214f401a803d114a30e40a080f701a605cc3a1812b102e32743e6814711aa0bd40c6404985de0bb417488bd05c6242419582d1009a0124444804b066e05540ca817302ea034c036890d01fe00d40a0831706963a6207fc2d105d20bb4171890905de22f40d0804d00922224025833702aa06540ba806d121a071429e832d01fe246c2b2876f11aa243c17a818f087a1d543828447062a245c4818611052103fe16882e905da0b8c48482ef117a068402680491112012c19b8155032a05d4036890d038a14f4371819b0ab215543e088d5121e244c17f80ff087a1d5464e89190de61c142638447114a245c2d98d8883370b4417482ed05c6242417788bd03420134024888900960cdc0aa819502e605d4036890d038a018c29e89150d32086c27e84ff03360ebc4898cb907ee157c359891102ce11c4580421b85da0b8c174890905ee0cb43e987a70e46208422386cd122e17f414841c580c60cdc29e80af038a23542ac85650abe245448d891305ee1a640cd87d30f4e07ae3bd88210582192436541c5866e14f417a808f121e1e443b785551226246c48a86e30d32066c3e987cd0f4e1c243798821031a125c365419b89fa13fc22e83af07ee24420cac909117a0cdc0aa853d0e86205c64e87cd0256051c46a82f5011e063448787910ede1554489891b122a1a64365849d09f9051e29e85590aca158c48a891b121e0bdc156412b8e861f3464e88170e9a242445e81550a7a06840a3891307f223542ac85650ac6245448d890f0dc60bdc34c86cb087a13f4249857480970ba417680491112013417788bd05c62424168832d064615e425f84e309ae13941ea89191226229415380b30112012c64d812d00c601b439c890d0e0a111c48b85eb0c760e741fd40b3816205cc3a3873702521e2407b819d11a902c60a1819a80970ba417684e5114a138c48c82a70dce135c48982ef117a0f5425f857903420b8c484832b05a20cb41918089009601b405880b3121a04ac0b982d50286051448a88d5033203dc39085470a92243c48d869d0ca104ae3a3874b184a1cdc19087850f120bcc2a3810191aa240c04f890e80971394452803b11d200d42718919054e135c48983d5097e05dc3a187470e921dcc39b8705025231ac07e8917120e16dc0e281eb1bae240c0dc85fd05e608ec10d404985de0bb417488bd03420b8c484885705a20cb41918049114a04042bc84bf09c6135c1ea891912261b9c153804b006a0324063806302ee1d1c3a5874d0e6e1e2446a80990136240c48782f3093e151c19089170aea08e421b88e9121a16dc2f58d1080970a9c37387351936050c0a280630336235406480990332012c48180f711d20bcc11c878082030ba417688570092229402682ef117a0b8c168832d066e040464b80c9011200d402588e905460654069812b062d065648488bd02aa1cd40b984c70e86244c64e814682ab05140a488d50ab2245209fc7cd09f904ae0268c648203013419b82e905da215c02488a505de22f41688063020200d402580bd11d20a8c3ea891102563284625808482570bb417482d105de22f43ea891105c62424191819b02ea1d0c3a38817193a1f3439b813f11aa157c0ca891301ee131c095413f8a7a0bb417182e912120bd40c6818f01f6244c2ad843b121d))))) (q (q (q (ReplayFast.packedGroup 6 0x110c025814705de22f40d082e312120b4419184cf0136246c0bb86df0dc2245435a869b0cba052419b8ce9013a0fec03181750e8e309438187851b0614fc45284db12250276484891502920c8c36f86950dc2133c0d0890d0566243c337835f1a35026e17682e90092242c267804b028e0bbc45e82e312120b44196809b066e14dc296890d02ce245204dc2ed05d2031c48882e312120bdc024890b099e013448b84430096051c17788bd03420b4419683230afe04fc48984db114a0c5c096854d0aa2243c46a809b120e198c63d8d83048a08f440388891206309404e80b102e504b615381a10fae33cc3fb8737048a018c0968889006a032209fc5490cc21c1c41086cb0d2a1ae2063c2ed05d20124485804d122e110c025853309f60cdc48984e10a9219846af88a48123166c17682e90092242c02689170886012c0a3813f0a5a0cdc0b888a5018e05dc048891b122213ec26f8913123215243308d5e818f12fc2fe859b05da0ba4485844305de22f40d083230baa1acc25686250d0a136440086dd12261c1c2a4891a81230ba417680490096051c026813f0a5a0cdc0b888a5097e02442fe890b122e110c17788bd03420b8c48482d1065a0c8c0bb891b05ee031c26c86b912261a542a48ce0818f246c17b85fd0b36242c48b8443034224642dc82a70b161e0c30d82451112027406380b1006a1f420b8c4bf0bfa0bb4174890b122e110c17788bd03420b8c48484e709b62464256891302ee246c17b85490cc231c209fc09107fa17f42cd804d0096051c02482ed05d20b8c17782d1065a0c8c48a815501fe04fc09c84e7095905562fe82ed05d20124485804d122e110c025814705de22f4171890906560b4419683370a6e14cc4868911068213240b3891b0c2e240c72e88010e961df416a838901a60c5c01a8140827f0bb417182e912120bbc45e8915029202441fe85fd0b360124485804d122e110c025814703420b4419683230afe12fc07f89110272136c489845d0a7e1ae43798695027d04e648884bf121222f448a81491216245c22181a1114a0c5c18e82d512261d2461284d90bf61e1448c84bd1cba15143e88889006a170207fc2ed05d20124485804d122e110c02582ef117a0b8c168832d064613ec07f40918bfa166c17682e90092242c02689170886012c0a382ef117a0b8c484885705a20cb4191890f1886024448a808f0a6613ec19b80ff9226138418e88a4812314b40bb86190b921ae2047c9110992110c0d081490a821c1c2ba88010e9a1bac25e82d502ea23a4444831700c6011c12a404d8096051c17682e90092242c17788bd03420b8c484832b065a013448c84cf011e246c09c85fd0c1618443078903121e10e407f81550c76166c048891302ee24542a081710aea23543a682d501a60c5c0c7c10f191505de296869d0d71024621c835d0a8e1f5c37987a30f760e1c2068035011202440e2415585da0ba442b8c4681ff0bb417480491216023c48d804b0272182c0268919028e215c196853309f60cdc48984e1114a0a9c07f8c470c7504e619683230dbe1acc31b40ff85de0bb417488bd03420b8c484885705a2182c308860f1206243c1798dbd17ae164411c85ad11d1023e17682e9009a246402582e312120cb417b8155066e023c48685eb0c7618dc2cd85fd01fe13ec2708913114a15243308c2719de360a07fc32d05da0ba4047890d0bd618dc2fe863b0b36012c0aa833701fe0b8c48482f70092242c0268919099e215c09c89130a921984613881d0e061a0415288e90d7216b4614413985da0ba448885eb05c6242417b82ef117a0cac168832309b6229418b81770cc6241c0cd88d5028a154409c87d1031e00d401e8089038b0eb4444419b822a0a4a0bbc2f71b0620144038817184a1b3c16a8177121e2454031871e811f012c0aa833701fe0bb4174804d1232012448582ef117a0b4419683c9033615442a6854911aa243c48984fb09b62444452831701ea0d0404d89070cc62a441a88595011d026e6da8dff0136050c444803d0fa1066e0cd82ed05c60ba434b890883370bbc17682e9117a068402581470092242c0268919099e10fc37988170792055419b82e312120bdc19686cb0d9a19842fe89130c6e13ec26d86b30bd2244418b80f506a20d045494167887e06840a486990566150c44d890f0aea02243a6870907f205d446a806d013622220aac2ed05c60ba448482f70092242c0268919099e012c0a382ef117a068419685370d6e14b44868637122a10fc2fe86990a86338207fc2ed05d20124485804d1232133c02582ef117a068417189090cba03fc19b85370a6614b40b340ff809a012407f815505da0ba442b832d0c6e06562f48e4c82ab166c2bf865d05da0b8c174890905ee1b0c48c85fd095a1ae434a86730d92136c40e87c5114903fe17682e910ae0cb431c863b0bd2352a026c2ed05d2215c19680b901fe0cb405c804b028e0bb417480491216215c2da88e9009a246c2c885e50c6e17f430685c9121e05542a682ed05c60ba448482f700960bbc45e865d0d0a1b3c19b8e6f103614dc48a87cf121a052434c867e82cf24344888915087e1f920aac2ed05c60ba448482f705de22f40d0832b05a233ac347867b122612fc26f88a5062e152448880410546328c3ea812d1112018c39b8d930742) (q (ReplayFast.packedGroup 6 0x14fc2a085451226243c46a844f08962224485806d048a05d46b9874901121c1438d80bb007a2292047c2ed05d2023c48c832b05d20bb4171890905de22f402484350b0a1ba40318915024a235404885210342215c06982d5184a1e1426988a50212002a047c2ed05d22434047891b05c6242417788bd00c6245429086e90092161421a858103420cac33586931226026c06982d5184a1e14261890b0736120a04dc58501231604243408f85da0b8c174890905de22f40318915009216142c0832b05ee1a642a1808f12321a3c32e86cb1036309465982d4811f150c17682e305d2242434c82f705de22f429086e9009210d40d0832b05a20c8c09288d5011e034c04888210e0e068c26288a5031e244a048c6cb0d9a198433185ff0c02244c483890f1206027c6da408f8a861a6417b8521086a068416a809d184a1b2c3c2865d0cc6134c48388a5021a0a4a031c6e9009216142c082ef05da0ba445e82e31212018c48c808f0d2a1acc34e891b05ee026c48685270122244c241848701a602cc2a6890f089e112c444808712160d54036859d0b2a28943208a1c81670bb417182e912120bdc02482ef117a0b4409288d5013a1b2c32e86631b2e0454483409d8a4e10d40d0881b104230943838c1f099e222422c890a813710d422a845108922224485890f048a16742a686f0811f01242bd8581011e1ae41ef850e812313143748049086a160417782ed05d222f40d082e312120bdc09f408f85da1884024857b0b021ae404885850b02324a031c621009216142bd858105d20bb442b832b0d26018c35c8593011e02462fb85c50a1d023e2f3859080c70cac02485850d2616043508ce909050136224890e80930ba417682ef117a0b8c484885706560cb4024851b0ace15bc29285270a4224444868915009a246c17b80631232137c19b868f0d26155432e859b121e023c48b85ff184e207c2fd86250c5217541218e6f11d21a842d78590811f17ac05c8637185239ba031c2ed05c60ba4484804d12360bdc17788bd0092148448a85251222178c4898527121a15c42b3851b05a20cb40c8866111aa156419b84dd09c2229404789170bd63444031859b0d2a314c6c1408f854e242c489866112120bdc2ce8e6118f62014122823d102e22244818c27013217fc48783711b95018e2f58e6e809b0bb417482ef117a012429089150a4e243429289110d4e137426f84e112162464452804d122e17ac0bb404d854e0c8c17682e905de22f429089150aae1a7436f86dd0cba17f42b7859d1cc220342fd862500971754737404985de0bb417488bd05c6242419582d106460124485804b028e013448b809100c6246c04d83370d6a14cc29686df0d2624542fe89190b3a0554047890e81370bb4174806312360244024890b009a245c221804b05de22f4171890906560b441968323097e026c04e84d909ce244c4528317063a1a7436f86dd0bfa19b448380fd053a04a40598739046217ec0f286eb11d1027617682e90136244425f806312360244024890b009a245c221804b028e0bbc45e81a1064624642ce809d0e0e15d4379880f10021d343e680c51226031c36f86dd0bfa1974314831b0d01031e17782ed05d222f417189090d2a1a7448a81490cbd031617782ed05d222f4171890905a20c8c26d88a5062e03d416a80c50d3a245204ec2ed05d20124485804d122e24642ce809b00c6246c048804b05de22f442b82e3064602742fe86df0dc21a7434d89150a7e151448988d509b612bc2558199062e03d42c88a97006205a204ec2ed05d20124485804d122e24642ce809b00c6246c048804b028e0bbc45e82e312120b441968323013a244c26d88a5062e03d4062869d122a150409c40c58dba2a9c32e8d83100e29fc61282bd02e5027617682e9121624642ce857f05de22f40d0885705a20c8c247853f0a8e152c2748915121e235434e86df0c2a185c481823d05f2241c0868591033a1ae42f78df70a1d026e17682e900c6246c024890b009a245c221804b064613ec26f80ff09c2244c48c869d114a167436f86dd0bfa19746b68d5f047a151c4818617121d018e17682e9009a245c02580491216059c19b806309be24642ce80c680c7012c0b38337097e024417682e90092242c02689170886051c17788bd05c62424168832d0646018c48c859d01361754359809d0a92244c26d88a5062e03d455386c50d8e360c6b58624813b17540d08707034a200444486250c5617fc481890f19ae37aa031c4bf034213642738913114a0c5c2a487d70aea1fdc39b874d00c605cc0a1814511aa066407b8127006a00f4064888881230bb417480491216013448b84430096051c17788bd05c62424168832d0646166c048809d0baa1acc2c986b70dbe0cdc48d85b909be12fc0d084d909ce244c18b85490e0e15d43fb81a510021d3403188890c4a18ac0b980c50bfe0514251409d81220bb417480491216013448b84430096051c17788bd03420b8c48482d10646027448c812d12360bdc0b38337097e136427384df0d72244c18b86950a921c1c2ba88210e9a1b340b985ff0c02051408080b082cf012c0a382ed05d2012448582ef117a0b8c48482d1065a14dc299852d121a244448a84c902cd04b619186df0dc21ad43428336813b02442cd82ed05d20124485804d122e) (ReplayFast.packedGroup 6 0x148c21f82a107b6228c3db86e30a921e120b9c8eb114223b40b9888682ef139c15c869082eb0adc0f2417380de0a820b8c64116cd04ae095832d06621a4c2bf81950d81059e53e8a8308da29e20aac34114f22a3c546826b14d505461c08a88814b1fd43f381d3039202920a4c9fd13fd051e0a3851f0a4623ea0a3c8f70a3a23ca0a2c57b0b0a12da0a0c78f0f5e1e344c8897d000a347a09fc40f19e103b60bc80ec827b0f8c1ee84190f620a0419b413989ee0fb2096c37109720dba094c193025e045a093c1a1033e0542092c03100150456008872e821f3aa44e7410d8c8626aa084c585189904066748d8881ff017c6e240ef86fa3b6206ac0a503a21fd2063c5c703fd03161248331064e17443de40bb8a6e17e205ccd7702fe359a05ac12f016701540278459074d02c62868dda813f190c5d0409d830203ba04dcc3714a90246086819c811f1b442e4861a811b0b142c140898d760bb46f340878c862eba036c26f08ee219a031c00906723a3c079404d867a155c287404b80da03544ca40498b1a16f42dc8249008f0adc13a403d9c76359a01ac2ed05d20b8c177832b05a2242445e81a1009210d42c280631222149404d803d1112116c22c844f08aa245c485890f121a1ba41a0804b01a60c5c09e8141016600d402387d911d21e942cf838880970bb41748049007a2224031891108aa116c48b86e9089e0b4419582e312120bbc45e809b0a4a15ec21a85810342012c2ba874d02e60b540a189150a22144c35083c280970bb41748049007a2224227890f08b2242c22d891705de22f403189110a4a15ec21a81a105c6242419582d1064615342a385410a9e246c489891511aa1a7433586710dbe1b7448c89070bfa197414f859d05e239843c18807047a30944818173013202c201ec06300920ba417682ef117a0b8c484832b05a20c8c046803d0ad6012c48584510896115c486890f122e01b460f854d0a8e150412287491236244c48a87050d3a19ac635867112320224483829f01620bc43f7404b86460b4419582ef05d20bb417189090092018c046803d117a026c4888525009a02c40b987470e061f1c0258917010e243c224890d068211f2043c0490af60ba4176832b064615342a385410a9e246c489891511aa1a743358db50dba2464483865d053e3982025c2d105de0bb417488bd00c6244429282e3009202341918909009a02c40b987490f720cac01e844d08a6243c486854d0a8201b448d891507b61a74025404d86460b4419582ef05d20bb417189090092018c046803d0ad615ec21a8581117a0684044804d121e15342a385411236244c48a869d0cd619c436f8919120e17f414f82f1010e245c2298611121a37dc481806d0a2a08ec0a187ee810f09142ce8782809b1124226890d122e01b46b88c1e807b22f404d89110a4a15ec21a8581034200f407a8087122e1ba43fb86f30aea01b43dd874d121a05cc16a8451028605140588915121623540448199021e144448983af009a0d742054087815222f44888525086a115c229890b121a021c1a0806d0fee0d4c4a4403d917a026c48885250b0a023c0a088a501221ba44a18917007a115c48540918b0a10d40d087f70aea01b43a6890d02e61144058890b01120274173408f917a24442928435034200d404889170dd21f642ba87050e9a111c0478172812302a448888bd08ae114c4858353121a021c1a0806d13e10236054832305a20cac48488bd013624442928585086a06840698317027a050401a808d122e115c226845312160d4c487890d010e0d04059806d129202442ba408d862e0cac2c280d3028200d409e80f706460b44484809b1222149421a81a10dd2027c036890d08a21124485890f01661bcc3ec8c9d0f921e9404688d5021e244c1ae838508de1292059c5470a9e244c08788d4813f091437489110a4a15ec21a85810342024405d85750e3a30940ba8143028a052405888d5122a043c48985110a8e104c487409b922214942c285690992132c26684c112162464452891308a2112c22c84570cd624344878889122e246c17b85ff01360efc60f814501a6063c46a409b8e861d2440b85fb184e12f432e859b0d21018e02482ef05da0ba445e81a105c6242419582d100c6245c22b845b08a6242c444890d013615cc26784c309a2246448988a5072638fc6c48d8d120e23a406982f104820a6c1ca409b85de0bb417488bd0092018c48b8453121a149c226890f08b6222422b890b0af610d40d082d10646026c0698c1f0e921d34382809f0aea36f42a685411226246c48a869d0e5614a204fc2ef05da0ba445e804900c6245c229890d08b622240368457121610d4373831f123202ec71f803f11d102463a6872302ea02d4047c0890161018e0248585086a0bbc17682e9117a0684171890906561ba403189150a42023c22a845108922224485890f0a8202444898dbd09860d743a687d705aa1e8c069809d070a0cfc749409d806a00f40a088a481230bb417182e912120bbc45e8063122a024416a80d30137026c024409185da0ba403189150092023c224890f0a82114448582ef117a14843748585086a0684171890906561d0c61288170f0a133c48c868f0cd61974729891a811f0bb417182e912120bbc45e8063122a05242908049086a0b44191890d011e))) (q (ReplayFast.packedGroup 6 0x193c03441b58c9e3aba0d1c1d300362fac611419d8346067400e8b9a835f1014389874f18b90676321819c8347193c0ce4181830231fc3b141a1982a109a0cfc3351679067600e8b430c82007459e41958c9e04da066c0cd092214341668d770cae37640ca419b86de162c1b983c70f820f0a0ccc0f101ea03344044195819e0c4a0c8c55b1b59063e08e82c50fb5060e17d8cf08303076400881b4828f13040a3417f8a5a395a0bcc3390c0d0456012811481df004c0774177862e1cb20b8c1710fb9049e030812682eb00643b540ed819a03b2092c58d0249024618580908233033c08c417380120b0a0b8c5cd1c1902de05b8318818f0874063410b8b1a0dc4005805102160ad20b4c5d31aa902ae4ea8a4f015628320aec30f0612045a0abc64313410556019850682a305c45bf414d8c9e2f3a0a4c16708e211dc59e41478a3a07a2095c4031a45046e3278a5c822709f413f849881fb191c55d40fb8c9e044a079c50b066d036e18883030d51036628e847a81ab14ac2aa8c4881931554280840f066d02ce1be8cec814b13dc1b0408385160a1413a4071880a33fc07f406f8b2e0f94696859906b20d54225847e80ab009c1be84011a4501361648274809719d461440418e221e2c03b834902da386201dc04d05c600ec15b825702ea053413a403b833204ac00480710e16138c27384df09b215fc026833d067203f40d080550076096471780c9010a060c0ae8157023201044318859109a21ec41b887d10fe196c0d780fb08ba2aba020c03b04b2189c095807109ce138c7178c7d00aa137c19e833901fa06640d0833b01660134038803b04b2066409580090e16068419e833901fa139c2718055019202140c180410c4e38bc63e84df09b20ce434682af00961fd40bf88508097046c19c833b03aa1f9c136826902a101062bf82e30d120b1c35e403b80e2139c271812b0332002438584df0afe013419e833901fa068404180d519b6012c01d8041031e01bc2ea8d148083015419c81c902360104423884f0fea09a40aa406f89c6137c27380090e16020c66d803b0096035402a84d9097e15fc17183390d121af411f869f0cf2093418081c704ea010411b8847109e01bc4224071809a0b8c0388577014a1af2037c82700de05ca020c33906760604020888f13b9010601f804110490356041805300120ce419d80f119b6012c01d8169033a0d04446803f105502ce0b4819d030100ee00480f100a6218c42c884d105205e401d8836814b01343518071047614f40958339032a1bbc19d83a7067a03f40cc81a100121a2c6c486930cba02cc0788331055e18e42fe80a510c6219c432886d10c208fc264843f0a460352052c1c90672068c0c880a5047e1324427814710aa212421f80d585fa066a038c33700e21ac434983310c7501c609581a1067a0ce407e83370a7602140ca8009033203cc29686ef06760e9c06c80d5109a2144427884502d220ec06d807113e103660428339067a218c433886510ae20fc43584c9087e0d0403884f91292284450984ef05b503560958339032a00240cc83370a7603cc296833b074e0cf407e81a101aa217442c817710be20f406d8a8b151a13d454940d58256068419e833901fa0cdc29d8085032a06bc06a8883108201c40a440d5866e14ec0958009033206bc19c81950ffd0136095833d067203f40cf819501b21bbc19d83a7001206646c48693016603c415781c503920134433884701aa27720cac533090503f629b819481b3067c37780fd025606640d0819d0d260ae415780d88343094c2f6863a833b05a40bb81af10ce0d04432417790ba0d0442d416990a20d04427404d83d604ac0cc80fd06760ce40cf83a702d20cdc02680d902ee0674446805304b2189c36c8230833b0ce419d838107062c3a06cc1c906720cec05981810342211a026c19f03d605a419b80fd033204ac004858f033a08f40ff804d02d615942af8db304710136095819f03d605a419b819901fa067411e81ff04361afc2f6804d0aa6036411c421b801217620ffc33d0436145c0ff423d8b1e08ec35685550aa6187c11cc679047108ee36986d504731a44198863882d303f40cf819902560024296853b03fe05a410d86b10d1606c4319421b86720cec19e821a833b04ac2c7819d1bc103660e4800906720cec11881771d0e02cc078823903aa064406c81d9111d08e6004833b097508c6004833906760cf433c855f0aa606c40b581ff0437194c1bd841e83ff21ac43c825b10e507ae09580fd06760ce40cf811b1b1202ca08dc3390676222a07ec12b06760ce40cf83a7033221d443180fd10de096c6c486ef016621340e488950fbe224c44b40fd833e370206cc0090236214c425882f1092036407e88188343072419c833b030222340d0882e83230ce419d885d032221420eac831108e0104434800906720cec08d8861039203f444789b2838b015419c833b04da068c42181a11066096c41a41a3867221ec052884c83430ce419d88430082212c12d8848833f04ac2c7857f1a2a06762f681ee80970154420887b1072220c4338851105a0104025419b8dc631c20ccc2e904e106562f583f4832306bc0c0418f855e1a320c0c17f111a0e0c1be8b1882ff26ec58981d5160905e60d789a302f2233406c889882f3036c3af406f80de) (q (ReplayFast.packedGroup 6 0x9d43ed80bf0141003e204800e815728340558641140d02de02f86fc8157190c51c40a3805a017c095408b842e1822040c25d038101a622f8e8280cf048408b406586fa348a022c7630eda16ea01ac0a3118900c617685f31c7500a60ed81c6804716546f1858502f1007620087e0801300740048232803b2054004c031003a0024070400f80ba00a46a44009803a033401a819d0b2e162c00480cf1ace35dc16680690c2e019a004c035033a340c2ca8597004600241fe8de3003a003a011c01d033a16542358b628013067401180cb006a099c00e803d00f6006c00483911caa003e0b182068013007401a8009008a003c52382e515bd003e01a824b0012011400e864115ca293c4ea8b5d07de0174007403d8fe22a0a011c01d006a092c0ce8d030012011413385950b16034406f80d300d20ff4211847f007a0dc470f8375069a0e342c481e7004605e4345851b052a02ec6c080650e2e022c29680b700f6007404581d3010223fc47c88871202196405540bb804606742ca81e701a2034c00e80e901ca05f404580b7017607dc5588a3100ba396205dc0f90d5e07640e9889680cb0344069801d033a16542c58d810e2e022c03280b794922b8406482bb1cf9019600e808b052a008c0ce859503ce0344069806501022c8c595849d1c41022e0088017132d02060e9801d0b1636c40d087b30fd602042d486650cfa02ac4424065833a16540f3801d00f622440e9801111a2221c47e88f5117639642a28441011601940a580b680f7040c591403d833a00d468180d100d2108c23f824b001201140c8835301aa00f409680bb066d00f60ce803500d2340c068842308fe0024022824b03220d4c06a83fd01a6007413385950b2e162c2bf84ab09b60d5c1bc8d2b03da07cc0cc807b04c6361c01180c1164a270c710803d0301030600e819d0b2a22440e88011195a1d743b187690f6602040608bef1cf903061a3827f01f902065b5826507de2d7a034cd030b2a165c1b9836f071a075a01ec03d00be2c8201eca3700c228fa011c03d005e008a01ec03d145e00944cd403d805600a4034403581ae190401a801d033a039c5418d63005e0304008801713aa28341c88e1f007a02f46bc836f0ab6361c072841701020cda073c19d003a039c0a1803501ae034c00d80d1018200944ea83911caa191c5c040c1803a039c07a803501ae36c437e805d00c21d840608b5c81cf03d401a80d7003a06742cb858b01ce2de45bf8ae5041207c4017801b03421fac3fd8cf50c960dd45c1836f0246359a01ac0d7006a007408140f5803a06742ca8b7301cf190406bc01d16ce00740ce859516c6035c0608035033a165c2ca81eb003a03d407b8b2305c22d945b48b5503a6188c19480e7140d03d606b80c1006a06742cb859503d600745918b6916ca2d5455d81d30c4600bc1948a0701ce29f41cf80611cb200444e78391017a0dbc6bc8d8701ca06ac040c3f10101039e0ce859501a609bc13988ef03ce0e4405e810a81af007406b8a4681bf36840cb856306e5035e01a80d7003a06742ca859716462d8c5b2802b042e2bd41fe840503362d5206bc01d16cd01ce0398b6481932d8c27b8b56806b36ec00e803501131d845234035833a00742c587ab041a00d40668143055216542cb805d0112035c31e8b6716c62d945b5811101a22aec06480290316057c5aa40d7803a2da2044c143033a16542cb86410f7e191c5bc8b7f170206bc0888b5d01120342066c4151dbd00d600e803503e219041cf4035833a00740a8858b0f5608346dd85950036035c32087bf0ec2192c01a8ae504122e0c01480cd16ba017c202821281af00746dd8adf003a291c32a802900362da431f826f16da03346bb8b5503e6017c5f4403587fe067200ec01d037200d4069864301ae193c35240d78c86035c327822e81af190c0ce859701ae193c5e540d7803a162c3d5820d037200d41338dbb038a190c06580d70c9e2b4c5da8a5f179e0e64014818b02bd035e00e81b9006a099c154808901f503260ce858b027e066c20c813d08fe032201ec03d033a0e4470f836f0ab6035a064c3c506a60e3406440d79ba610bc1a9844f01ce329a044c19d0b1604fc0cd8419027a04cc1e28353071a0dac0648c67051a040407a4069804226ba011c0290046267201ec19d0b1604fc0cd8419026603041c8835307ce0f8c38b8d87066d0076321801d15820b4c01e864f059e2804352403d8c9e00f4117819d00d20e444f4802500223964030805d02a62ed2034c1a71caa2b4a033c65718ee1aa201ec64f00d2351c13d876d0ece1d6c11781d312a200bc0ce803d06ea0d341c88a2113d204547598cb4807b1cc41b8848f020e04140c581211442297c0a98d79176a037c4f44035836a01a4372806703d206742cb859504ce019c0f5826904e6162c0048183069a0e2c1c8838d069e04ec068803502b2056c01e86ab06cd00f61778250806b07540ff80351166175c46180d7115500d60ce85970b1600d40f98d75011100d60ce859702ee00d401e41ff833a165c49b85db0bae05dc4a082ed007b1aec01e8dbb1b01075649e88c901ae22c20c1c0d100ce0674133818306de0dc42ad8dbb03aa10ba0f5cda31ab20dba0f4c11101f507560668366838b00743218ac080d3190c03441538062054c5d54069803a) (ReplayFast.packedGroup 6 0xec0838047005602e2023c04316c6010c023815916ae00ac01d810703720b346bb808f00f2017c5b88105080a13ac60340478112011c2e180430056017c067874516c5033e023805f0056170c3a280430f7d023e3238b74808f010c0ac803b020e29145ab802b0b86353418380eb1409010e01d81070086011c6bb82cd011e01e4103408f9aee0b340b180798b921b442f0808e808f03fc0ac803b020e06e4023835b169e041404484eb0066052a023c04301fe056401d8107037217441668d671aee033c0828247040213ac11a8311008e290c5a7802b0295011e19d817f0d51010e07f81590076041c06d804306b601e452382cd1ace35dc20d820d0456011c1ba80f511520124081407980920d6c1668d671aee106c106822b008e0dd407a88a900f2040e31685930b86017c201879b022606243d6816b09d61a742fa83b68087164c2e1812702b200ec08380ff01b6012402140f59ace185c225842b0a16370a06dc0db01ea290c5a78a4d0b26170c0dc8ce91482359c6a68105041a27bc27581030f5a177206dc11f06b610b406d4105859a359c2978d7681b7100c2c985c3037233a42c881051682170c6b38d771a9a091c505823507a2036c2f98880820b164c201805f0056085c082411f823e164c2e181279cd22d2208fc5930b8639a424a40438b26170c734804281ff05640fa40fd8c9e3b12073c1d309ee018437e86f717da301c3b1876d0fd21cfc3238641036635440e0812705ae08541088603053216942d386e7099e0c92049c40107dd00ee01d808b80120c3201dc093011600ec618801f026d024e01d808b1862057a045c03b1862022a011c339185205e40848022811f1b442e481b10d5214b4360408b8c9e062a03fc643143500ee09c803b1d8d01260248c42807703f403f81590272029c1cc803306b61bd47038769091e022c2e880930da230ac6cf827717c60834047861f089a00ec21585550bf1024e0518e07098600cc37a8c1b1c4e1fec3da84030126054c5e080ff042e039c683825d17d103fe5e0821701fe181404a84f309da0692049cb6701262d8a045c0a701460dd4703848f073200cc37a876906b6174404586d1035e30ac13b8be3041a023c30f862f085615dc2aa85f905be1b02045c4030ba233a42cd8e07091e389c3fd81b5023e022c073815b179d022e13b827b0cf22b44361808a823f028c201859b0ba233a40da81811c0e123c71387950f6a19740a180f7023e09dc0738989130e2e645e483771d16051c5f3411f8cf237c408f41818b2606040ef41b58146381c26180330dea306c71387fb0f6a100c59e8b67042e044407f8605012a0f341e784f30349044e2c98403132206d41ba870081fb01fc0ac8139014e0e6401986f51c0e1da408980fd0b9206ec3248b630cce3b0a0ddc153178903f605183750732389c07e41b586b60fac256862d056e1a3c1ec8109076503f62e887b519d206bc0da8bcd01fa2e720dac7b50a0619245b283cf167906be1f584ad018a0adc6df827508521b5c727411380661bd43b48c1b1c0e100c34a81af0226085c0dd41af9c0e028c26180330dea306c71387fb0f6a100c5e88217022203fc04b8609087e13b42d84113891e00cc1ad8be3012e09dc60c8112834f1724674413982721d82091cb4102462cfa09cc15900fe04e41da41819a861fe4019805d0dea102410b80e719860f6413b848f0c420cbc33c40b188060fba03fc07f18762a52022c0451d3d021e3218a5880ff1d840c0807f187617440a98087169501fe02e802b0dfe1ed40ac859b034e0cec0588713035e06d403f83e0836b19045ec8035185106be15f838e834f069c0d5c3390b2a30ca0d3c05d00561bfc3da8ba50c9e2ce403f8b4c8303069c2e18180834f03d41e9404787d6011c25640418082001a0adc64316cd02c60ac83b4802b0054237815a80fb1244058807d1aed06763b885ca831b06341c487a30ea500c62488d671aee00c444e40cf823a07bc12382350646033a0cdc173096106663ce8044832f074433b8cac8323007c4d3418b803e0cd20c1c6431785048e0e9812280832fa413180408303054c3df417d806a16420bbc3e71aaa0f142ca877106a9010e327804282bf007c59e40a181421f6c164811c81cf0174073415b88ee2eaa0acc5cf027b0cf409e859082a701740158744829b10046618463180d035e1e4837501ad052e02f8c06827f088c0ed413d8012396a09dc3f30c89012e19c804a819b0f3c0664133879e2b1a096cdbf018e25cc13a808311bd04ae4c88e76820f25dc08341238ed2264436885c9006630447388277041a30ac514861e824310046864115804a1c92065c0cb186104467138ab480d7074c019837b08020d940358d410f2d030622f8812809336fc2e185931cd21b4431688a91c9e08b41158221021201240608c748217078c02740818dfa2fb43b68080820f104457d41058dea040e3f983d682030ce437640fd879e140a07cc02b016d03d619d8c4481d30df466940e780560ef2072ca6915b9008e2cb802281bf101c5b640d780120d5206ace2d0ee238d2068c451074d033e71d811c819b1ed43ca83bb08c22f9a064c0110901030606084290d0e078c2d140c19c9e1b6436d8e0103ba09d415b83ea808f093c02340bf829a2dfa05dc21f04521e6416e81ee8143)))) (q (q (ReplayFast.packedGroup 6 0xac46c88038808704bc02280c50085011609780b519ce15fc26b84dd0232027201cc12f016a35e407881cd06ea034423380388057193c015404383ca06141558128805730c4015403b8e8a02e403081068057062c2e88043005e056401587450172041c0308069008900ae00085d1008600bc012815916ae2cfc02d8a0918762d2c24d802b0076041c4e882cd1aee3534714818f03e62dbc5b883cf028201645f9813514fd016e02d83d10c6a11b45b9404398620004021803300da018c16680b9003e005c00d8ab7140601d453c406382b2010c000806d00d200940dc810700c200ac0318ab7002e006c008800b140629e44e5812f017a35e40278e03018a079415882ab01e2364424140698ba200cc59d801f08e606843cf806880db0004021802502b22d5c55e8b3f0056041c1668d671aee064c0b2820d0452087c0f982eb04ea065c32389d116ea04c4143811680c700cc07386f50c8e048c5a2402b803e018401540418756213460740258116009201ec4011a3e035c1b24025811e0004020803d00c600946bb81f31ace08340368078811f0094024806d8c9e009601e80411aee07cc6b3820d0002018c0478001008200f40318d7703e6359c106802480c735dc6b382cd0ba2002c03687db01760bb41758e430a0a018a036c1e3026a01b402783a5074602640b2816b02f603ca036c1e31d1100f6036803d008235dc0f98d67041a30ec32781b700f3065c71b406d807a01046bb81f300020b347148d670ba205646188c3b04e6122410c864f1d92024409b8269041a305c3ae89910ed22f8c13d807900da2f3a03cc03312fa190c247807915a502465c48bab00db01b4005403d835601046bb81f31ace083403f803d011f065c087403d80fe00cc0208d7703e60004166815903ea067c714808f007a024420081508123007c64783750122026c5b48a0707a212d204dc64102ea2832048c18f03c615f2047c16702921f8a040c13100b1009661d89cd004a33ea03fcc3b01c101e60c98119035a04c43ed40778c9e38da03ac1930a3101361998bec809330ec0db404798762d22022cc3b168d010602280411862007c061404598620104061804d0082056408380a700c2011c2e880330dfa0112023c159008201340538159020e018400085d10066010437f87b5008e0124321864900ea2f2c5e98bcf079e1b441168d19077101d608883cf1dc5012601986ff0f6a2d941e783b902220ff45b3822d03da0b7c30e8bf10c62082a023c033008e190c3248bd300922f3c20081110102348c1e881cd06ea15f45104047806601d40888cf9008e2d9a03ac3c907a23ab45034059817a1ff46bc404d809a30ec02081b6809b30ec5a480418c9e0102015c4f7006600ac245834101810106000804d003e005c00d801100ea01046188a0300b2272a020cc31140601044e54075986229e202cc2c5017a028409a810a809b0564083837f009a30c419a404d89ee01840218e270c8e00ac3da80cd08da024c5bc8b7f00922e02021cc3b0929010609780bd009e03140f1800280770664059402b8066389c60387c30f2a11941ae8cd280070b14026818e8003022c001800100ea3b12000cc3100ea0104015801b002e007c000800302b200ec083804314260b346b38d4d041a2e3c5ca8a8d172e100c32481d315ea14640aa8b9d17320c3c2478170808306ac01580030076041c03a801b002e007c0dc8a130ba20b346b38d771a9a16fc54686490a3201045ce40438056006c00b801f000600ec08381b91876283c54486490ba20b346b38d771a9a14642df8b8d00830c3c03c8234805730c400180fd02b200ec08380410006010c1b482cd1ace35dc0f9864f00be00ac02c8ed31519016602f802b10221464275850b0c26202c04d8c068087010c01d81071aee07cc0208d4d1ace0b3402f802b00061bfc3218be901921e5413182690c9e2a846ad80ed10221464233850b061e02445f386130e3632644f240438006056403a87788083000c020805901f21d8c134803b020e010c09b80758c9e000a02cc0030082056401d810700fe09a401580570e65010e02c8c168083010c015800302b200ec08380410172161c03f805f1aee07cc6b3820d00ee065c0a7864f13ee01d44cc40778c8630ec50b4075825e14d40ae81e303f61e6462f404180ae010c015800302b200ec08380771ace35dc05c807503e600ac02b8643041a03ac3b686f51836010461d8b8b0806381c0518be3029e025404b84c304f202bc2a5818c8083015c1e8804080ef03ac3b180571ace35dc03a8643041a01dc4ec8c3b170e1bec0a781cd0a6a2b1203bc1f3180607340a789e30a6a2b32021c00318d200ec083804300ae01d66bb81f30191010e00181590bbe0434001803b020e010c01580b90e4d010e001803b0086041a023c375035d010e02b802b0dea306c0238043080617441668d67041a025c0c481ad030e05aa023c6ff0f6a166c19d8e0b07fa1d042e8864302f9010e02b802b000e1c44075876d0dfe1e54544895512ae359c6bb83d1041a07cc03b8075199a06fc0e18be905b2149405681cf04f21cea001c1590076041c0218c310036005c00f80030002290459d8a0314f230ec59c8403059a359c4088519041a13ac0c48714808700ec0838043008e292405c8033005e290c4058a30808f) (q (ReplayFast.packedGroup 6 0x1c0018033000a002402e805f00ae041c5db8bb91432002e0468d668013190c327802d0dfe1ed40ca8bb50a060f3c5e54007800e02240038033002600b419c800b0012004437f805f00190046092801080270ce40928ca880231ed43cf8339052e0036619816e800f03f4019800700be00b437f879f0f6a013c14b40078066193c32180051769000e0018011021e0094001c00d0006291c3b08003800e00cc001840300be00b40068065021d001e003800d033d000e0068007021e067c0fa8033000601ac1be847509220ff41e48d6102561e32003c0071dc2101c003c33900ea00cc003805f005a00340018013139e359c1668d3d041a2d9c0318020802700340198007075e0d6c00980230085004e02f802d0c8205345bf4007800e3b842038007801a000c00381f4801f173c0b98068801b03f43218003006600341b38015005a359c6bb820d044e07cc0078a3300be016437a8763183606cc04a803f0145003e2048403177500361b38003000f001c1cb8030800f00c424883e91c8d000e00180070022043a003c107000e000c0444007800e000c019800f00ba385c3ca810f001a2cf45aa837d0026333c00c804916cd003e02e80030066385c3da810f00362d54201800f0be22db40d58b62803700cc001800d8c82385c3da80b116b9001e00380330006043c02e8e170f3e003459e802700cd00363ca80030c8200cc0168b430036117c074400780660d6c003859700de16646968267086216042c284870055001e00180730066000c087805d005a001c3888039006e190450381f9001a012c1e4802f16c500e601680070e22174c01c81f9001a012c1e4802f16e500e6506816902ee0ff42f88b72804f102473b4025802201da00dc37d01de038c1b140158c9e27a2001c0330006005419c8011024a193c3268c3313d5005632780788007041c00180150c9e0e6200ac033000b174c0cd40038c9a00140018005002a00cc00d802504ce046a012c08702ae009c00984a114a9006e00d811b044e01c401c401b810e190c4d0806d14bd001600a83670066006c002864304ce034c0128e170f2a00b43278bb313ce261c4c48b9908060df407780e906c60f2c06c8c06804b0ce40928c32803700cc016864300b6385c3da879f003600941be89e90126278a012cb91173602944ef401b986200f4519401581fa001401980150036099c020401b9c2e1024321801b0f3e027c73b864f13d5006e0698c31006e289c234806117a900563218267017e174c01686431c2e0cf4204805b0c9e30cc0b98c31002a232c1be89e8802b17c453389da800b1934002400f8806332a002c081000a006c03e4005810200143218aaa800b099c0408033001e0054002805f00ae01744da89fb01ca2bf401b840915da0df464784771601003e0408015010200cc01686ff0f6a1bd460d87650eea1d8c0458107005a09a461181cd038e0724106827704c200ec147800f0e32009456a400f977a003c567403b8c9200ec0128bdc811709a42e9807e810300cc2e8808103220ce40928590810303f43bb80330c9e350c3ba805d005a190c3f685d100ff2fa41658bec806f174c01b84b0806701fc770864b00fe00cc06f404b8022015c0fc870c80471b442e48339034e012c01185911d3a05141bc8de3021238e203fc08b006601fa033c26716cd00de0048d5507ce06741e240218042017c37b8c2f06c210142758066806700cc01b407d802226b203cc01f00f1015602a806a80f300444ed4071820201c203ac597188101c62e486d119d232da036c027094101ae2038ee080530b142c1811d059200a2017c595005d0146141805080d301f401840678a12025a031c6ff0f3e1ed401e40618812015c662405b88122a1a02cc021016d00ce019836680ab1744112405184ea088c144404f801230c200cc019068901363218367166a000458e404996ca3614503404782c23b3a022c08b0015010e1a1820e8083190c5ed403b8c9a19245df40398c92200a017c0d506a900ae1ee8358804b017c03840138026015200ac64d0007190c53140018002007c017802b0116190c6188b9a80030004017802b004a060a000c0150006022c02181d300560094000815903722b2c54d80331746032c5c7803906f6079c0204033811630ea00ac03b0066022c017802b0091000e0ac802b005e1de401781d318461d8c394875d0ed209a40458043005600040018107002a064c1668d6702ca08340b681bd01ba09dc0334015817200cc61d8ac88007074c61187630e5209a403081a3022a00cc61d814301a62b244f08c311712000c00a8a1480070b1405e853903e608140fe8ba900060f3c0404043809a00bc321802b02b22ed2017c02b004a00040ac8047009e014400b801b0022057c5aa8b6303a600bc07b839f14fa281c4e78143058a02f402280a100862d9c09a8b651af2329c1ba8121169101460158047004a2d8c0ac8b55009b00bc01d4047805600940ac80470066013c5b1865516aa0b840e9806100360132027c047005605645aa802516c600cc00085d1009e281c6188b3d003e01ac0d08b670f2a08b47338d3f079e2d92027c02b02b22d540128b630066005c01d40478116011c015c08b0055011600483048087081409d40398072010a01dc5d1007500e605e812f00a2013c06280030556) (ReplayFast.packedGroup 3 0x254054870f06ea014a00ac02d0e1e0dec5ab8b63029a2dc2009cb3b167a12845a0400984ce19343278009001a00cc1ad842d000a000c009805d00be015c0838bb91a9a2862009c5c70c9a190c32785d5005a1d9437f87750f3e1ed407d80130806140c05183c907a20dec01a8591018e01fc008825d04be0cac6df820310e221dc62a80851445004e5d98bb9181604b45d840118106072409f81ca801b00142e2813c8013001c0ca4005800e0024019802d00060014005800d167a2d940998b54801b002c019800d0669002e02e805f083a041c0b7800b03510036320802d0dfe2de432080cd16b9002632686490c9e))) (q (ReplayFast.packedGroup 2 0x2d3c0068005005a001c00180130836002c06380190dfe00540088b6716aa2dac3cf8051003a2aea00cc64700660d6c5a7841b0016031c00a8cc5002201445614013805a2cec59e8b4100be0532007c00d0066003c035400d801200cc0038003001a041c02e835b169e00b437a8c1b002600540f08dc9041a) (q (ReplayFast.packedGroup 1 0x193c026400380aa011c0018007000a005c055806b0052010a003c06b000a001c00f8194800f0ce40224005800a022407e800584ce0024019835b001e) (ReplayFast.packedGroup 0 0x600040dc80048007000c002807a800308cc000806a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22947 : (runProg 6 (evenMask 217) (s22947,get4 s22947 0) p22947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h85 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1129 85),(R Z6960 u89 89),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z1989,Z2796⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4592,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1385,(R Z7243 u89 89),Z1385,Z1385⟩,Z2180,Z3077⟩,⟨⟨(R Z533 u9 9),Z5406,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1599 96),(R Z7487 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2329,Z3328⟩,⟨⟨Z719,(R Z6557 u122 122),Z719,Z719⟩,⟨Z1828,(R (R Z7730 u89 89) u122 122),Z1828,Z1828⟩,(R u112 Z2478 112),Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1178 85),(R (R Z7019 u105 105) u122 122),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2019,Z2840⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4946,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1425 32),(R (R Z7275 u105 105) u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2207,Z3139⟩,⟨⟨Z565,Z5460,Z565,Z565⟩,⟨(R u32 Z1642 32),(R Z7580 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2352 48),Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6745 u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1860,(R Z7767 u122 122),Z1860,Z1860⟩,Z2648,Z3653⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,⟨(R u32 Z1218 32),(R Z7118 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2045 48),(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨Z391,Z5116,Z391,Z391⟩,⟨Z1489,(R (R Z7350 u89 89) u122 122),Z1489,Z1489⟩,(R u48 Z2243 48),(R Z3210 u122 122)⟩,⟨⟨Z617,Z5636,Z617,Z617⟩,⟨Z1723,(R Z7693 u89 89),Z1723,Z1723⟩,(R u48 Z2403 48),Z3446⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z6803 u82 82) u122 122),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1918,(R Z7819 u105 105),Z1918,Z1918⟩,(R u113 Z2708 113),Z3703⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4424,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z7156 u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u57 Z2089 57),Z3005⟩,⟨⟨(R Z483 u9 9),Z5241,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1548 96),(R Z7438 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2281 112),Z3262⟩,⟨⟨Z657,Z6311,Z657,Z657⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7711 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u112 Z2435 112),Z3493⟩,⟨⟨Z1025,(R Z6849 u105 105),Z1025,Z1025⟩,Z1954,(R (R Z2757 u50 50) u53 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z6986 u89 89),Z1141,Z1141⟩,Z1996,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z300,Z4800,Z300,Z300⟩,⟨Z1403,Z7248,Z1403,Z1403⟩,(R (R Z2186 u105 105) u122 122),Z3088⟩,⟨⟨Z539,Z5432,Z539,Z539⟩,⟨(R u96 Z1603 96),(R (R Z7516 u82 82) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2336,Z3339⟩,⟨⟨Z724,(R Z6639 u105 105),Z724,Z724⟩,⟨Z1844,(R Z7734 u105 105),Z1844,Z1844⟩,(R u112 Z2487 112),Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4012,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1188 85),(R Z7042 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2024,Z2865⟩,⟨⟨Z353,Z4979,Z353,Z353⟩,⟨(R u96 Z1440 96),(R Z7284 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2214,(R Z3153 u121 121)⟩,⟨⟨Z588,Z5470,Z588,Z588⟩,⟨(R u96 Z1646 96),(R (R Z7585 u89 89) u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2375 112),Z3418⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6757 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1866,(R Z7777 u105 105),Z1866,Z1866⟩,(R (R Z2652 u50 50) u51 51),Z3660⟩⟩,⟨⟨⟨Z185,Z4268,Z185,Z185⟩,⟨(R u96 Z1232 96),(R Z7122 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2058 112),(R u57 (R u49 Z2908 49) 57)⟩,⟨⟨Z405,Z5123,Z405,Z405⟩,⟨(R u85 Z1507 85),(R Z7363 u105 105),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2253 48),Z3233⟩,⟨⟨Z628,Z6063,Z628,Z628⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7698 u89 89) u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u48 Z2407 48),Z3455⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6815 u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1924,(R Z7823 u105 105),Z1924,Z1924⟩,(R u113 Z2718 113),Z3716⟩⟩,⟨⟨⟨Z256,Z4448,Z256,Z256⟩,⟨Z1315,(R Z7191 u89 89),Z1315,Z1315⟩,Z2138,Z3018⟩,⟨⟨Z491,Z5314,Z491,Z491⟩,⟨(R u96 Z1558 96),Z7445,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2292,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z669 u69 69),(R Z6338 u122 122),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R (R Z7715 u89 89) u105 105) u122 122),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u48 Z2457 48),Z3500⟩,⟨⟨(R Z1039 u82 82),(R (R Z6866 u105 105) u122 122),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z1959,Z2771,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z6993,Z1155,Z1155⟩,Z2006,Z2822⟩,⟨⟨Z310,Z4808,Z310,Z310⟩,⟨(R Z1407 u89 89),Z7255,(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2191,Z3103⟩,⟨⟨Z551,Z5436,Z551,Z551⟩,⟨(R u96 Z1607 96),(R (R Z7524 u82 82) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2343 u105 105),Z3372⟩,⟨⟨Z749,(R (R Z6644 u105 105) u122 122),Z749,Z749⟩,⟨Z1848,(R Z7745 u122 122),Z1848,Z1848⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,(R Z7057 u89 89),Z1193,Z1193⟩,Z2028,Z2873⟩,⟨⟨Z365,Z4987,Z365,Z365⟩,⟨(R u96 Z1450 96),(R Z7321 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2232,Z3192⟩,⟨⟨Z599,Z5503,Z599,Z599⟩,⟨(R u96 Z1652 96),(R Z7612 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2385 112),Z3428⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6772 u105 105),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,(R Z7797 u105 105),Z1873,Z1873⟩,Z2670,Z3666⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4288,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),(R Z7126 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2067 112),(R u57 Z2949 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z5202,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1519,(R Z7379 u105 105),Z1519,Z1519⟩,(R u48 Z2260 48),Z3248⟩,⟨⟨(R Z640 u9 9),(R Z6142 u105 105),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1759,(R (R Z7702 u89 89) u122 122),Z1759,Z1759⟩,(R u48 Z2411 48),Z3462⟩,⟨⟨Z992,(R Z6833 u89 89),Z992,Z992⟩,⟨Z1931,(R Z7828 u105 105),Z1931,Z1931⟩,(R u113 (R u85 Z2725 85) 113),Z3739⟩⟩,⟨⟨⟨Z267,Z4484,Z267,Z267⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z7216 u89 89),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,Z2146,Z3044⟩,⟨⟨(R Z509 u66 66),Z5357,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1573 32),(R Z7454 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2307,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z692,(R (R Z6507 u89 89) u105 105),Z692,Z692⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7719 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u48 Z2463 48),Z3531⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6907,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z1968,Z2778,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,(R Z7009 u105 105),Z1168,Z1168⟩,Z2014,(R Z2834 u115 115)⟩,⟨⟨Z334,Z4911,Z334,Z334⟩,⟨(R u32 Z1414 32),(R Z7262 u122 122),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2203,Z3121⟩,⟨⟨(R Z560 u67 67),Z5440,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1633 32),(R Z7533 u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2347 u105 105),Z3388⟩,⟨⟨Z773,(R Z6724 u105 105),Z773,Z773⟩,⟨Z1854,(R Z7750 u105 105),Z1854,Z1854⟩,(R (R Z2574 u82 82) u122 122),Z3644⟩⟩,⟨⟨⟨Z150,Z4096,Z150,Z150⟩,⟨(R u32 Z1206 32),(R Z7071 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2035 48),Z2891⟩,⟨⟨Z378,Z5060,Z378,Z378⟩,⟨(R u96 Z1458 96),(R Z7344 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2238 u105 105),(R Z3205 u122 122)⟩,⟨⟨Z612,Z5625,Z612,Z612⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7688 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2389 112),Z3436⟩,⟨⟨Z936,(R (R Z6795 u82 82) u89 89),Z936,Z936⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7802 u105 105),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z2675 u115 115),Z3675⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4332,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),(R Z7149 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2074 112),Z2958⟩,⟨⟨Z475,Z5214,Z475,Z475⟩,⟨(R u32 Z1531 32),(R Z7412 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2274 112),Z3254⟩,⟨⟨Z650,(R Z6205 u105 105),Z650,Z650⟩,⟨(R Z1763 u66 66),(R Z7707 u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u112 Z2431 112),Z3467⟩,⟨⟨Z1005,Z6840,Z1005,Z1005⟩,⟨Z1948,(R Z7843 u122 122),Z1948,Z1948⟩,Z2749,Z3759⟩⟩,⟨⟨⟨Z288,Z4536,Z288,Z288⟩,⟨Z1371,(R Z7238 u89 89),Z1371,Z1371⟩,Z2158,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z518,Z5397,Z518,Z518⟩,⟨(R u32 Z1577 32),(R Z7468 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2314,Z3323⟩,⟨⟨Z702,(R (R Z6522 u89 89) u122 122),Z702,Z702⟩,⟨Z1820,(R (R Z7724 u89 89) u122 122),Z1820,Z1820⟩,(R u112 Z2473 112),Z3589⟩,⟨⟨Z1114,(R Z6943 u122 122),Z1114,Z1114⟩,Z1974,Z2784,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1130 85),(R Z6982 u89 89),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z1990,Z2797⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4596,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1394,(R (R Z7245 u89 89) u122 122),Z1394,Z1394⟩,(R (R Z2183 u105 105) u122 122),Z3078⟩,⟨⟨(R Z534 u9 9),Z5418,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1600 96),(R (R Z7490 u82 82) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2330,Z3333⟩,⟨⟨Z720,(R Z6602 u105 105),Z720,Z720⟩,⟨Z1834,(R (R Z7731 u89 89) u122 122),Z1834,Z1834⟩,(R u112 Z2480 112),Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1185 85),(R Z7021 u105 105),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2020,Z2841⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4951,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),(R Z7277 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2209,Z3141⟩,⟨⟨Z567,Z5467,Z567,Z567⟩,⟨(R u96 Z1643 96),(R (R Z7581 u89 89) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2359 48),Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6750 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1863,(R Z7769 u105 105),Z1863,Z1863⟩,(R (R Z2649 u50 50) u51 51),Z3654⟩⟩,⟨⟨⟨Z164,Z4216,Z164,Z164⟩,⟨(R u32 Z1219 32),(R Z7119 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2047 48),(R u57 (R u49 Z2902 49) 57)⟩,⟨⟨Z392,Z5118,Z392,Z392⟩,⟨(R u85 Z1500 85),(R Z7351 u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2247 48),Z3211⟩,⟨⟨Z618,Z5963,Z618,Z618⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7694 u89 89) u122 122),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u48 Z2404 48),Z3451⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6807 u89 89),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1920 u69 69),(R (R Z7820 u105 105) u122 122),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u113 Z2712 113),Z3706⟩⟩,⟨⟨⟨Z247,Z4432,Z247,Z247⟩,⟨Z1307,(R Z7171 u122 122),Z1307,Z1307⟩,(R u57 Z2095 57),Z3006⟩,⟨⟨(R Z484 u9 9),Z5242,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1549 96),(R Z7439 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2285 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z663,Z6315,Z663,Z663⟩,⟨(R Z1787 u33 33),(R (R Z7712 u89 89) u105 105),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u112 Z2436 112),Z3495⟩,⟨⟨Z1035,(R Z6860 u122 122),Z1035,Z1035⟩,Z1955,(R (R Z2759 u50 50) u53 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z3861,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨(R Z1147 u82 82),(R Z6988 u89 89),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z1999,Z2815⟩,⟨⟨Z302,Z4802,Z302,Z302⟩,⟨Z1404,Z7249,Z1404,Z1404⟩,(R (R Z2187 u105 105) u122 122),(R Z3099 u122 122)⟩,⟨⟨Z542,Z5433,Z542,Z542⟩,⟨(R u96 Z1604 96),(R (R Z7517 u82 82) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2337,Z3351⟩,⟨⟨Z735,(R (R Z6641 u105 105) u122 122),Z735,Z735⟩,⟨Z1845,(R Z7738 u122 122),Z1845,Z1845⟩,(R u113 Z2507 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1189 85),(R Z7046 u105 105),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2025,Z2866⟩,⟨⟨Z354,Z4982,Z354,Z354⟩,⟨(R u96 Z1444 96),(R Z7291 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2223,(R Z3156 u121 121)⟩,⟨⟨Z590,Z5483,Z590,Z590⟩,⟨(R u96 Z1648 96),(R Z7586 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2376 112),Z3420⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6761 u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1867,(R (R Z7779 u105 105) u122 122),Z1867,Z1867⟩,Z2665,Z3661⟩⟩,⟨⟨⟨Z186,Z4272,Z186,Z186⟩,⟨(R u96 Z1235 96),(R Z7123 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2061 112),(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨(R u65 Z434 65),Z5125,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1508,(R Z7370 u105 105),Z1508,Z1508⟩,(R u48 Z2254 48),Z3234⟩,⟨⟨Z633,(R Z6074 u105 105),Z633,Z633⟩,⟨Z1749,(R Z7699 u89 89),Z1749,Z1749⟩,(R u48 Z2408 48),Z3456⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6829 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1925,(R (R Z7824 u105 105) u122 122),Z1925,Z1925⟩,(R u113 Z2719 113),Z3719⟩⟩,⟨⟨⟨Z257,Z4452,Z257,Z257⟩,⟨Z1316,(R Z7205 u82 82),Z1316,Z1316⟩,Z2141,Z3031⟩,⟨⟨Z492,Z5321,Z492,Z492⟩,⟨(R u96 Z1559 96),(R Z7446 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2295,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z670 u69 69),(R (R Z6374 u82 82) u105 105),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1796,(R (R Z7716 u89 89) u105 105),Z1796,Z1796⟩,(R u48 Z2459 48),Z3501⟩,⟨⟨Z1040,(R Z6868 u105 105),Z1040,Z1040⟩,Z1960,Z2774,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R Z6994 u105 105),Z1158,Z1158⟩,Z2007,Z2823⟩,⟨⟨Z322,Z4809,Z322,Z322⟩,⟨(R Z1409 u89 89),Z7256,(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2192,(R Z3104 u122 122)⟩,⟨⟨Z554,Z5437,Z554,Z554⟩,⟨(R u96 Z1608 96),(R Z7525 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2344 u105 105),Z3375⟩,⟨⟨Z761,(R Z6650 u105 105),Z761,Z761⟩,⟨Z1850,Z7747,Z1850,Z1850⟩,(R u113 Z2549 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1194,(R Z7061 u105 105),Z1194,Z1194⟩,Z2029,Z2887⟩,⟨⟨Z366,Z4989,Z366,Z366⟩,⟨(R u96 Z1452 96),(R Z7325 u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2234,Z3193⟩,⟨⟨Z600,Z5592,Z600,Z600⟩,⟨(R u96 Z1653 96),(R Z7613 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2386 112),Z3432⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6773,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1886,(R Z7799 u105 105),Z1886,Z1886⟩,Z2671,Z3668⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4292,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),(R Z7127 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2070 112),(R u57 Z2952 57)⟩,⟨⟨Z459,Z5208,Z459,Z459⟩,⟨(R u32 Z1520 32),(R (R Z7380 u105 105) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2261 48),Z3249⟩,⟨⟨(R Z643 u9 9),Z6193,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1760 u66 66),(R Z7703 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u112 Z2428 112),Z3463⟩,⟨⟨Z993,(R Z6834 u89 89),Z993,Z993⟩,⟨Z1932,(R (R Z7830 u105 105) u122 122),Z1932,Z1932⟩,(R u113 (R u85 Z2726 85) 113),Z3741⟩⟩,⟨⟨⟨Z268,Z4496,Z268,Z268⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z7217,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,Z2150,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨(R Z510 u66 66),Z5383,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1574 32),Z7460,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2310,Z3317⟩,⟨⟨Z694,(R (R Z6508 u89 89) u105 105),Z694,Z694⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7720 u89 89) u122 122),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u48 Z2466 48),Z3536⟩,⟨⟨Z1095,(R Z6910 u105 105),Z1095,Z1095⟩,Z1969,Z2780,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1173,(R Z7013 u122 122),Z1173,Z1173⟩,Z2015,(R Z2835 u115 115)⟩,⟨⟨Z335,Z4921,Z335,Z335⟩,⟨(R u32 Z1418 32),(R Z7265 u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2204,Z3133⟩,⟨⟨(R Z562 u67 67),Z5442,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1636 32),(R (R Z7536 u82 82) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2348,Z3392⟩,⟨⟨Z774,Z6732,Z774,Z774⟩,⟨Z1856,(R (R Z7751 u105 105) u122 122),Z1856,Z1856⟩,Z2628,Z3645⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,⟨(R u32 Z1209 32),(R Z7079 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2038 48),Z2892⟩,⟨⟨Z379,Z5082,Z379,Z379⟩,⟨Z1466,(R (R Z7346 u89 89) u105 105),Z1466,Z1466⟩,(R Z2239 u105 105),(R Z3206 u122 122)⟩,⟨⟨Z613,Z5633,Z613,Z613⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7689 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2390 112),Z3437⟩,⟨⟨Z944,(R Z6796 u82 82),Z944,Z944⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7812 u122 122),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z2676 u115 115),Z3680⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4336,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1255,(R Z7153 u105 105),Z1255,Z1255⟩,(R u112 Z2076 112),Z2962⟩,⟨⟨Z478,Z5217,Z478,Z478⟩,⟨(R u32 Z1533 32),(R Z7434 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2275 112),Z3255⟩,⟨⟨Z651,(R Z6207 u105 105),Z651,Z651⟩,⟨Z1765,(R Z7708 u89 89),Z1765,Z1765⟩,(R u112 Z2432 112),Z3488⟩,⟨⟨Z1021,(R Z6841 u105 105),Z1021,Z1021⟩,⟨Z1950,(R Z7850 u122 122),Z1950,Z1950⟩,Z2750,Z3760⟩⟩,⟨⟨⟨Z289,Z4564,Z289,Z289⟩,⟨Z1374,(R Z7239 u89 89),Z1374,Z1374⟩,Z2159,Z3052⟩,⟨⟨Z519,Z5398,Z519,Z519⟩,⟨(R u32 Z1578 32),(R (R Z7471 u105 105) u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2315,Z3325⟩,⟨⟨Z704,(R (R Z6523 u89 89) u122 122),Z704,Z704⟩,⟨Z1821,(R Z7725 u89 89),Z1821,Z1821⟩,(R u112 Z2474 112),Z3596⟩,⟨⟨(R Z1119 u21 21),Z6945,(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z1976,Z2786,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1131 85),(R Z6984 u89 89),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z1993,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4787,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1395,(R Z7246 u89 89),Z1395,Z1395⟩,(R Z2184 u105 105),Z3086⟩,⟨⟨(R Z536 u9 9),Z5423,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1601 96),(R Z7491 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2331,Z3335⟩,⟨⟨Z721,(R Z6634 u105 105),Z721,Z721⟩,⟨Z1840,(R Z7732 u89 89),Z1840,Z1840⟩,(R u112 Z2481 112),Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1186 85),(R Z7024 u122 122),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2021,Z2861⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4953,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),(R Z7280 u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2211,Z3147⟩,⟨⟨Z568,Z5468,Z568,Z568⟩,⟨(R u96 Z1644 96),(R Z7582 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2361 48),Z3412⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6753 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1864,(R Z7773 u122 122),Z1864,Z1864⟩,(R (R Z2650 u50 50) u51 51),Z3656⟩⟩,⟨⟨⟨Z165,Z4256,Z165,Z165⟩,⟨(R u32 Z1221 32),(R Z7120 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2048 48),(R u57 (R u49 Z2904 49) 57)⟩,⟨⟨Z403,Z5120,Z403,Z403⟩,⟨(R u85 Z1501 85),Z7354,(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2248 48),Z3223⟩,⟨⟨Z621,(R Z6002 u105 105),Z621,Z621⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7695 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u48 Z2405 48),Z3452⟩,⟨⟨Z967,Z6808,Z967,Z967⟩,⟨(R Z1922 u69 69),(R Z7821 u105 105),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u113 Z2713 113),Z3708⟩⟩,⟨⟨⟨Z251,Z4436,Z251,Z251⟩,⟨Z1309,(R Z7177 u89 89),Z1309,Z1309⟩,(R (R Z2105 u9 9) u33 33),Z3009⟩,⟨⟨Z486,Z5288,Z486,Z486⟩,⟨(R u96 Z1556 96),(R (R Z7441 u89 89) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2286 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z665 u69 69),Z6319,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7713 u89 89) u105 105),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u112 Z2437 112),Z3496⟩,⟨⟨(R Z1037 u82 82),(R Z6864 u105 105),(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z1956,Z2762,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R (R Z6989 u89 89) u122 122),Z1148,Z1148⟩,Z2002,Z2816⟩,⟨⟨Z308,Z4803,Z308,Z308⟩,⟨Z1405,(R Z7250 u105 105),Z1405,Z1405⟩,(R Z2188 u122 122),(R Z3100 u122 122)⟩,⟨⟨Z544,Z5434,Z544,Z544⟩,⟨(R u96 Z1605 96),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2341,Z3352⟩,⟨⟨Z747,(R (R Z6642 u105 105) u122 122),Z747,Z747⟩,⟨Z1846,Z7739,Z1846,Z1846⟩,(R u113 Z2509 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1190 85),(R Z7050 u122 122),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2026,Z2867⟩,⟨⟨Z356,Z4984,Z356,Z356⟩,⟨(R u96 Z1445 96),(R Z7296 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2224,(R Z3157 u121 121)⟩,⟨⟨Z591,Z5490,Z591,Z591⟩,⟨(R u96 Z1649 96),(R Z7590 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2377 112),Z3424⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6763,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1868,(R Z7781 u105 105),Z1868,Z1868⟩,Z2667,Z3663⟩⟩,⟨⟨⟨Z187,Z4276,Z187,Z187⟩,⟨(R u96 Z1236 96),(R Z7124 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2064 112),(R u57 (R u49 Z2911 49) 57)⟩,⟨⟨(R u65 Z437 65),Z5150,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1512 85),(R Z7374 u122 122),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2255 48),Z3235⟩,⟨⟨Z634,(R Z6076 u105 105),Z634,Z634⟩,⟨Z1750,(R Z7700 u89 89),Z1750,Z1750⟩,(R u48 Z2409 48),Z3458⟩,⟨⟨Z989,(R Z6830 u89 89),Z989,Z989⟩,⟨Z1929,(R Z7825 u105 105),Z1929,Z1929⟩,(R u113 (R u85 Z2720 85) 113),Z3733⟩⟩,⟨⟨⟨Z262,Z4468,Z262,Z262⟩,⟨Z1317,(R (R Z7208 u82 82) u105 105),Z1317,Z1317⟩,Z2144,Z3032⟩,⟨⟨(R Z506 u66 66),Z5346,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1560 96),Z7452,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2304,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z671,(R Z6422 u105 105),Z671,Z671⟩,⟨(R Z1812 u115 115),(R (R Z7717 u89 89) u105 105),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u48 Z2461 48),Z3505⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z6871 u122 122),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z1963,Z2775,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1166,(R Z7002 u105 105),Z1166,Z1166⟩,Z2009,Z2827⟩,⟨⟨Z323,Z4810,Z323,Z323⟩,⟨(R Z1410 u89 89),(R Z7258 u105 105),(R Z1410 u89 89),(R Z1410 u89 89)⟩,Z2198,Z3105⟩,⟨⟨Z557,Z5438,Z557,Z557⟩,⟨(R u32 Z1627 32),(R (R Z7528 u82 82) u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2345,Z3384⟩,⟨⟨Z771,Z6714,Z771,Z771⟩,⟨Z1852,(R Z7748 u105 105),Z1852,Z1852⟩,(R u113 Z2551 113),Z3641⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨Z1199,(R Z7065 u122 122),Z1199,Z1199⟩,Z2030,Z2888⟩,⟨⟨Z375,Z5014,Z375,Z375⟩,⟨(R u96 Z1456 96),(R Z7329 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2235,Z3194⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R u96 Z1655 96),(R (R Z7615 u105 105) u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2387 112),Z3433⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6792,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7800 u105 105) u122 122),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2672,Z3670⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4312,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),(R Z7130 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2071 112),(R u57 Z2953 57)⟩,⟨⟨Z471,Z5209,Z471,Z471⟩,⟨(R u32 Z1522 32),Z7394,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2269 112),Z3251⟩,⟨⟨(R Z644 u9 9),Z6197,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1761 u66 66),(R (R Z7705 u89 89) u105 105),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u112 Z2429 112),Z3464⟩,⟨⟨Z999,(R (R Z6836 u89 89) u122 122),Z999,Z999⟩,⟨Z1934,(R (R Z7831 u105 105) u122 122),Z1934,Z1934⟩,Z2734,Z3756⟩⟩,⟨⟨⟨Z270,Z4516,Z270,Z270⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R Z7220 u105 105),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,Z2153,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨(R Z511 u66 66),Z5384,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1575 32),(R Z7461 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2312,Z3319⟩,⟨⟨Z695,(R Z6514 u89 89),Z695,Z695⟩,⟨Z1818,(R Z7721 u89 89),Z1818,Z1818⟩,(R u48 Z2471 48),Z3560⟩,⟨⟨Z1108,Z6916,Z1108,Z1108⟩,Z1971,Z2781,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1175 85),(R Z7016 u105 105),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2016,(R Z2836 u115 115)⟩,⟨⟨Z336,Z4924,Z336,Z336⟩,⟨(R u32 Z1419 32),(R Z7269 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2205,Z3134⟩,⟨⟨(R Z563 u67 67),Z5454,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1638 32),(R (R (R Z7549 u82 82) u105 105) u122 122),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2349 48),Z3393⟩,⟨⟨Z775,Z6735,Z775,Z775⟩,⟨Z1858,(R Z7752 u105 105),Z1858,Z1858⟩,Z2645,Z3649⟩⟩,⟨⟨⟨Z159,Z4132,Z159,Z159⟩,⟨(R u32 Z1210 32),(R Z7096 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2039 48),(R u57 (R u49 Z2895 49) 57)⟩,⟨⟨Z380,Z5089,Z380,Z380⟩,⟨Z1485,(R Z7347 u89 89),Z1485,Z1485⟩,(R Z2241 u105 105),(R Z3207 u122 122)⟩,⟨⟨Z614,Z5634,Z614,Z614⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7690 u89 89) u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2401,Z3439⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6797 u82 82),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7814,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R Z2677 u115 115),Z3697⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4344,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u57 Z1258 57),(R Z7154 u105 105),(R u57 Z1258 57),(R u57 Z1258 57)⟩,Z2084,Z2999⟩,⟨⟨(R Z480 u9 9),Z5235,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1546 96),(R Z7436 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2279 112),Z3260⟩,⟨⟨Z654,(R Z6221 u122 122),Z654,Z654⟩,⟨Z1770,(R (R Z7709 u89 89) u122 122),Z1770,Z1770⟩,(R u112 Z2433 112),Z3489⟩,⟨⟨Z1023,Z6842,Z1023,Z1023⟩,⟨Z1951,Z7851,Z1951,Z1951⟩,(R (R Z2755 u50 50) u53 53),Z3761⟩⟩,⟨⟨⟨Z293,Z4568,Z293,Z293⟩,⟨Z1375,(R (R Z7241 u89 89) u105 105),Z1375,Z1375⟩,Z2162,Z3054⟩,⟨⟨Z522,Z5403,Z522,Z522⟩,⟨(R u32 Z1579 32),Z7485,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2318,Z3326⟩,⟨⟨Z715,(R (R Z6524 u89 89) u122 122),Z715,Z715⟩,⟨Z1822,(R Z7726 u89 89),Z1822,Z1822⟩,(R u112 Z2476 112),Z3613⟩,⟨⟨(R u85 Z1124 85),(R (R Z6948 u82 82) u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z1977,Z2787,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3859,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1137,(R (R Z6985 u89 89) u105 105),Z1137,Z1137⟩,Z1995,(R Z2812 u51 51)⟩,⟨⟨(R Z299 u66 66),Z4793,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1396,(R Z7247 u89 89),Z1396,Z1396⟩,(R (R Z2185 u105 105) u122 122),Z3087⟩,⟨⟨(R Z538 u9 9),Z5431,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1602 96),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2335,Z3337⟩,⟨⟨Z723,(R Z6637 u105 105),Z723,Z723⟩,⟨Z1843,Z7733,Z1843,Z1843⟩,(R u112 Z2485 112),Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3988,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1187 85),(R Z7035 u122 122),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2022,Z2864⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4959,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z7282,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2212,(R Z3152 u121 121)⟩,⟨⟨Z587,Z5469,Z587,Z587⟩,⟨(R u96 Z1645 96),(R Z7583 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2363 48),Z3417⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6754,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1865,Z7775,Z1865,Z1865⟩,(R (R Z2651 u50 50) u51 51),Z3658⟩⟩,⟨⟨⟨Z184,Z4264,Z184,Z184⟩,⟨(R u96 Z1229 96),(R (R Z7121 u89 89) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2050 48),(R u57 (R u49 Z2907 49) 57)⟩,⟨⟨Z404,Z5122,Z404,Z404⟩,⟨Z1502,(R Z7355 u105 105),Z1502,Z1502⟩,(R u48 Z2249 48),Z3225⟩,⟨⟨Z622,Z6035,Z622,Z622⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7697 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u48 Z2406 48),Z3454⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6809,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1923 u69 69),(R Z7822 u105 105),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u113 (R u85 Z2714 85) 113),Z3710⟩⟩,⟨⟨⟨Z255,Z4444,Z255,Z255⟩,⟨Z1312,(R Z7185 u122 122),Z1312,Z1312⟩,Z2136,(R u57 Z3015 57)⟩,⟨⟨Z489,Z5290,Z489,Z489⟩,⟨(R u96 Z1557 96),(R Z7442 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2287 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z668 u69 69),(R Z6322 u105 105),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7714 u89 89) u105 105),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u48 Z2456 48),Z3498⟩,⟨⟨(R Z1038 u82 82),(R Z6865 u105 105),(R Z1038 u82 82),(R Z1038 u82 82)⟩,Z1957,Z2768,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,Z6992,Z1154,Z1154⟩,Z2004,Z2821⟩,⟨⟨Z309,Z4807,Z309,Z309⟩,⟨Z1406,(R Z7254 u122 122),Z1406,Z1406⟩,Z2189,(R Z3101 u122 122)⟩,⟨⟨Z545,Z5435,Z545,Z545⟩,⟨(R u96 Z1606 96),(R Z7522 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2342 u105 105),Z3359⟩,⟨⟨Z748,(R (R Z6643 u105 105) u122 122),Z748,Z748⟩,⟨Z1847,(R Z7741 u105 105),Z1847,Z1847⟩,(R u113 Z2516 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z7055,Z1191,Z1191⟩,Z2027,Z2872⟩,⟨⟨Z357,Z4985,Z357,Z357⟩,⟨(R u96 Z1446 96),(R (R Z7313 u82 82) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2225,Z3158⟩,⟨⟨Z593,Z5499,Z593,Z593⟩,⟨(R u96 Z1650 96),(R Z7594 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2378 112),Z3427⟩,⟨⟨Z894,Z6766,Z894,Z894⟩,⟨Z1871,(R Z7784 u122 122),Z1871,Z1871⟩,Z2669,Z3665⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4280,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),(R (R Z7125 u89 89) u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2065 112),(R u57 (R u49 Z2913 49) 57)⟩,⟨⟨(R u65 Z443 65),Z5196,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1515 u89 89),Z7376,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2259 48),Z3236⟩,⟨⟨(R Z639 u9 9),(R Z6126 u89 89),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1752,(R Z7701 u89 89),Z1752,Z1752⟩,(R u48 Z2410 48),Z3460⟩,⟨⟨Z991,(R (R Z6832 u89 89) u105 105),Z991,Z991⟩,⟨Z1930,(R (R Z7827 u105 105) u122 122),Z1930,Z1930⟩,(R u113 Z2724 113),Z3735⟩⟩,⟨⟨⟨Z263,Z4476,Z263,Z263⟩,⟨Z1327,(R (R Z7212 u82 82) u122 122),Z1327,Z1327⟩,Z2145,Z3035⟩,⟨⟨(R Z507 u66 66),Z5348,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1561 96),Z7453,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2306,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z676,(R (R Z6506 u89 89) u105 105),Z676,Z676⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7718 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u48 Z2462 48),Z3506⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6890 u89 89),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z1966,Z2777,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z7006 u122 122),Z1167,Z1167⟩,Z2010,Z2833⟩,⟨⟨Z326,Z4906,Z326,Z326⟩,⟨(R Z1412 u89 89),Z7259,(R Z1412 u89 89),(R Z1412 u89 89)⟩,Z2199,(R u57 Z3118 57)⟩,⟨⟨(R Z559 u67 67),Z5439,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z7532 u82 82) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2346 u105 105),Z3385⟩,⟨⟨Z772,(R Z6720 u89 89),Z772,Z772⟩,⟨Z1853,(R Z7749 u105 105),Z1853,Z1853⟩,(R u113 Z2554 113),Z3642⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,⟨Z1201,Z7069,Z1201,Z1201⟩,(R u48 Z2032 48),Z2890⟩,⟨⟨Z377,Z5058,Z377,Z377⟩,⟨(R u96 Z1457 96),(R Z7343 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2237 u105 105),Z3204⟩,⟨⟨Z606,Z5618,Z606,Z606⟩,⟨(R u96 Z1658 96),(R Z7616 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2388 112),Z3434⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6793 u82 82),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1893 u33 33),(R Z7801 u105 105),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2673,Z3672⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4320,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),(R Z7145 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2073 112),(R u57 Z2956 57)⟩,⟨⟨Z472,Z5211,Z472,Z472⟩,⟨(R u32 Z1530 32),(R Z7396 u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2273 112),Z3252⟩,⟨⟨Z647,Z6199,Z647,Z647⟩,⟨(R Z1762 u66 66),(R Z7706 u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u112 Z2430 112),Z3465⟩,⟨⟨Z1004,(R Z6837 u89 89),Z1004,Z1004⟩,⟨Z1943,(R Z7832 u105 105),Z1943,Z1943⟩,Z2748,Z3758⟩⟩,⟨⟨⟨Z272,Z4524,Z272,Z272⟩,⟨Z1360,(R Z7224 u122 122),Z1360,Z1360⟩,Z2156,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z512,Z5385,Z512,Z512⟩,⟨(R u32 Z1576 32),(R Z7465 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2313,Z3321⟩,⟨⟨Z697,(R (R Z6521 u89 89) u122 122),Z697,Z697⟩,⟨Z1819,(R Z7723 u89 89),Z1819,Z1819⟩,(R u112 Z2472 112),Z3572⟩,⟨⟨Z1113,(R Z6925 u105 105),Z1113,Z1113⟩,Z1972,Z2783,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1177 85),(R Z7017 u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2018,(R Z2839 u115 115)⟩,⟨⟨Z346,Z4940,Z346,Z346⟩,⟨(R u32 Z1420 32),(R Z7272 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2206,Z3135⟩,⟨⟨(R Z564 u67 67),Z5459,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1640 32),(R Z7578 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u48 Z2350 48),Z3394⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6737 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1859,(R Z7753 u105 105),Z1859,Z1859⟩,Z2647,Z3651⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,⟨(R u32 Z1216 32),Z7099,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2041 48),(R u57 (R u49 Z2898 49) 57)⟩,⟨⟨Z385,Z5095,Z385,Z385⟩,⟨(R Z1488 u21 21),(R Z7348 u89 89),(R Z1488 u21 21),(R Z1488 u21 21)⟩,Z2242,Z3208⟩,⟨⟨Z616,Z5635,Z616,Z616⟩,⟨Z1712,(R Z7691 u89 89),Z1712,Z1712⟩,(R u48 Z2402 48),Z3445⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6800 u82 82),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1899,Z7817,Z1899,Z1899⟩,(R Z2679 u115 115),Z3699⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4352,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u57 Z1261 57),(R (R Z7155 u105 105) u122 122),(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u57 Z2086 57),(R u57 Z3003 57)⟩,⟨⟨(R Z481 u9 9),Z5236,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1547 96),(R (R Z7437 u89 89) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2280 112),Z3261⟩,⟨⟨Z656,(R Z6223 u122 122),Z656,Z656⟩,⟨Z1783,(R Z7710 u89 89),Z1783,Z1783⟩,(R u112 Z2434 112),Z3491⟩,⟨⟨Z1024,(R Z6845 u122 122),Z1024,Z1024⟩,Z1953,(R (R Z2756 u50 50) u53 53),Z3762⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4572,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1380,(R Z7242 u89 89),Z1380,Z1380⟩,Z2177,Z3075⟩,⟨⟨Z531,Z5405,Z531,Z531⟩,⟨(R u32 Z1582 32),(R Z7486 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2319,Z3327⟩,⟨⟨Z718,(R Z6541 u105 105),Z718,Z718⟩,⟨Z1824,(R (R Z7727 u89 89) u122 122),Z1824,Z1824⟩,(R u112 Z2477 112),Z3614⟩,⟨⟨(R u85 Z1125 85),(R Z6958 u82 82),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z1988,Z2795,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22947 ok22947)
