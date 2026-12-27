import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s19519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896161310237346398232) (lf 57349) (lf 57349)) (node (lf 97318524477583) (lf 115458653700116) (lf 97318524477583) (lf 97318524477583)) (lf 1098999269854716052) (lf 9445872513900345000124)) (node (node (lf 5033385995) (lf 7600959365160463040542) (lf 5033385995) (lf 5033385995)) (node (lf 3825541145) (lf 135256305745970) (lf 3825541145) (lf 3825541145)) (lf 1810525) (lf 3359007)) (node (node (lf 117108257235091) (lf 9298113886230101524552) (lf 117108257235091) (lf 117108257235091)) (lf 1548449) (lf 16040911047) (lf 3211639)) (node (node (lf 122608365592719) (lf 9127215112) (lf 122608365592719) (lf 122608365592719)) (lf 61028197556239) (lf 139104664576213) (lf 7526983234382605828120))) (node (node (node (lf 1543577607) (lf 7600770212876601507868) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 15838920726) (lf 11879702701) (lf 11879702701)) (lf 119311441649815) (lf 2105473)) (node (node (lf 918828891648401546) (lf 7379508369780556333096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1007667) (lf 1999084) (lf 1007667) (lf 1007667)) (lf 14832738461) (lf 3195187)) (node (node (lf 47832447000599) (lf 88520081686540) (lf 47832447000599) (lf 47832447000599)) (lf 118210990497927) (lf 15906726091) (lf 3383707)) (node (node (lf 12081004712) (lf 81373255860236) (lf 12081004712) (lf 12081004712)) (lf 8781650092566125297862) (lf 1684412239320891446) (lf 7822176175558769311768))) (node (node (node (lf 11208417415) (lf 7600959364060951412764) (lf 11208417415) (lf 11208417415)) (node (lf 16443187381) (lf 15972810778) (lf 16443187381) (lf 16443187381)) (lf 1777753) (lf 3326211)) (node (node (lf 7600770206283894702214) (lf 8855364989270316662824) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12685058205) (lf 17114587351) (lf 3211591)) (node (node (lf 84122774184073) (lf 141303753916442) (lf 84122774184073) (lf 84122774184073)) (lf 972891882211819656) (lf 69826572574767) (lf 7895891089861657165840)) (node (node (lf 100617059360903) (lf 15838838796) (lf 100617059360903) (lf 100617059360903)) (lf 14027448465) (lf 13872528070710259286072) (lf 9150368770466037219352))) (node (node (node (lf 110512261111943) (lf 6641584558137745408030) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107859607) (lf 1062964971921096742) (lf 101717107859607) (lf 101717107859607)) (lf 1794139) (lf 3490065)) (node (node (lf 7674638256168252850316) (lf 8855337970971087274030) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226783) (lf 1810649) (lf 3342675)) (node (node (lf 15944730714125) (lf 76974940848136) (lf 15944730714125) (lf 15944730714125)) (lf 12249052440094493458444) (lf 13577380161132323012656) (lf 7896107262643771342864)) (node (node (lf 385069) (lf 108861181181966) (lf 385069) (lf 385069)) (lf 8929188018558074372242) (lf 1144052860663513306) (lf 7600959361861928157208)))) (node (node (node (node (lf 1138823) (lf 8855401009271242670104) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 135249863294996) (lf 131403384938639) (lf 131403384938639)) (lf 52232641470535) (lf 69827243729007)) (node (node (lf 13624270987) (lf 8855337962174994251806) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 137452242026566) (lf 12416639129) (lf 12416639129)) (lf 8389369941) (lf 3260711)) (node (node (lf 99516339658901) (lf 8855392031758801862734) (lf 99516339658901) (lf 99516339658901)) (lf 1450145) (lf 15503777959) (lf 3408249)) (node (node (lf 999903581619609742) (lf 111059801817096) (lf 999903581619609742) (lf 999903581619609742)) (lf 114912858300559) (lf 136905641074869) (lf 8043492068447412797464))) (node (node (node (lf 2617368583) (lf 8855148809891132719132) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 137449020801046) (lf 11879686313) (lf 11879686313)) (lf 135804116164807) (lf 1056881)) (node (node (lf 25840603766799) (lf 7822239234749645635624) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548349) (lf 135255903092846) (lf 1548349) (lf 1548349)) (lf 6376087631) (lf 3391797)) (node (node (lf 10256777044239291965446) (lf 1125988426924900364) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8486430125394151096454) (lf 1126030764565946570) (lf 878288798956634136)) (node (node (lf 1474732) (lf 747674506507796492) (lf 1474732) (lf 1474732)) (lf 8781650092566125265038) (lf 140204444672183) (lf 9150341748868272947224))) (node (node (node (lf 1122313) (lf 8855337961075482624028) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925844) (lf 129756465610778) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 5973385241) (lf 3482023)) (node (node (lf 7600842271574514024582) (lf 9298113868637915480104) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 16980091037) (lf 17114587295) (lf 3195211)) (node (node (lf 101715094446217) (lf 1056818) (lf 101715094446217) (lf 101715094446217)) (lf 1486237360156401674) (lf 140203907735759) (lf 7379400270195359711248)) (node (node (lf 1035923583082487942) (lf 137448349712396) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16174948553) (lf 1153058410315055288) (lf 7379508360984463310872))) (node (node (node (lf 900803498022609030) (lf 7895963155152276619294) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 135801968320663) (lf 1933362) (lf 135801968320663) (lf 135801968320663)) (lf 67626072694859) (lf 3293463)) (node (node (lf 14161191059) (lf 7822320306140008218676) (lf 14161191059) (lf 14161191059)) (lf 516153) (lf 2105561) (lf 3375457)) (node (node (lf 121506572181645) (lf 5534689829625983565832) (lf 121506572181645) (lf 121506572181645)) (lf 130306960629963) (lf 9445818464107209818288) (lf 5829873772398985314328)) (node (node (lf 11879686285) (lf 130851414065166) (lf 11879686285) (lf 11879686285)) (lf 12544200349672429731860) (lf 2072701) (lf 8855337958876459368472)))) (node (node (node (node (lf 1597579) (lf 9372062965723380514840) (lf 1597579) (lf 1597579)) (node (lf 1071953480082833550) (lf 91269531746326) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 65426781003799) (lf 140204578889967)) (node (node (lf 42334217707533) (lf 8043708244528061857822) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622837) (lf 135253487173706) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 3244331)) (node (node (lf 810733705035423890) (lf 9298239994716249522262) (lf 810733705035423890) (lf 810733705035423890)) (lf 1728707) (lf 925737) (lf 3375485)) (node (node (lf 270365) (lf 16375676936) (lf 270365) (lf 270365)) (lf 113813078204559) (lf 1117027414004367540) (lf 9371657641756916432920))) (node (node (node (lf 4765048839) (lf 7379454319987958022172) (lf 4765048839) (lf 4765048839)) (node (lf 16174686377) (lf 409626) (lf 16174686377) (lf 16174686377)) (lf 122609976533143) (lf 2105585)) (node (node (lf 81604190059559036492267526) (lf 7527172394363048755240) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1024061) (lf 137455463252086) (lf 1024061) (lf 1024061)) (lf 8523604047) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 141297176690708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 5973286983) (lf 132507057627309) (lf 981891931620196380)) (node (node (lf 1324083581899038726) (lf 134149814042636) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 5436465169) (lf 140204310323383) (lf 6641611576436974796824))) (node (node (node (lf 40133852209157) (lf 8043735265026314502172) (lf 40133852209157) (lf 40133852209157)) (node (lf 65424767508503) (lf 1126030756914511898) (lf 65424767508503) (lf 65424767508503)) (lf 16711885015) (lf 3178761)) (node (node (lf 44531361898505) (lf 9298122875837170237480) (lf 44531361898505) (lf 44531361898505)) (lf 516127) (lf 1056861) (lf 3342667)) (node (node (lf 7969822190145161576584) (lf 1933441) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 113813212455051) (lf 131407411798191) (lf 6420223621556246741008)) (node (node (lf 2751782921) (lf 6124994650483552600078) (lf 2751782921) (lf 2751782921)) (lf 1728595) (lf 8389615707) (lf 7527091320773662916632))) (node (node (node (lf 1138699) (lf 8043555122140730982430) (lf 1138699) (lf 1138699)) (node (lf 1107986675685179542) (lf 16778215474) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 138003542139083) (lf 3522841)) (node (node (lf 29139004497941) (lf 7896107283534492270646) (lf 29139004497941) (lf 29139004497941)) (lf 96718788214909369626001440) (lf 1925351) (lf 3490145)) (node (node (lf 990895282853224596) (lf 6124994647185017716744) (lf 990895282853224596) (lf 990895282853224596)) (lf 130306960629901) (lf 16846332147) (lf 7822122132363240767512)) (node (node (lf 15906218125) (lf 1062964970310483982) (lf 15906218125) (lf 15906218125)) (lf 119311307530389) (lf 1711438235534327868) (lf 7600977376260437671960)))) (node (node (node (node (lf 1409359877) (lf 6641539521041959993372) (lf 1409359877) (lf 1409359877)) (node (lf 3288702993) (lf 1107967979624480790) (lf 3288702993) (lf 3288702993)) (lf 119311441748167) (lf 140204578824383)) (node (node (lf 112711552868493) (lf 9150566932148176764958) (lf 112711552868493) (lf 112711552868493)) (node (lf 499739) (lf 16376283218) (lf 499739) (lf 499739)) (lf 14832804045) (lf 3391789)) (node (node (lf 954862087519273109) (lf 9127862280) (lf 954862087519273109) (lf 954862087519273109)) (lf 1468220762355195910) (lf 7583899689) (lf 3473789)) (node (node (lf 1319069) (lf 78074720927756) (lf 1319069) (lf 1319069)) (lf 131406606491847) (lf 69827109511255) (lf 6715371531134182948888))) (node (node (node (lf 13355786375) (lf 9297915703657241051164) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 13288128538) (lf 1482805) (lf 1482805)) (lf 9076798002144061571222) (lf 3227907)) (node (node (lf 96217938911371) (lf 8043681228427855724584) (lf 96217938911371) (lf 96217938911371)) (lf 4094009373) (lf 14967070927) (lf 3473729)) (node (node (lf 7896026205551422750854) (lf 1125988427595989014) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 118761216090310) (lf 1080994218401956012) (lf 5756068777307456864272)) (node (node (lf 96218610196615) (lf 1071933684510507020) (lf 96218610196615) (lf 96218610196615)) (lf 7583965201) (lf 9372063017957968232630) (lf 7600842268271616311320))) (node (node (node (lf 79791760533807327459983364) (lf 9150566931048665137180) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 15839051814) (lf 34638307581975) (lf 34638307581975)) (lf 14564368537) (lf 3293455)) (node (node (lf 79724190736521) (lf 7600959373956556062766) (lf 79724190736521) (lf 79724190736521)) (lf 8523341871) (lf 1827037) (lf 3195219)) (node (node (lf 6107160603) (lf 945866983227408458) (lf 6107160603) (lf 6107160603)) (lf 8634004080183119200394) (lf 9372026984762366017710) (lf 9297915697060171284496)) (node (node (lf 97318121824393) (lf 9529671694) (lf 97318121824393) (lf 97318121824393)) (lf 185823505596499) (lf 140204578857179) (lf 8043600154838469885976))) (node (node (node (lf 1812062219) (lf 7379508364282998194206) (lf 1812062219) (lf 1812062219)) (node (lf 3825655833) (lf 1107994367903711282) (lf 3825655833) (lf 3825655833)) (lf 138003407855819) (lf 3391773)) (node (node (lf 10182981059645284720644) (lf 8855365006862502707272) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1564833) (lf 1925315) (lf 3285391)) (node (node (lf 34636696838159) (lf 129751499096072) (lf 34636696838159) (lf 34636696838159)) (lf 1062970472298815628) (lf 16846315731) (lf 6420178589958019465240)) (node (node (lf 7449468967) (lf 747678905359712276) (lf 7449468967) (lf 7449468967)) (lf 134704738771093) (lf 139105067180253) (lf 8855364980474223640600))))) (node (node (node (node (node (lf 90117) (lf 8855392002071987912728) (lf 90117) (lf 90117)) (node (lf 131403519221927) (lf 15838904340) (lf 131403519221927) (lf 131403519221927)) (lf 1761367) (lf 9445872513899808129212)) (node (node (lf 614411) (lf 7822320294045380313118) (lf 614411) (lf 614411)) (node (lf 8120639513) (lf 15839313990) (lf 8120639513) (lf 8120639513)) (lf 6241869909) (lf 3522847)) (node (node (lf 99516339626131) (lf 8855401035659521736776) (lf 99516339626131) (lf 99516339626131)) (lf 1515697) (lf 16040911015) (lf 3252619)) (node (node (lf 855771900802154638) (lf 891787497708077064) (lf 855771900802154638) (lf 855771900802154638)) (lf 61028197523471) (lf 139104664576181) (lf 7600770210677578252312))) (node (node (node (lf 2617319431) (lf 7822131141761518780444) (lf 2617319431) (lf 2617319431)) (node (lf 11879702697) (lf 130851950936086) (lf 11879702697) (lf 11879702697)) (lf 122609976631495) (lf 1056895)) (node (node (lf 918828892453707914) (lf 7600869298665473605672) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8254808091) (lf 16510713974) (lf 8254808091) (lf 8254808091)) (lf 16980353181) (lf 3277107)) (node (node (lf 47832447049751) (lf 141296639819788) (lf 47832447049751) (lf 47832447049751)) (lf 127008023109831) (lf 16846282987) (lf 3408255)) (node (node (lf 12081004712) (lf 1062930885315297292) (lf 12081004712) (lf 12081004712)) (lf 8191291231262545068174) (lf 1684415537855774774) (lf 7895963151853741735960))) (node (node (node (lf 13355901063) (lf 7822320292945868685340) (lf 13355901063) (lf 13355901063)) (node (lf 12685058197) (lf 1998874) (lf 12685058197) (lf 12685058197)) (lf 5973401685) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 9150512894450206359592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16980091061) (lf 14967038111) (lf 3227975)) (node (node (lf 101715094462613) (lf 1125991177113255974) (lf 101715094462613) (lf 101715094462613)) (lf 118761216090248) (lf 1648379043718479918) (lf 9297843639466133225488)) (node (node (lf 127005875364007) (lf 130851279847436) (lf 127005875364007) (lf 127005875364007)) (lf 14027432137) (lf 136905775554777) (lf 9297942723055982067736))) (node (node (node (lf 92919001391241) (lf 6715371534432717832222) (lf 92919001391241) (lf 92919001391241)) (node (lf 135802102669479) (lf 13288128562) (lf 135802102669479) (lf 135802102669479)) (lf 51133398278219) (lf 3277077)) (node (node (lf 7674638256168252850312) (lf 9150485876150976970798) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 17114325167) (lf 1810641) (lf 3391829)) (node (node (lf 85835946946058649289785356) (lf 5534662808028219293704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1495245659191222284) (lf 132507192107185) (lf 8855337954478412857360)) (node (node (lf 163830319906826) (lf 111060204470286) (lf 163830319906826) (lf 163830319906826)) (lf 8929206032956583854226) (lf 1144052860663447770) (lf 7822320290746845429784)))) (node (node (node (node (lf 1204359) (lf 9150548914451132366872) (lf 1204359) (lf 1204359)) (node (lf 131404458745999) (lf 137448886583316) (lf 131404458745999) (lf 131404458745999)) (lf 52232641470487) (lf 115457138711704186634616894)) (node (node (lf 111060205011083) (lf 9150485867354883948574) (lf 111060205011083) (lf 111060205011083)) (node (lf 16711622839) (lf 15839346762) (lf 16711622839) (lf 16711622839)) (lf 6241820701) (lf 3309863)) (node (node (lf 117108525703317) (lf 9298239990318203011150) (lf 117108525703317) (lf 117108525703317)) (lf 9445588753034933305504) (lf 1108016365720617126) (lf 3449251)) (node (node (lf 8191210140627843072142) (lf 115457848393736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912858267791) (lf 139104664330421) (lf 8855148807692109463576))) (node (node (node (lf 4764852231) (lf 9150296715071022415900) (lf 4764852231) (lf 4764852231)) (node (lf 11879686289) (lf 1108019658819026966) (lf 11879686289) (lf 11879686289)) (lf 118211661586583) (lf 2105599)) (node (node (lf 43432789811215) (lf 7896026211044618059816) (lf 43432789811215) (lf 43432789811215)) (node (lf 499765) (lf 137454926381166) (lf 499765) (lf 499765)) (lf 8523604059) (lf 3424565)) (node (node (lf 100615985504407) (lf 88520618360852) (lf 100615985504407) (lf 100615985504407)) (lf 8486466154191170060422) (lf 139104396091627) (lf 878294296514854936)) (node (node (lf 1368103) (lf 76969169600524) (lf 1368103) (lf 1368103)) (lf 8781650092016033906830) (lf 136905775308983) (lf 9297915701458217795608))) (node (node (node (lf 13745036271621) (lf 9298059818845317169180) (lf 13745036271621) (lf 13745036271621)) (node (lf 1499191) (lf 130857722298394) (lf 1499191) (lf 1499191)) (lf 8120901657) (lf 3514795)) (node (node (lf 1187857) (lf 8043744278822639026216) (lf 1187857) (lf 1187857)) (lf 1564735) (lf 778329) (lf 3244363)) (node (node (lf 6789122479188201341064) (lf 2105394) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1486237360290619402) (lf 140203907735727) (lf 8043483056850111528976)) (node (node (lf 1035927981128999046) (lf 134156257427468) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14027399313) (lf 1153058410180837560) (lf 7600869289869380583448))) (node (node (node (lf 900812294115631238) (lf 8043537107742221467678) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 855785096552431766) (lf 15972810802) (lf 855785096552431766) (lf 855785096552431766)) (lf 50033349713947) (lf 3326231)) (node (node (lf 14161207443) (lf 7896107282434980642868) (lf 14161207443) (lf 14161207443)) (lf 466993) (lf 1777825) (lf 3408225)) (node (node (lf 121508719730837) (lf 666607514997129224) (lf 121508719730837) (lf 121508719730837)) (lf 121509793849485) (lf 1153054011731607728) (lf 6198808653873847435288)) (node (node (lf 15906250925) (lf 16375726094) (lf 15906250925) (lf 15906250925)) (lf 1531274456545771540) (lf 1711438235534573628) (lf 9150485864056349065240)))) (node (node (node (node (lf 1597587) (lf 6198817663272125448220) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410574) (lf 10066739222) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 52232641372183) (lf 140204578889951)) (node (node (lf 95117487743115) (lf 8043735266125826129950) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416524441) (lf 137452510462026) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 3260715)) (node (node (lf 954848893111279762) (lf 88520216551438) (lf 954848893111279762) (lf 954848893111279762)) (lf 1630279) (lf 991305) (lf 3391869)) (node (node (lf 270361) (lf 135249057988616) (lf 270361) (lf 270361)) (lf 131406606491851) (lf 1135041812513849524) (lf 6346436649659320827928))) (node (node (node (lf 9597689991) (lf 7600815248872875294748) (lf 9597689991) (lf 9597689991)) (node (lf 16174686353) (lf 108856349179930) (lf 16174686353) (lf 16174686353)) (lf 135804116066455) (lf 3162371)) (node (node (lf 81605370723237347941498886) (lf 7600959370658021179432) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074925) (lf 1108015264799047762) (lf 4094074925) (lf 4094074925)) (lf 6375989279) (lf 3375425)) (node (node (lf 7896026205551489900690) (lf 17248190484) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4899528713) (lf 139104127393965) (lf 981891931754414110)) (node (node (lf 1324087979945549830) (lf 747674507313201164) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 5436448841) (lf 140204310192311) (lf 6715398552731947221016))) (node (node (node (lf 22541666230281) (lf 8855392004271011168284) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239992635415) (lf 135256305745946) (lf 30239992635415) (lf 30239992635415)) (lf 14564384921) (lf 3211529)) (node (node (lf 82209907429036952849072140) (lf 9298239969427482083368) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1040447) (lf 1056857) (lf 3391821)) (node (node (lf 7969822190145161560200) (lf 1999009) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 120410416439435) (lf 140203773452495) (lf 7379454313390888255504)) (node (node (lf 11879653543) (lf 675618012786769934) (lf 11879653543) (lf 11879653543)) (lf 50033618231379) (lf 8523833435) (lf 7600878297068635340824))) (node (node (node (lf 1006739467) (lf 6715398556030482104350) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220062870) (lf 909835981346619442) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122610245066955) (lf 3195163)) (node (node (lf 46731190542357) (lf 8043681236124437119030) (lf 46731190542357) (lf 46731190542357)) (lf 1564861) (lf 1990887) (lf 3514795)) (node (node (lf 990895282853224588) (lf 82472499068936) (lf 990895282853224588) (lf 990895282853224588)) (lf 1062970472298815690) (lf 16443662547) (lf 8043483061248158040088)) (node (node (lf 1062952877965025420) (lf 82473304375316) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 134705007206611) (lf 139105067245805) (lf 7822347312344609701912)))) (node (node (node (node (lf 1409392645) (lf 6715326497336932417564) (lf 1409392645) (lf 1409392645)) (node (lf 3288670225) (lf 108861718052886) (lf 3288670225) (lf 3288670225)) (lf 135804250415315) (lf 9445881521099733975230)) (node (node (lf 112711552966797) (lf 9298140884738121613342) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254890011) (lf 135254024044626) (lf 8254890011) (lf 8254890011)) (lf 16980353237) (lf 3440941)) (node (node (lf 1237015) (lf 666609719321985036) (lf 1237015) (lf 1237015)) (lf 1468220762757849094) (lf 8120770601) (lf 3506557)) (node (node (lf 1319065) (lf 7453124193896525578252) (lf 1319065) (lf 1319065)) (lf 122609439662223) (lf 69827109511223) (lf 7379454317788934766616))) (node (node (node (lf 10134610055) (lf 8043555121041219354652) (lf 10134610055) (lf 10134610055)) (node (lf 11363464596172608782356) (lf 13556596762) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 9076770979996205891734) (lf 3260675)) (node (node (lf 113810124955787) (lf 8855337967672552390696) (lf 113810124955787) (lf 113810124955787)) (lf 8389107757) (lf 17114587355) (lf 3506497)) (node (node (lf 1253401) (lf 1318938) (lf 1253401) (lf 1253401)) (lf 972891882211819656) (lf 1135037413930401964) (lf 5829855753602429288464)) (node (node (lf 127005338443943) (lf 108861046964236) (lf 127005338443943) (lf 127005338443943)) (lf 14027448525) (lf 9150697582724241866934) (lf 7822203197156533583896))) (node (node (node (lf 79791760605864921497911300) (lf 9298140883638609985564) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161687) (lf 130853024677926) (lf 65425170161687) (lf 65425170161687)) (lf 16711885001) (lf 3326223)) (node (node (lf 97316511015053) (lf 7822320302841473335342) (lf 97316511015053) (lf 97316511015053)) (lf 12819292335) (lf 1827033) (lf 3227987)) (node (node (lf 6107127819) (lf 137454792482938) (lf 6107127819) (lf 6107127819)) (lf 8634058123378647646346) (lf 8855513644349823500462) (lf 7379481334988652527632)) (node (node (lf 11879653513) (lf 91268994875406) (lf 11879653513) (lf 11879653513)) (lf 120410953392339) (lf 140204578791643) (lf 9150404799263056248856))) (node (node (node (lf 122891) (lf 8043591150937750011934) (lf 122891) (lf 122891)) (node (lf 8120639543) (lf 1126008766681628722) (lf 8120639543) (lf 8120639543)) (lf 999920078253867210) (lf 3440925)) (node (node (lf 10182981059645553156100) (lf 7896161336625625464904) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 2105535) (lf 1990851) (lf 3309935)) (node (node (lf 52228882882575) (lf 1125974681820807176) (lf 52228882882575) (lf 52228882882575)) (lf 1695823) (lf 1126035163149394130) (lf 6641539518842936737816)) (node (node (lf 4228243471) (lf 91269397528596) (lf 4228243471) (lf 4228243471)) (lf 134705007206549) (lf 139105067180221) (lf 9150512885654113337368))))) (node (node (node (node (node (lf 90119) (lf 9298113859841822457880) (lf 90119) (lf 90119)) (node (lf 105015105872015) (lf 130851816718356) (lf 105015105872015) (lf 105015105872015)) (lf 48934106587159) (lf 9445872510601273245884)) (node (node (lf 9597722763) (lf 7896107270340352737310) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 16376184902) (lf 12416639157) (lf 12416639157)) (lf 8389369947) (lf 3211559)) (node (node (lf 117108525670547) (lf 9150548940839411433544) (lf 117108525670547) (lf 117108525670547)) (lf 1515681) (lf 16577781959) (lf 3277175)) (node (node (lf 999887088878010510) (lf 1071931485487251464) (lf 999887088878010510) (lf 999887088878010510)) (lf 114912858300615) (lf 139104933028053) (lf 7822131139562495524888))) (node (node (node (lf 4764803079) (lf 7895918118056491204636) (lf 4764803079) (lf 4764803079)) (node (lf 11879702673) (lf 16375791638) (lf 11879702673) (lf 11879702673)) (lf 135804653068499) (lf 1056893)) (node (node (lf 918828892453732493) (lf 7379517376979811090472) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1007643) (lf 16779149434) (lf 1007643) (lf 1007643)) (lf 1826911) (lf 3309875)) (node (node (lf 10256632915856673923078) (lf 10805673996) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 8486466157489772093634) (lf 16040943819) (lf 3506559)) (node (node (lf 1409192) (lf 9224038646573628030988) (lf 1409192) (lf 1409192)) (lf 8781587041621250719886) (lf 140204444672231) (lf 8043537104443686584344))) (node (node (node (lf 13356032135) (lf 7896107269240841109532) (lf 13356032135) (lf 13356032135)) (node (lf 16443220149) (lf 16509747226) (lf 16443220149) (lf 16443220149)) (lf 5973401625) (lf 3416479)) (node (node (lf 7600842271574581174410) (lf 9298086847040151207976) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12684992669) (lf 17114587343) (lf 3293511)) (node (node (lf 119307280507029) (lf 409633) (lf 119307280507029) (lf 119307280507029)) (lf 1663051) (lf 1648386740299874350) (lf 5829873768000938803216)) (node (node (lf 819750800968704134) (lf 16375709708) (lf 819750800968704134) (lf 819750800968704134)) (lf 16174948557) (lf 1153058410315284664) (lf 9371729699350954491928))) (node (node (node (lf 110512261243017) (lf 7379454321087469649950) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642742935) (lf 13556596786) (lf 105015642742935) (lf 105015642742935)) (lf 52232909905947) (lf 3211543)) (node (node (lf 7674638256168252833928) (lf 9298239972726016966702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 17114325151) (lf 1810593) (lf 3424597)) (node (node (lf 85837127537679366701088780) (lf 6124958618387998687240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 130306155323595) (lf 132507191877809) (lf 8855391997673941401616)) (node (node (lf 1417261) (lf 115458251046926) (lf 1417261) (lf 1417261)) (lf 8929206034056095482002) (lf 1135045111048913114) (lf 7896107267041817853976)))) (node (node (node (node (lf 1597575) (lf 9371909843336049639448) (lf 1597575) (lf 1597575)) (node (lf 855780697969049742) (lf 1062964970713137172) (lf 855780697969049742) (lf 855780697969049742)) (lf 65426781003847) (lf 115457138711704186097745982)) (node (node (lf 1155085) (lf 9298059819944828796958) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 130855440597066) (lf 12416622761) (lf 12416622761)) (lf 8389369933) (lf 3326247)) (node (node (lf 117110136316053) (lf 8855401042256591503444) (lf 117110136316053) (lf 117110136316053)) (lf 1630403) (lf 991345) (lf 3187075)) (node (node (lf 1318945) (lf 15838806024) (lf 1318945) (lf 1318945)) (lf 122609439695047) (lf 1135043461982863572) (lf 9150296712871999160344))) (node (node (node (lf 2617434119) (lf 9297870667660967264284) (lf 2617434119) (lf 2617434119)) (node (lf 16174686381) (lf 11140382746) (lf 16174686381) (lf 16174686381)) (lf 135804116164759) (lf 2105597)) (node (node (lf 43433863553039) (lf 8043600163634562908200) (lf 43433863553039) (lf 43433863553039)) (node (lf 499757) (lf 16510779510) (lf 499757) (lf 499757)) (lf 6376054863) (lf 3359031)) (node (node (lf 118209782161559) (lf 141297176494100) (lf 118209782161559) (lf 118209782161559)) (lf 8486466157489704943750) (lf 139104396091597) (lf 878297595049787416)) (node (node (lf 10846928735012546469894) (lf 9395453964) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 5436465225) (lf 140204310421719) (lf 9371702677753190219800))) (node (node (node (lf 22541129293829) (lf 8043699236229295472668) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339772796951) (lf 16376496154) (lf 31339772796951) (lf 31339772796951)) (lf 14564384981) (lf 3547567)) (node (node (lf 9346855575561) (lf 8855401018067335692328) (lf 9346855575561) (lf 9346855575561)) (lf 516151) (lf 778321) (lf 3260747)) (node (node (lf 7969714099905612644488) (lf 135248588226610) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 120410416455883) (lf 132507191861423) (lf 7379409277394614468624)) (node (node (lf 1035927981531652230) (lf 81373390077966) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16174948497) (lf 2056315) (lf 7896017195049270280216))) (node (node (node (lf 900812294652502150) (lf 9150341752166807830558) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1107989974287311014) (lf 1998898) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 121510733439179) (lf 3424537)) (node (node (lf 115458788458643) (lf 8043681235024925491252) (lf 115458788458643) (lf 115458788458643)) (lf 1056825) (lf 1712289) (lf 3440993)) (node (node (lf 846764701413179532) (lf 81372987424776) (lf 846764701413179532) (lf 846764701413179532)) (lf 130305886871693) (lf 1153054011597390000) (lf 6420169582758764707864)) (node (node (lf 12684992653) (lf 135249460641806) (lf 12684992653) (lf 12684992653)) (lf 1531274456747122708) (lf 14020102025499227422780) (lf 9298059816646293913624)))) (node (node (node (node (lf 106662426919046) (lf 6346391615862070296604) (lf 106662426919046) (lf 106662426919046)) (node (lf 1071961176664227982) (lf 891795194289471510) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 65427317907479) (lf 140204578889919)) (node (node (lf 95118293049483) (lf 8043744273325080887326) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622825) (lf 15839412306) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 3309867)) (node (node (lf 954862087250813074) (lf 88520619204628) (lf 954862087250813074) (lf 954862087250813074)) (lf 1468220762757857351) (lf 8121098313) (lf 3416479)) (node (node (lf 270353) (lf 137448081276936) (lf 270353) (lf 270353)) (lf 122609439694991) (lf 1135043461982617780) (lf 6420223625954293252120))) (node (node (node (lf 10134560903) (lf 7822176177757792567324) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 111055640870938) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571270) (lf 3195139)) (node (node (lf 81605370723245044522893318) (lf 7822320299542938452008) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 4094074909) (lf 8523603999) (lf 3408193)) (node (node (lf 7896026202252887867526) (lf 1125988427461771284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 114912455614601) (lf 1135039063399416012) (lf 900827139132686376)) (node (node (lf 1324087980348203014) (lf 91268860657676) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 5436448785) (lf 9372063017957968363734) (lf 7379481339386699038744))) (node (node (node (lf 40133852274697) (lf 8855401011470265925660) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 11140481062) (lf 65424633258023) (lf 65424633258023)) (lf 14564368585) (lf 3211535)) (node (node (lf 82209907429036952849072136) (lf 7379508373079091216430) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8523341879) (lf 729121) (lf 3457357)) (node (node (lf 2080612379) (lf 16778535034) (lf 2080612379) (lf 2080612379)) (lf 8634058124478226456770) (lf 140203773255855) (lf 7600815242275805528080)) (node (node (lf 12416524455) (lf 82472901722126) (lf 12416524455) (lf 12416524455)) (lf 185823237144659) (lf 140204713140459) (lf 7822239225953552613400))) (node (node (node (lf 1812045835) (lf 7379481342685233922078) (lf 1812045835) (lf 1812045835)) (node (lf 1515577) (lf 129755660206130) (lf 1515577) (lf 1515577)) (lf 138003676356819) (lf 3277083)) (node (node (lf 46732801155093) (lf 9150485880549023481910) (lf 46732801155093) (lf 46732801155093)) (lf 1564857) (lf 1892547) (lf 3211631)) (node (node (lf 1302559) (lf 74770146344968) (lf 1302559) (lf 1302559)) (lf 990906280989769868) (lf 16846348531) (lf 6198817661073102192664)) (node (node (lf 1433647) (lf 747678904554307604) (lf 1433647) (lf 1433647)) (lf 121510330785941) (lf 139105067245789) (lf 7896134288639582126104)))) (node (node (node (node (lf 1105927) (lf 7379409283991684235292) (lf 1105927) (lf 1105927)) (node (lf 7583703081) (lf 111060741341206) (lf 7583703081) (lf 7583703081)) (lf 119311441748119) (lf 9445881521099197104318)) (node (node (lf 774704907479523466) (lf 9371927861033094037534) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 516147) (lf 137453047332946) (lf 516147) (lf 516147)) (lf 14832803997) (lf 3457325)) (node (node (lf 30238650343447) (lf 88520081489932) (lf 30238650343447) (lf 30238650343447)) (lf 118211393167559) (lf 16040960235) (lf 3539325)) (node (node (lf 1319057) (lf 666609712409772044) (lf 1319057) (lf 1319057)) (lf 131405532684431) (lf 66528440148023) (lf 7527028270378879615000))) (node (node (node (lf 11208351879) (lf 8043591149838238384156) (lf 11208351879) (lf 11208351879)) (node (lf 1387141674337476628) (lf 14093533210) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 9076798002144061472918) (lf 3293443)) (node (node (lf 113811198828687) (lf 9150485872852442087464) (lf 113811198828687) (lf 113811198828687)) (lf 8389107741) (lf 14967070879) (lf 3522881)) (node (node (lf 13745439023113) (lf 1056794) (lf 13745439023113) (lf 13745439023113)) (lf 114362699792520) (lf 1957999) (lf 7379382255796850196496)) (node (node (lf 100616656707719) (lf 111060070252556) (lf 100616656707719) (lf 100616656707719)) (lf 14027448521) (lf 9372063017957162926262) (lf 7895990173451506008088))) (node (node (node (lf 79791760605869319544422404) (lf 9371927859933582409756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65424633159703) (lf 16375922726) (lf 65424633159703) (lf 65424633159703)) (lf 14564270233) (lf 3440913)) (node (node (lf 114908697043081) (lf 7896107279136445759534) (lf 114908697043081) (lf 114908697043081)) (lf 12819292319) (lf 1827025) (lf 3277139)) (node (node (lf 10404368998033204142090) (lf 5534653800828964536328) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 8634058124478159274122) (lf 9372022478413690945710) (lf 7600959357463881646096)) (node (node (lf 12416524425) (lf 9529868302) (lf 12416524425) (lf 12416524425)) (lf 8929206034056162730178) (lf 9372081034555501134042) (lf 9371765728147973521432))) (node (node (node (lf 5033287691) (lf 8043600158137004769310) (lf 5033287691) (lf 5033287691)) (node (lf 3825639449) (lf 135255768875058) (lf 3825639449) (lf 3825639449)) (lf 1126021967399051474) (lf 3473693)) (node (node (lf 86321931657363) (lf 8855392028460266979400) (lf 86321931657363) (lf 86321931657363)) (lf 1548473) (lf 133056612319426) (lf 3342703)) (node (node (lf 86441664369572614550798358) (lf 747672308289945608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 61028197556295) (lf 139104933028083) (lf 6715326495137909162008)) (node (node (lf 7449468943) (lf 9932521492) (lf 7449468943) (lf 7449468943)) (lf 1098999269854716114) (lf 139104664527069) (lf 9298086838244058185752))))) (node (node (node (node (node (lf 141837671120900) (lf 8043744270026546003992) (lf 141837671120900) (lf 141837671120900)) (node (lf 131404458746023) (lf 16375775252) (lf 131404458746023) (lf 131404458746023)) (lf 48934106488855) (lf 2089087)) (node (node (lf 13624254603) (lf 8043681222930297585694) (lf 13624254603) (lf 13624254603)) (node (lf 12416639145) (lf 135253218738246) (lf 12416639145) (lf 12416639145)) (lf 6241820749) (lf 3227943)) (node (node (lf 117110136283283) (lf 9298239987019668127816) (lf 117110136283283) (lf 117110136283283)) (lf 2105529) (lf 16577781927) (lf 3309943)) (node (node (lf 999903581619609750) (lf 108860778528776) (lf 999903581619609750) (lf 999903581619609750)) (lf 131405666967755) (lf 139104933028021) (lf 7895918115857467949080))) (node (node (node (lf 1543626759) (lf 8043492070646436053020) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 135249997512726) (lf 16174686383) (lf 16174686383)) (lf 122609976631447) (lf 1056889)) (node (node (lf 1171471) (lf 7600878305864728363048) (lf 1171471) (lf 1171471)) (node (lf 11585104751533025017882) (lf 16376512622) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 6376087639) (lf 3326259)) (node (node (lf 10256777044238889312262) (lf 17248124940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 7896134315035445444742) (lf 16846250187) (lf 3539327)) (node (node (lf 1474728) (lf 82472767504396) (lf 1474728) (lf 1474728)) (lf 8781650092566125297806) (lf 140204444672215) (lf 8855193843688383250456))) (node (node (node (lf 7305658333200028598407) (lf 8043681221830785957916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443154581) (lf 16778215450) (lf 16443154581) (lf 16443154581)) (lf 8120901717) (lf 3449251)) (node (node (lf 7600842271574581174406) (lf 7896161319033439420456) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 16980091053) (lf 14966972575) (lf 3342663)) (node (node (lf 119307280507017) (lf 1318962) (lf 119307280507017) (lf 119307280507017)) (lf 1486230763086635018) (lf 140203907735783) (lf 6198808649475800924176)) (node (node (lf 1035927981531660455) (lf 135249326424076) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14027432081) (lf 9445854497302812229816) (lf 6715425574329711493144))) (node (node (node (lf 756688309946753158) (lf 7822176178857304195102) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 135802505322663) (lf 14093533234) (lf 135802505322663) (lf 135802505322663)) (lf 52232909840411) (lf 3277079)) (node (node (lf 10134659219) (lf 7379517383576880857140) (lf 10134659219) (lf 10134659219)) (lf 1144019320927797406) (lf 1777873) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 78074452492296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 114912724082829) (lf 1153054011731837136) (lf 9298239956233342550032)) (node (node (lf 1351112876781576204) (lf 15838855182) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 1744981) (lf 1144052310303654106) (lf 8043681219631762702360)))) (node (node (node (node (lf 1204363) (lf 9298239960631389061144) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410598) (lf 10066542614) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 47834326425623) (lf 115457138711701987074490430)) (node (node (lf 42333143965709) (lf 8043699237328807100446) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 16376217674) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 3195179)) (node (node (lf 117110136348821) (lf 9298239993616737894484) (lf 117110136348821) (lf 117110136348821)) (lf 1663171) (lf 925769) (lf 3219847)) (node (node (lf 270367) (lf 130851011411976) (lf 270367) (lf 270367)) (lf 131405532717255) (lf 1135043461982863540) (lf 9297870665461944008728))) (node (node (node (lf 4764917767) (lf 9371657643955939688476) (lf 4764917767) (lf 4764917767)) (node (lf 11879653521) (lf 1125991174495322138) (lf 11879653521) (lf 11879653521)) (lf 135804653068487) (lf 2105593)) (node (node (lf 43433863667727) (lf 9150404808059149271080) (lf 43433863667727) (lf 43433863667727)) (node (lf 499741) (lf 16779214970) (lf 499741) (lf 499741)) (lf 8523604055) (lf 3359035)) (node (node (lf 6715326495144419672198) (lf 88520618557460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1646665) (lf 139104396091565) (lf 878288799225069596)) (node (node (lf 1324087980348211239) (lf 909804095509053452) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 7583965263) (lf 140204310323415) (lf 7379472332187444281368))) (node (node (node (lf 40133315338245) (lf 8855364982673246896156) (lf 40133315338245) (lf 40133315338245)) (node (lf 31339772698647) (lf 137454792163354) (lf 31339772698647) (lf 31339772698647)) (lf 14564384969) (lf 3383707)) (node (node (lf 26939175854089) (lf 9150548923247225389096) (lf 26939175854089) (lf 26939175854089)) (lf 516143) (lf 761945) (lf 3293515)) (node (node (lf 7969822190145161576596) (lf 1933345) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 129206509478091) (lf 140203773485263) (lf 8043492064049366286352)) (node (node (lf 1384489) (lf 675618011176157198) (lf 1384489) (lf 1384489)) (lf 8855378520966094717072) (lf 8523849851) (lf 7379517368183718068248))) (node (node (node (lf 900812294652559497) (lf 7379472335485979164702) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1107989974287310998) (lf 16509747250) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 138003542139091) (lf 3490073)) (node (node (lf 1220629) (lf 7822320307239519846454) (lf 1220629) (lf 1220629)) (lf 1056817) (lf 9445732885817342951584) (lf 3473761)) (node (node (lf 990879889489035404) (lf 675614712641273864) (lf 990879889489035404) (lf 990879889489035404)) (lf 130306155323533) (lf 16577896691) (lf 7379400274593406222360)) (node (node (lf 15906349229) (lf 137448483930126) (lf 15906349229) (lf 15906349229)) (lf 134704738771155) (lf 14020102025499227422780) (lf 9371846792941266337816)))) (node (node (node (node (lf 872488965) (lf 6420178592157042720796) (lf 872488965) (lf 872488965)) (node (lf 3288719377) (lf 134150485327894) (lf 3288719377) (lf 3288719377)) (lf 65426780905495) (lf 140204578824415)) (node (node (lf 112710479093899) (lf 8855419026968287068190) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622809) (lf 130855977467986) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 3326251)) (node (node (lf 954862087519248530) (lf 9127075848) (lf 954862087519248530) (lf 954862087519248530)) (lf 1468216364308684806) (lf 8121098281) (lf 3441021)) (node (node (lf 1319071) (lf 1062964969907830792) (lf 1319071) (lf 1319071)) (lf 131405532717199) (lf 2023543) (lf 6641584554839210524696))) (node (node (node (lf 11208302727) (lf 7895963154052764991516) (lf 11208302727) (lf 11208302727)) (node (lf 168228903354419) (lf 135247849472026) (lf 168228903354419) (lf 168228903354419)) (lf 8191327264458147414166) (lf 3219847)) (node (node (lf 113809185431687) (lf 7896107275837910876200) (lf 113809185431687) (lf 113809185431687)) (lf 8389107765) (lf 14967070935) (lf 3440961)) (node (node (lf 7896026205551489900678) (lf 129753177833494) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 119310502125705) (lf 1135039063399415980) (lf 900827139535339566)) (node (node (lf 100617059377319) (lf 9395650572) (lf 100617059377319) (lf 100617059377319)) (lf 5436416017) (lf 9372063017957968363702) (lf 7527055291976643887128))) (node (node (node (lf 40134926082057) (lf 8855419025868775440412) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258007) (lf 111061815083046) (lf 65424633258007) (lf 65424633258007)) (lf 16711885013) (lf 3244303)) (node (node (lf 82209907429036952849055752) (lf 7527172397661583638574) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243487) (lf 106390194915959185433296928) (lf 3490125)) (node (node (lf 6107144219) (lf 1126008769299300422) (lf 6107144219) (lf 6107144219)) (lf 8043708269824413548682) (lf 9372026984762366017742) (lf 7895963147455695224848)) (node (node (lf 11342766217) (lf 78068681228302) (lf 11342766217) (lf 11342766217)) (lf 185823505580115) (lf 139105067163867) (lf 7896026202248525037592))) (node (node (node (lf 106507) (lf 8043564129339985739806) (lf 106507) (lf 106507)) (node (lf 3825655861) (lf 134153706717234) (lf 3825655861) (lf 3825655861)) (lf 138003676356811) (lf 3375389)) (node (node (lf 10182836931263069331460) (lf 7822347338732888768584) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1564849) (lf 1990891) (lf 3244399)) (node (node (lf 17044242358287) (lf 9127018504) (lf 17044242358287) (lf 17044242358287)) (lf 8707854109071898132620) (lf 16577880275) (lf 6346391613663047041048)) (node (node (lf 3154436111) (lf 9932324884) (lf 3154436111) (lf 3154436111)) (lf 134704470319253) (lf 139105067245757) (lf 8043708241229526974488)))) (node (node (node (node (lf 1006706695) (lf 7526983236581629083676) (lf 1006706695) (lf 1006706695)) (node (lf 7583703057) (lf 115458787917846) (lf 7583703057) (lf 7583703057)) (lf 135804250415303) (lf 9445881518900173848766)) (node (node (lf 918820095555379338) (lf 7379481348182792060968) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 417819) (lf 15973843054) (lf 417819) (lf 417819)) (lf 16980353229) (lf 3506477)) (node (node (lf 47830836387863) (lf 141296639623180) (lf 47830836387863) (lf 47830836387863)) (lf 113812943986823) (lf 16846266603) (lf 3359103)) (node (node (lf 12148121769) (lf 666609714020384780) (lf 12148121769) (lf 12148121769)) (lf 131406606491791) (lf 69826975031351) (lf 7600815246673852039192))) (node (node (node (lf 13355835527) (lf 8043600157037493141532) (lf 13355835527) (lf 13355835527)) (node (lf 12416622741) (lf 1933338) (lf 12416622741) (lf 12416622741)) (lf 9076798001593970114710) (lf 3318163)) (node (node (lf 6420178585566483398790) (lf 9298059825442386935848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685058221) (lf 14967038159) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 2105370) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 118760746303624) (lf 69826572574799) (lf 7600743184681767469072)) (node (node (lf 127005875314855) (lf 115458116829196) (lf 127005875314855) (lf 127005875314855)) (lf 16174948559) (lf 9372058511608756486326) (lf 8043564126041450856472))) (node (node (node (lf 92918464454791) (lf 9298239962830412316700) (lf 92918464454791) (lf 92918464454791)) (node (lf 93696104730989123407855638) (lf 135251071254566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16711884953) (lf 3457297)) (node (node (lf 7674566190327676371080) (lf 8043681231726390607918) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 17114325175) (lf 1826977) (lf 3293523)) (node (node (lf 1286173) (lf 630578717978099720) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 1974385) (lf 7822320286348798918672)) (node (node (lf 828759099802173576) (lf 1125977980355887118) (lf 828759099802173576) (lf 828759099802173576)) (lf 8043744303020015894674) (lf 1144052860663513322) (lf 7527172385566955733016))) (node (node (node (lf 221195) (lf 7527172388865490616350) (lf 221195) (lf 221195)) (node (lf 8120639541) (lf 1108016358136594482) (lf 8120639541) (lf 8120639541)) (lf 1126021967399051466) (lf 3490077)) (node (node (lf 99516071190675) (lf 9150539933640156676168) (lf 99516071190675) (lf 99516071190675)) (lf 1548465) (lf 16577847527) (lf 3457393)) (node (node (lf 86441664369572614550765582) (lf 91268592222216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 43435743043599) (lf 136905641320629) (lf 7379409281792660979736)) (node (node (lf 61026049777679) (lf 111060607123476) (lf 61026049777679) (lf 61026049777679)) (lf 990910679573217428) (lf 9445872513900345131196) (lf 9371873814539030609944))))))
set_option maxRecDepth 524288 in
private def p19519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa432286b505a60bc2445c70f0cc92216310862b0c5a18bc3c8878f0f1a0b6434cc2b704fe1aaa0c1c0490032065406880cf009a012c0278177020207ec08d80a7032e060c0c282e109b61374263869910ff1ed405687e090f3166c2cf880a8d3301241a14235855609dc11a823b85e21a6411d47c58f8a02b43ff486f8f6602b43e942b38f6202b43e541fb8236029c0cd814b15fe110426d84e109d2116422e845f08a6061443288851106222c40e8627021221e413f81fb082a121c244887f111a0b2418581730596026c43782b30d5708f417886998d521c5435a44158c4e0fb437186450dd61c2426b84150b8107ee114822310de2c24159823d0d52191435a81fb05e119ee22d85c8880b01145834101854a04020d6c6ab013d059e2708342820306b40bb811b0096013405380170d32040417a8b2b020e1dd40ea89b4820f0a3c58e41018d3206b40bb811b009e012c02680cf01a2065400c801700922c4c202816702021dd433d87770352268415c810716761e1233dc19f02ee046c080877f0cf6004c0af80e9023211544e489b512360cfc1a1850909c6248627e857107f9246e17b82f30a3e07ca33fc3c90ad9059e024801700320654068804d0096013c0d6869902362c4c20282f302ee059c3bf89210eee06a415c8923134a246c12489270f0a122c33f49279652162c4d189258a3e14ea491c1a9048e2712490c04b0092046c5898177009a005c00c819501a2013c34c81ad080a059c3ba819f0092012c08d8b1302ee005c00c819501a201340278699035a10140b3815f1261059e17c815f0236052c57f844108b2117422f8453022e219444288831116122c313819f10de0ae40b3440582ee046c20281010eea2484080819f0ef60ad449182c716361e3a491c92704522494185410183360402202c15f080a1dd44fc8921835219ec121892313662c0414f892093670a7c4d94923853e248a596c51f0a7127e60cf8931822219ee14f899e880b057c08d8aff165a110422c845d08be114c43788851106222c15c848b0c4e059e0b386790cf6191432386eb0dca10141f4469982ee046c027804b009a033c0ca80a70032005c024869913f2032c0af800f013e02740ca8b1312620be408087750efe2cdc07683d1033e1dec15a8b290f0a122c0b3867b0c8e1b941f54b3782be2cda080c14b15fe040407f845d056a21e259cc19b15fe13a4185493182be0abc08087750efe24c459bc19f0d570f0c08c8455068504060cd814b15fe03fc080845d08be21e4441888b04fe122c0b3823d0cf61c2c3554b338aea13f2596c19b1666052a589c0a7032e2cb40c1469982ee046c025804d019e06540538019002e1a644fcc27505ea2cac1578b390eea0a34143877b166e1df234cc1ad02be05dc08d804f0096013406781950196029c00c8017009227e417c8699165a1dd43bf8b4116252cf62ec847e965b055c596469982be052c57f84db08b211740c2811710ca220c245819f10de0ae434c49f982be046c5958b3d0eea1dfc5a089f9126308a40f689309683044c0888b3f88aa2c9e0cf8b2701492cf60af819b02962bfc599845908ba21bc44182b91677122c34c4b39855e09d41478293051221844318b37846a0b34577caef04752cd628484fc9667066c57f84e908b2117408b886516630afc114830a8cff059c33d867f0c8e192c372871b07da17b4223878f0b0e1e324fccb2f16560abc4fc87770eea074c49881a905861e3c2478698965f066c0a54b2d85f2029c0c282e109b612f42638aff0f7e02b43fb4b2b832e060a594c455164f0f0c1a14b258a3e13f2591c4f10bcd27e614f89f892630a7c497893106152c8633f82f10c961aea58fc4bd08f52c7614981a69637189424781670cfe192c38d85ee9633127c3024b178f56054445f4b158c321562589c29f13f92c4614f8a54961f00644ff4b0d861a011400a423f847e2c2e0ea81a6960704445818116961321d40a88778960f14240e64b0585c6177a349c6f90d252c0e22c8afe9603074c1854151833611740a84aff8336054232ac6550e1e1b2236dc4f50a0e141402380148d971b2c36d4afd95721b2257dc50109f92be605a8af78d0e102e3818656880b102c20284d695eb13fc27e4af38c2213fc2df4325861a0c92307c6230c1d06b60d6804d03ee000c0008af189a2078a0d6c0cf032a006400b82b9035a1a660b3867d0c921a740f344d195a21a3a127c247035106b60bb804b009a07dc0d6824f04b20ae400b8195019e134417886b50c8a1a640f34aef8d521aac32286470d6a19ec17884d102cd06b600081ad024a1b1634486678df2199a34bc6e70d89190e321869695db1a5431fc0070c7b18fc31e468d8d1a0c6c32186c695d71c3c32a4ae98856010c09c4ae7881a2b9618d83d90d821c3c36c46cb8e061b2a36fc6e70dbd2b8e37c86dc95c300c40d94adf83f2078a56ec02903fe06d256dc70f0d4103ee0b0801b01f51a16350870f005a1a140d94ad98df21a8a56bc0070d962b56381863895a70364019808501852b4655c81b0959f021456546cf8dce1b3a566c08106952b2e01f801495930d2c18d8ac10d912b1e01d8014958b021401980149587021400a4ac18e1e1b02348c7030d212afe21583e4957b06d455dc68f15731c3c3424ab786fa0c6a55ac0310369) (ReplayFast.packedGroup 6 0x12c00c8017009208d44fb811b0196044c59f891d123e090c18589ab0446074c4d4826b04a60a9e3be80a90f6508d6088892b125a26740d4822903c307b418540ff8306025c08d804f019e034400c80170092066c0a58aff09b6138427384e908b2117422f845303c203fc05382a70012003c00889ad010e28c41a78a3d07d208d21a7c3df07c215e423f42a785e6046c06586a9160606a4005801301d228c44d68a3d013e07c41b98235069a0d3c1508a470bce178c2b88604846b0acc19382db147216e42078a4504ae23c207fc0490236060c04b804f002e2bfc22e84590336052c06580a701fe191c08b82a70565078608d81950196029c11a864705960b7c57f845308ba139c26d81e1001200442de89ac83c32bfc229845f08ba116427384e10d5206a44d6893d013e07c41b9834d03c20d82354c9ad0d3f067c04e464795fe114c22e845909d2139c26d819b029603fc08b8b31135a027400480110b7b021c1f4c3a3074e1404195423582362bfc22e80cb05660b8c11a42b3856602b405588748567220405488d8846b046c57f84590336052c07f8117046a0a9e11182a681ff066c0a580ff035208a459c81ed135908d608d8aff08a6117422c84e909c2136c0cd814b022e2cc44d6809d001200440438327054e08d41ef8b3d07c10a9e0cd814b04862ce211ac1d3147a28e4516840f03ee23720c1c11b014e0fa40c141858c16248c1784183832e046c05382a70b7a0b9417082dd05f608d404b804f0096033c0ca8019009221bc43f87c50c46060c159818509b61374261864710f219ce2dc8a44830b065c08d80a703090c862dc86db0b6e13ec2bb8015064210da153c4c7030909363b787ef0f9e188c15781630cee19e432786450d5e1ad4178827b049a1fac15385cd0ba6173c3f387ed0b0e125430045c18b821fba332c19703090c7e186831f002916f608d80a7165516e62dc84f30b79191e2e583410b9215fc31bc5050b7d174631186271021170631183ea890306dc13543eb8f9e060c3e442358236029c024823507d30bd459543d395b619920b2c16509ae19e438a86ea846b065c08d8aff09b606120f0c3d309060784475823511e10f4e476823511e50d8647f88e911de189c11a410589060782080cb2102c5025e08d804f009601340678195014e00640bb8101012e0bd459581050eea0a3414382950ef61df4173c78d04b7189c0c1423d8902125c24e87890f0a078625383d283070b3411a4105860a09d408d801900920a3c1498289052e204c432886310c221b422e814d0216219c22382ab0c4e08f435486450d6a1c24178825b0b81025e0808177009e012c02680cf01a2065400c8017009207ec0c187690eea06640f082f3020a1a7c08281770096012400b8019032a0344067804d009e04040fd81830ed21dd40878785033e1ddc04b8781056e0124025804f0032065406880cf009a05dc08081fb03061dd44988104812f05dc02580490032065406880cf009a013c08081fb03061da43ba81e105e6041408181990efe1ca408d84a102e6025c00a82e70f060c7c02483c306790b9e17b80ad161206e40ef41698332128404d8172820b078417981770096012400b8019032a0344067804d009e04040fd81830ed206643bd810502e2120424b849d0942128c3c482e70f0904160248019032a0344067804d0096013c0bb810103f6060c3bd81a903c20bcc0bb804b0092005c00c819501a2033c026804f020207ec0c18769033204143c2816902e6120424b84a109461e24173c7810f1e0aac31285d10bda1c5c38c86470c921b9436a83eb08d60d820b4c1770096060c0248019032a0344067804d009e04040fd81050f0a1dfc08d81e113662c240568783077a0bec3b48199000600040b4809b0f02121c378879105ce188c12581250cca18dc339815d09560f4c3c3844f097e13ba1e9c44307a6135c1f486e38dd61c5437146f1877a0bec16582df098a1df4277823508b6189c3c6464b8c961bc426b410583c20bec17981770096012400c819501a2033c026804f020207ec0c1876903321dfc3ba87290236029c24e8455020a05cc04a801513662c240568783077a269427781bd098a0b9a4d9c2cb05b60b8c3be87911347188c11a41e182ee012c02480170032065406880cf009a013c08081fb03061da40cc877503c20b044d1869f82e21284251819f0f021e3c3bb82bb0d3d268e0bb804b0092005c00c819501a2033c026804f020207ec0c1876903c20b040cc877f0eea1ca408d8103021e1e140cf87770d360c2c1118b09015a1e0c4d182b70f0212844d98172856f121c15b49b3877a025c00a831f0679269618f80469347012c02687751263067c15687768d3718b4317878f0f1a122415d844707da079c372870b0d3507860bb804b009200640ca80d1019e0134027810103f6060c3b481e1124f0b140d446d78882113c22d84550f0e1e343c2827f0912105234fc48d056f079c1b1869f0de61b5a0f0c195019e012c0bb810100920064068804d009e07ec0c1877b056e1da40cc877502360c2c11482230eee0784584488d833205a444649238d66246e390871e911b0ef43bd84ef0882113c22d84550f0e1e3408a878504fe003c07484150142120c3c4834d08f50ade00c86210c5618b431787910f1e1e3415b827f047a)) (q (ReplayFast.packedGroup 6 0x6f43dd844304f6188431687c30597122415dc4d70dc60fb213dc3bd05521efc08286250c4e1f0c3e085870b9505c61608199032a05c411184a50efa09ec274844f08b60c2c3c3878d05c61674339427b84f60b643c1427b894a1df416586210c5618b431786310f221e3c3c6878b09620b5413d859b0a7e183c38f864f0d660bc415d831e859712943be82230582066418582cb05c61e44258859f0bda1e342cd81bd0f0a111c2bf83df0f12125c2e043df8c46120c2e984d707be182a2f6c6230b9616242e485870f0a165c3c782b58562173c24482b48b3f0b040cc822306160b8c3c884a50efa1e1c2cf83210ce515fe258862307860f243c0878b090e14fc26b860f07bf246c37443218446172c2bf85c903be06ec2df4171832a032c0d6832109b61384227845b08aa1e1c3c687850c4e04140b88788808f011c1a9815e82e3040c39483de82070b040cc810302e10f7e160819902e6057c043834d033e0282190c3bd03c21e1c1ef878d0c4e06f43c281050f120aa434d831f833e1dda0dec2c103320c82023c31f002a06f402343df877a18bc2e585890552161c3c287890f1e18940824321893a043c0b842a98332191a0fdc04900320344067804d0096013c0c180ff0202025c0ca80a703f605e40bd80ab0bda0c8422084e9089e116c22a867904a2129434f82230332048c3ed87d50c4e09fc1548105061610543ec848707be1f42128c7f5094a0942190c2230cfa0c841de863703c2129434e869f8fae096c405469d82461f6c154869d0c561f742dc859912811a760cc830b05c61f742cc81850fb2191e24b8646855309fc31382a90d550c8611184a50fa61a74190825b0ff51a7617189a30ffd19f63e581e10cf31f3409184a50f8d18de1de82230c5e172c19081e10b920d042b782e305b618da2f6c0a9023606540d687b1077a0b6422084e1089e116c22a87bd0f821eec313827f020a10543df84870f6e0d341ba809b0351061613f8627030907ee024801901a2033c026804b009e060c07f8101032a1dec0fd8223136612943be85ed06421e322f6c0cf032a006412d44a5844606dc0ef4321833218bc493830a83f71dec0cc811b032a032c0d68b0903f60b6427086d70f1e0b240b842d9877a0d0a15ac60b0bda1c7c390871084ef06640b8423d845206a20fdc77b110a06640fd878d04fe08f422084db09c2113c22a86d70f0e1e143c782c902e61054446848702d21e0211ec1990ef622140fd878d0c4e0ef40f0878704ee08f4277427784fe189c25284b9098a1e243c8859905b2061615585d3030907861de81e083f70ef422d83428203066408d819502962bfc0a88109021603f422084db09c2117c2298101015205e40fd8481056a0c8413b827f11e9120616d848086430ad41908627120a048c47a432185561aaa15ac8e7024623aa0fdc1950566236c46e873711aa238c13f8627082a041424388df11ae058e1a6815f869e11ea080c15f03f503fe0c18097009e012c02680cf032a006400b80ff04ea04040b1879b10ca20c4147829702f2228433c88bc82c709d41468293052a1f243bf876f0cfa1faa080c0ff06060bd413a8183012e046c025804d019e06540538019002e01240b181650eea1dac054817901561e543cf867f02020ad43cb828505221e6410682130246140c2aa87a30396113c25f831d087a002400583208cff0ef418383030c4618a43d687a70aaa15aa0b2c28f034d058e07f8183012e012c0678019002e058c0b2467d82f219e615a86270201096605680ab0ef105961498287051a0c0c17a8275032a029c0ea89f5041a07dc153876d0f62094c12c82b515dd058e07f8293051a025c06580170092044408c800f1652027c4d640ff8306025c08d804f0096013406881950032005c02480ff02c61e6c432883115fe05ec220845908be22d445e848b0c4e05920b1c0ff0306025c08d804b009a033c0ca8019002e01240a88775015202ac3ca81630f3d0cee2b884fc82c7046c0a881630ee9079e11081f282c7046c0a88163077a0b6c3cc81230f46113c0f0c31d0675058e08d81510ed60abc0b1867d0c921a7408d81510ed60abc0f081e70f25078611081e08cef1b0418c4647897213ba0d6c1ad05f5170625b84ee8adb18c433f43e989320dd21efc4b9077a0d341ef42358c6215b20d6c0ad01562c2207fc0ff0306025c027804b019e06540658019002e08d400781ad0efe02a43da86a903520fa42dec2e305b617021f4c22303c106b611a800f012e032c00c8017035a0fa434f899c87d308d40d6800f012e005c32380cb0d3d0bee3c180a90f7106b604b8019035a27da126c6b505e106b604b8017135a03fc11a80cb001e01240d641e1927e26b449d81e0846b03fc0c18097009e012c06781950032005c11a82cb05e60bec1f4877f01521ed417182db049a17021f4c097003227dc07f83e9012e005c02485bd0c8f091c4d845bd822611540658b2687d303fc04b8019022227da1efc1df040e0e9a128c1230fa508d607f8183012e013c02580cf032a029c00c8017046a1dfc3b780a902f205ec05587b50fc2088c1ef82510573067c3d7425184460ae40b186770cf2193c322871f0d6a083410981b70a7a15543e787ef0c46183c12882f087bf0444495892d133a0c2c1b0c1ed035108d607f8183012e) (ReplayFast.packedGroup 6 0x53a1abc30f06ad0d6e187835a8c0b18b430245cb8c5e172a30fc62b0c3d172631785c88b8f18bc2e345c58c5e17120c4c19703111876315861c8c3718ac30d46038c5a180a300c62d0c0117fe31685fe85b3067416c4497892e040a0b4c2c502d1053601a814c8cbb1acc178465b85e21afc35e46598d261a8a1cec501073a195e01f804c8757021406c80a0874b1b2c1ec4215875613741d2421184220bdc10a433d80f20cf2328c57309f9193e2bc84fc8c9b00ac564464980560e0c572463b8c76001a323c0410271191606680b28c7b1ac432d46398dce196231bc4170635188601c80148c1f18e400345ed806e00522e8c1d10365170637c87048b7b00ac57345b995821a3a2cfc31b0a861b0c38186f68b3b2b5c1a5459b836a1666003863d0d150fb601883ec8aff144c2d0453f882e13a618d84a5800e1b043878634890f1c3c33b44818c121512223c70f0de910561bd834a87db1a340da43eb88060c6a1efc24b03690d8e0eb81a486a70d14045433f815602b443b433d82ee009c05a800715aa195a196c19101e60a0409f43218b0213f218fc22b01c10c1e2a183470d9e1bea17dc4bb0c3d0b9e26084348293052408a42d9879a08cc07142cb867a139c19f42bb8786124c27742b98796038215bc22b03e50ad615e85ee82ff14742ae417b89ae05ec0bf42a98ae60c4407483f707c50a9e379866081a7087c1dc80d284ff15bc27e425b84b621740ac882e84f70c340758573157d09d6326868284b7055c0aa889c84b314240e442518a02155a11ec70b0cd907ee35b82f083c319b4385865c837b1c8435641ad8de619ba082c089020904b60968afe834303a41f0418589ae034c0c186ee82f705ec37441838c92197a0bdc7210d0105e6387870082e3075c0d3416383661a2456c8236829b050407381348297091c0d3410f848e045a085c6490dfd017e02f8014820b00f400a41018e2a1c4a07fc64d0ce103f61ec80070dba1be431d40d189fe155a067c501009902a638686508137010c02640978c561314277404f892e05ca026c30d0659012e11e81de808f013c025804d019e03440ca80190092060c07f804704ea0c1c04b80fd0eea1e6c054817902f602ac3ca879f0cfe0ef408087a102961104270844f08b61e8c3d48123020a1e643d28285082a121c3ce834d06ea026c0d04101877a0c1c0cc849d08aa13bc15484c5097e1e943d687a302461e6414582850f521e5c2cc818481fb03f4053830305ea075410640fd850e025c12c82a705f603f405481230f6a1ef422781e081fb025c14382a7052a0a340ca82e70ef5025e0ca828f05260a2414b809702f602ac07e88a1114a096c45e40fd852e0a24149828f060e09d40cc811b08ba053408580fd077a0aa408081e1119e231c4658627088e120c15d4101824622b445488af0906111c20a40fd9186228c12d88a6812f0a5c1448293051e2184431825b10d9011e07f81830236013c025804d019e03440ca80cb014e00640248047012e1dd43cd80a902f205ec05587950f3e03f408086210c5a18bc58b87a9021e0b2c3d0410f821e24ca080c2c10e56066408081bd0f42052c26d84e1089e1e8c09181050f321e9416d8103061608840cc815f02e60d4c1a680a081fb046c3cb80fd0c4218b43178b170d321ea207ec7970f360ef40cc811b020203f43d0814b0882136c227845b0f461ea4091810504fe1e643d2841505b6122424387ab0f3a0b241a6830b074e080c135414b8f420ef415481e10f4a04143d140fd8f36115407e4101877a188c31487ad0f4e1554113856a81fb1e6c1de8199093a13bc25f87a302461e6416d80fd061608840d040fd858a068204bc199023606540a58aff02a2042408580fd0882136c270845f08a6219439a88a1116a22f445b80ab0c4e09fc08288b3082a22e424381631161011e07f81990306025c08d804f0096013406780d1032a029c00c801700920404023877f015205e40bd80ab0f6a1f841118171058207ec18581ad05c60b6c3f787cf02461f9422887eb0b36139c26d8a31148a094c20f8a2d040e0ea20fdc6210c5a18bc3f687eb125a043c16587e2835b0b04111819906160b8c16d87ef0f9e06b43f5859b037a1f8c22383df0fce0aa41dd87df05720ab415b41ad93ee091c2e54171844606643e485bd02e20c2c310862d0c5e1fb434c87ea82e30b243f6862509020faa023c049002e006406880cf009a012c027818301fe04040cc8097023607ec160817104a2136c27084e9089e116c22a804704460c2c17182db0b7206b43eb880d10f229120d6c2e305b616e416c40478152046c0ca80a7035a1cb43de87c10f76048c31382a7020a1efc081804684a302ac0bd8179032a09ec12886210c5a18bc15a831f03c21fec3fe87f30597111c165431f894a18bc31585b9063e1f5c406887912810c7e317862b05b3048c3ee87db0b32291215ac10f1259094611182c103320c2c17182db056a174412881e10ffe1f4c3fd859b037a1fcc22383df0fee125c25b84ef07861fc424382d589ae1bac32286d306c50946160819904460c2c17182db056a174412883bd055206f416a87d7101620344008807088e21e41ef42d582461f5408287d8856b172c2c483210b92161c0f085970ffa1ffc3f98625056909ee0bd80a9023606540d681e10f7a))) (q (q (ReplayFast.packedGroup 6 0x65c01f83910181219e27f857709f9219611e81fa90c30794052485d8512072a417c28d050a072a063c1f1035103160628009018d2056033806d07960c7a408c02b06fe13a221fc285034d07860f080d4887710fc26d843a831713240c5480d88aa1134195480b89b2138c1d3480783de07ac18541e983d207b418547d781120e441ac46ef8fae1bbc2b547ff8ada1bbc11a47fd8a1201143db804d089e0d0a113c2270a9a1f5c3db4677807a140c33b47fb8fae15ac1e6806a8fef141c59947f5808209940e643d5881e0f523f8c503006e075c1b1876b0406069c10381650e091fbe1e084b907510ae61b681f10141059601b816500ce0ae43bf47eb86860caa3f3c2e50992062224ac4950c05059e1e1816706f119f6281867c8c830b8c32047df8bc2179c2b886048aaf155c2ae822704691f0625b87c08fbb1dec2f747db83520a340d241dd83ba06923ecc1dd034d1ede02287b68faf0f242b547d583ae1f423e9c03d0a0608240e647d1834a0afc0d347cf886604d23e6c04500991f2e23483d880c7018c0a945b78b6e16fc22885ca8f93131430e4641898a19023e3c13d00b91f1620686788f8711e436d47c1889e0aea3dfc381069519561a5865501691ef60ce819b006e075c03347a18a0a1e823ddc3fd049e0ffa3dcc07b0c6115361df854d044e15aa3dbc50906511ed6278853b0a6e0f142b544c389861992334c6690d8d1ece22684bf09dd1ec627f86110b6919f62ac855d0cfa07223d7c47906b51eb6129859903651eae04280d90756027c16282768f5311442e444d5889a0f6c21c424d899e134c26a85cf05a609323d3c0eb085a15dc1f047a5852a172a2d9c4c105be16cc30d4533858e14cc30147a1808610cc02641378b060b0c27e85230c0504ce099800b026d1e7e2ba8af48eef124c24c83e28e0b1ddc38246a98eee1aa234ec7770d391b8e3bb86e285771ddc15d44ef8eee13ba185c77706151e7616082768f1f00ec0a3878e8f3700ac18b479788c20dec1ae478b8f16226a3c9c39106b9049633381248f2320540ab88708f1f0364034478d84a608da3c5c15510b51e1e21583e48f0b01140e5478380f602ca3c0c04506551dfe01b81d700d90d1e04183468deb073c37a45e38a3a13f21a3c5e3068d1df60bb80b48ef7040431a477981060d1a3bbc94b053e24fa3b5c1d70ed51dbe28f833a8edb1484043836d06b11dae01b81c88e6f01dc0f14735804a1c52320c5550c3d135e14585c885d7065426b8641030608f406a82eb027d05be0b7817305820452396c49108fd1cae05e871e8e53022400a4721858a07ca38fc2e103110196032829302a51c5e22a844d06491c562528316844b089407247138686137421c470f86fa0d1a386c37d09d11c2e12380ec849b17bc080824c8d03008434046b18af20c4427e466183ca1ac20aec63b0cc20572384c18701911c1615f822106151c0e28083288e03148c1038b148dff2bb40f141af84aa06ba37cc255046d1bde1e282348cb3069c0d2823903ca08dc32c81e28deb08e40d346f388a610d2378c02d0365168620685a08ddf0efc19440db8352069406d86ed851a077a353c4110d4d178e2f186d08d4f095c353463786fa18da375c29f14811ba62f285df05be0bea139c2c30c0909c613982f504e11b9e26085e687eb03a41fa83e28dcb118420186da8dc711bc23a84ee8dbb179430282f30c3d1b6e2bc83e48daf008400c863a8dab007c4ea467988d619e2369c6390d291b2e12e802d0369178e32181e28bc3178c27b85e08d8307f40f146bf807e010c4ea46bd86f605d4064466d8b8219b235dc1f7005206d235ccabd03c5168601883188a37168428d81b28d6f07dc0f146b586660c62359c24702e11ac60e781a48d5f07d4356c69503c51aa60b881d7048a07240e582db06151a9e09e80190042049c333863a8d4718fc35282368d3f0a1c137469d8ae2148c2f385e50c3217dc185469b84822c2a34cc3c701c51a4e22f81148d1b090c0d446838c2e155a101c5030406074c0e44681803218fa33fc02f063119f61df8231046919ee1a5840306f6013233cc34b0d9619ca33bc209039117d62b885f50bc919d6291830d0a020cea243c4870c5519c6015867087a708dc1e98126882b157423084148ce711ac1ec467186fe0c6a337c5610216135a336c5a307b2181c23085e6869f0c441a74637805e18da196c44906590ad631282b48c17188c305460d8c4618322f5c6250bd5035e0ca80d6827f064c09f45f18c4a17c22f7c6250bdd158631485608c631ac4318466b8d621a9a334c6b10cd5198e37386688cc31be433a465f8df2198a329c70f0ca5135e37784d68c831bb426b46358dd6135a178c6bb05e118ce35c82f0800f18cc00346318c82001a315c635000d05f60c7817c81ab065406a42fb8c560bea317c62f0cf50c7e0ce831e8573067415c40d3832a034a0d0c3110341013e0cc804e87d30f0c1f4462d8c5a2c62072c19d01c9037e0ce80de81c7067407140e1833a03820b7c19902dd05b60cc816c82e706640b94359861e0d620c5c1970315061e0cb81868ad718c42b545698c6215a22b3c6310acd0f8618883e087bb0c441ee432b861a0caa193c30d064d0ca6186832887c70c441f143e586220f921aac30f06a90d76187835c82a7066c0a9414f8336) (ReplayFast.packedGroup 6 0x1cc43a588270556087c168825b096a0a6c30587230e4e040414c818d033217ac32d885b04fa161c41e429b832e066449d806110fe1cc4155825b104e0b44319818d0536173c15185850b0e214441e827d01ea08ea166c06112a624ec0cc86ab05d2055439882cc85d3065c39982cc859f065c0cc885702aa225a166c4ed061215bc0de856a8557137c17c861d0c36169428e827e84bf097c49d42a79276065c0cc878a84bf065c0cc88a4849b103c33c423d810e0d6a107c50709f907ee013859c837b13fc2f141ad8aee10a41f24183843e15820adc52b09f904de10f83b90cdd035e30485a281ab1484043836d06b5029e1d2834881230e040fe834680c324ec0cb81990602139415280d502b2055c03080910a7a029c12d81fb05a6180c306882d0e461214069c2b101a5029e06a815902ae02440cc8197030620a415285e90332065c27583050b9214344154091832e066406a815902ae066c3b484df05f20244053861f0b5e16c409988251036048449b40a7812213c4152830109ca1f7c4ad4091854a0c0427280910c0a097c0cc80d502b2065c0ab84e50602181441682b1090a01840ce8745030620a41dc8629054a063405387dc81a704042f740a78332065c0cd8769088a112c412820f10550246030819901aa05640ce819702ae1d140c188290772087c314819b0ed20a940c68091105a121415885ef0e36192c22484450896208c412882b0b12083c40c825b04fa0932048c061033203540ac819d032e055c3a2818310520ee410f86290e5e066c3b4818d0602139430185710122161c2c5882b104613f4141844b09061754325825b05a60a64178409189ca0c043018061033203540ac819d032e055c3a281831052087c314819b0ed20a940c684ed06120be440c82ab04fa035c12d87df05a6149c178865b054e1c9c3068541102e084c05380d3011a0ddc0f9881f01221e4206bc199032e139418086030ae21cbc2ea84fc80c303540ac8199032e055c39784df05f2129c255846708ca12a4412825b104208f40cc80d502ae05640cb84a9104212ac12d872f060213942a9806105620aac4168819026e1812030c0d502b2055c0cb81990956096c25488210aaa205c16785530a9e066c3b4872f094e2094107882b0506132c0ce8745030620a41dc821f0c52056c15284eb031a13b417885150a2e0a9c0d6881d10260c741a081bd009201842d9895701ae04fc0e683150036250c44686c6837b184427584df0602139421a843d0af203ac2f281bd07c508f630f861d0b5e16b411e852709f908f626f84ed074210a44ac41fb8602139429187de837b0c8430240d5854a06740cb818d033218cc0de8155055e1d3c06a84cb09a6133c22484450896224c44a889901e2083c12d823d059a07ec32d42cd89d6065c140827d10d621ec2c487a4847b13ac18281970e4e1c7430585970b8e161411e420f89d60c142d385c881e3065c0cc82cd05a621f4107825a81ab065c0de8155033a1d3c1578633054a06340cc80f110d6014c10d828105d2096c06a88970c520ee419f82cd10fa083c28b8898867f0a0410d805305e220fc153886481ab06740cb874f031a13b418485690a92152c44880c510ee0ec419f82cf12260352174c633050206740cb81550e9e086c02982af031a13b4184862305a620fc32d82f102c21c9c15380d7099a0ee430688970a7a15a2078c197037a05540ce874f0c660a940c681990602139442c80f105d209e4141827d10fa226443d8183112e0ee4107825b0d56165c2d58895095e182c392864b0f12161c30246ab89d60c142e4420f89d60c142d485c881e306f40aa8197054a066407882cf059a0b4c43b887d04b606dc10785e9060a0be413645e98c22256a107c30905f2083a2a5c4ed0612152c2b440f1837a05540ce81970e9e03c40fdc21f0d5503c60de815510b2065c15782a509d6063432d871d01e221ec0fd88990f4a161c3c4823d8bde226a0fdc1bd02aa065c0c1850d112d03c60c681bd02aa216415781fb047a18cc07885e9027d21960b080d690b3065c31486ab8306225a2f4c1bd032e0554319819d0e9e0154443804909d613b41a141bd8c6606740cb818d03320c04272819b104e1d2c16881bd10b618142f485870b0a20f408c8851055609f407a89150306215c10f86aa907f014c10d8865027d17a60cc85e8837b06640de85e990b2066418484ed046a143442b41bd8bd20a940de825f8bc2256a0dec5e909d6137c18282f9037a187c30d85c70a4615c42f241bd856218940cb8199104e0b440ce874b0c660a940c684ed0612066c2cb85a90b4e20fc099811d04f224e4308856910ae087c14f865d037a097a452c85902aa22623c4c155091e226a319c1970332066c3c481550ee5060e27683090469035606a81830c65173e0cb81990ba6173c3c545f5892617d23f5c8850fd51ade03d86b6914712dc21b454383fa150a450c22b01c9227603c86308e07033c3e08702911b00c431847d384d21f4a33cc0810cf121e603e8381069621e4364804715d602ca32ac38103fe1952442c32b077a0132440c35b07760d7243fc51f0ae217cc2f246518622194243cc01f0702167243ac4c90c3521c626d84dd06860c9a3d9c5270bcd1dde1dd85790eee15e436d87b307c5034630880d090df1a5c18b486d833a)) (q (ReplayFast.packedGroup 6 0x174601185d08b07160c29b46ff8a4209fa355c0771335166e016825303f2166a24bc1f1092e0eaa354c63101fa1b4433d469f81060d2a05ec505001602f234ec45707fd02f607380bc8c9f148c32746678cce18ea12dc32904b60132242c07b090916c62d885b48d331bd437c467f82e60462333c667025119e6293835c88fb138c26e83c308fa0d5a325c7bd0c9519de291833a84eb09d4393466f80fe19360fc863f0d161a5432643018a4e2cca12dc25b07220c043eb465d848e093c0d381e5039e2bc232dc1f90c9b078c33081b08c971f543b581d706c6072c0d3822105b620bc1854633854228ba316c3c30ff9189e41787048c4700843e3460d848a06a2304c5930b1a0c8614887a8860b149c18240bd8642055c05e87a1098e1c7a1d0c525074117c6293864e859b0d8c3b58221059902f63d08321017a055a242c02909090c8613484330642072c2f7c065026517ae12986a2816b2bac05a45e98656085c2dd449786de125a2eac1fd0679174e27786e307e60f72050c0d901410e6e214804c87170e6c1c584ee885f10bc1cd804c8b9f11ac37086d10ce6100c026837b1599144e03b89ae890b18fc289409f81b2027a182c48508ee11c418245c7804e07f437f448586ba12141ad441f883e0cdc19545b384a62b722d6c35d0b5a0d622d8c5bb05be1f222d6c34d0f6e1f0411d459f805e0ccc09e81d100b90dce27084e706e61eaa2c4ca6701d227f22c0c1d1036115a650980eb14cd158623d85e685170a2c2e5455586fe19320c5c18b0bcd12be01784a5095d154e03b807f135514c60bb85308a9b04ec2a643eb86f60faa2a6c32f00d9152e30885e6832f01a4036822f032d15264d3801b13e515064e4801b141514ce116823481ff03fc38e4517865e145a298c4170251145e065806a8a2b0fbc1ee45138d2a1ada286c1fd0706167a276c02b00f218fa275ca47053e29c2272c02b1139137e06c809c89ab075c33b433f8d8e1b8419f44d3881a0c620ccc19900d512a62548066899f18b42f244cd8016003c06c8ad30182132e17081868963118457244af881e19fa255c40d063512a6597814f08ba01aa253c44d07fd028604e80a1094209da24bc37109dd1236201823a860b021c18284ef070a0d62242c38d0609028e04e86990145120e14885ca88cf0a3c2298afe88cb1134200444b805e18fa1b3c49701450c161b383048893073434f81c8888b138c40587fc887f136426d8400886b18442ee43c1897a19921dac9d3053e273a1d2c3e107ca124420043a1871e0d74381835886ef124424c835a86d7021c1c3836706b10d2609d805c868310741f0433f86361e5c1ec42a788f20a9c3bb835c864310cc18ac04306550c26201829a860b0dac27743018f820d7217cc4790f650bc657f815105d3114c19242d3803e21e209bc195026d0b4603e8810859f00b43d642cd806e1aa20b2c1d702c90ae604087c4856b1ef43f8406180c21a72143c287087d0ac6291879e82ab161c0aa41838772060a068c52301a10abe0758786855b021c15c42ab896e1352153c5270f5d0a6e2ba8af2853315d43d84283806206c213ec5030e01097e24782b482af01040ab425b811221b211dc5090f99087e172887483170b940c542198a121e0210bc45b0f49067624f853280cb1174032419b88c2100c1f241998526053a0cbc3c101c106361868b3482b3105c18c41578a0e09a40e6415585860a4430084e10b950406110820c81eb07c40d240f18aea2c92047c48f0be1018607a80f102ae097c313806112a621fc49d819d032e06340cc84ed061218cc0aa82af05061d3c399815904b60b4c28682cf011e0a9c2e78789056a1c4438e856b1236196c29e82170c1a21dc258854d1121023e49d815700c203c412f80f5033a065c0aa874f0332254c43f850d059e14b4297888f014a023c152892881eb03c40ab825f00c224ec0cc80f5055a0ac441d885b0a5e143416740f581ea065c0cc8157104e24ec030895310fe1cc40ac825b096a0b44078825f03361dcc141844b033a1d2c313818d0476086410f827d10760b3c15385310bd6213408083b5091a18d211dc627031a13b4184865d12361834286853d053103d60cb8199127601844a9887f02ae1cc40ac825b01e2097c27683090546173c07a823b0a1a0a662b582ce84fb06640ce874b1276018410c821f107614bc16740f5833606643b985810b06214441e811901ea24ba11dc0610a3a055c0cc873101e2097c27584ed09fa14042898339108d056626f82f904f9055e030895310fe24ec26f819703320be40ab81590e5e08ec2e9825b04fb187430d82798ade06f211dc06112a621fc4aa40f192a603c4030887f127613ac18281970332055c0ac872f0556096c2e984ab05a608ec41682b10bd61c4448d860b0b2e172211dc197033606643b485850b0e0464411881901ea24d2078c4eb060a172449d82cd059e18a4319806112a621fc0ce8197031a066414c8155055e1d3c39980f1043e0aac12d82790b9e0a8c2c28587112621ec079827d047509e60cb81991276018443f81550e660aac12d80f1055e165c319818d05360a9c3c485f10e221c7448d865b0c1609e4257887d0b56225214dc1970332066c2c285870232224c07989348533254c2cb893b059a0b3c314863300c221fc0ce81970332) (q (ReplayFast.packedGroup 6 0xf422e48b5840a1fd216cc50703aa098c0e340e385b2038c458c3c70a710e5e28e876d06da07c4156839705b214e2457c8af12da005c4d048af803600644b048ad84de0bcc12448ab9316006450045d5870617520aec07302b9144e041807f0a251efe03e87be897b12f438f479381121e4a454c50508520f94453c3e1009a221425c8491101a13ba452c4e709c20dd2182c0870609209604382a68f3708040e2473785e60bfc10644b389fe12ca1a0c3f1068116e636083830b721e6a16dc1f90e6d070e41281b0838307040e182da8f0b14243c246f784aa17422b2c6110a4603442ab85650ded2286250811290b7079442d487188e2176427783c904a10c562938571031905160218315113204c40a2834290d31fd413282e10f91218e021832882df05bc0894825815a016a3d2c04d110a025a3d1c47907c50496092863a8ef708c441387a489671844291855885df0bcc17f82128443079c11082f304250bb625c83a683f70e0403e81fa85d7140418684fc83c30bac17682ef027f078409f42bd852a0c2a0d0c57307ee0682047c2bd011d06460c8848f0ef6097a0c7c2a1151102ae0c783b1015612cc0bd4799886221c23bac49902470f0c277411d8eea04743d181230f31047608e811f11551dd643487750242218a35cc5a70f5119262e581df0452093a305c0450a1207243c281a7034a0b6e16d8626896b020c35c429d881a192213ac33314c505f614e84b5053e0a840be82750c1506264128188913f2a3c2358a42913b2a2c2358a3e91370bfc18182488477142411d8885097213ba3f8c00902821fc4049806682db003c0a08111012a0b140b646c580521b2c0bb8af882bb006c0b0815c851304c409c8459051104a601681b50d8a04a244cc0e7028204c22a5c5750a46152a44bc52704b52256007800b018521de1de83c901a1189e43b86268deb21dc37a47bd90ee1ef2417c877105d1dce43b8772892f21dc24b42cd90ee0b322d6c8770b59174e43b85d2871721dc1c5430590ee0c12153c877054d1ebe43b87ae874321dc1d0470390ee1c0a0f4c87703d1201e43b88068e0b21dc38246e390ee1b8a15dc8770575025e43b809689df21dc277430b90ee0c2a449c877007e022419387bd06b9224604c88a0894b01f41bf802b094a1e6a447c13105130a240a9470f8e1e0ca2446c5050b69221e29387c308f2003c1ae487d8af20f7243dc42904751c3e28284388daf1b3c38740f78dae197c07b48578aea215a07ec41101f921e628e8afa82bb009c0bb815c8bd717ac3074795805618fa19fc40f067d1d46432805a80ab227c3a880550f2921de4a3829f127512061c081fd090121d628185e290db009435a486b80322196329862a90b71adc55d86ba90b307442d048578a0a13f2428c383063510d62ba84348e530c3c394484d8006000435c467b8dbe1b3c005867b07b11f3e02187ce908f0a5411481de8e5300cc394483f897e10e2417c82f039a0b84185483d9052053a334c669063120ee2e487a908ae0f82417c1cb04460732416c51f0dd120ae2ff84950f8a180a414c45308b20f823e6c4590f9908be11780e4904f15ac13c8234904b0b7409a8664830f061c0c48823807604d2410c087002905b63ee816c903f15cc2c940b195ee02c240ec26b04de141c0e4481b83b60692084c2c102111c86114872090331424325481788f2179a3e2c3f30f8904b6144812c902701dc00d862a8b4307e40d8451b8be6147c43f85df0976124423d417982f22ae45608031081a095428d85a09023081c3fa47f1806a050440a47df84d201040e541638352069411c81cf02c51f760888115093a05ca096c45302591f36086814e8f93010409747c7851e04ba251c3cd0ad509de25181728213042413b47c58ae60f8a3e0c2370d422b040ac46838ae2164c2c6845b052217221ccc50107321a0a07cc13d003203e221ac52308691cd619987348f7b124422684b709dd1a4e34985908ed70b7413646f59102025c1ae429788be0a5c2e445eb8816191213fc50504fd0b3e16786f50bd5174e2bc85d288fb0ef423e459f8032167a2aac07d0aa91436015850c826f18a409b465580fa19522f8c30f0be1192e01b864a8c47006431142a78a4e0a9a17cc57905f10596181816488bb141c3b5442f807e10ba20fc505083d0dae292836a85d3117417447b1861a2b3a3d7c08707410c0618783008f5b15c428f818c8f5708a416381f28bbb17cc2ee479f81120c3c5654797871e033a342c2530d09188618686208f232bfc27081728bd700b42f5425b81120e4401f825a820b0c3c08246578722195a3c5c5f312491e2612a86ba80db116403647878a3e1fda1b3c00f06cd1a76293869c8f0317cc29b469d8ae21a723bbc2410fb10ae61be82b88e3b15c438e40ef81de03b608d83d101d91dce0d381a903aa07a23b5c267040a0732107c56f041d1da6018866e8e9f17cc29a474b83e2093a3a2c4e30f551cce2358acc86cf03541b681f106ce031a398c22f01c51cbe27985f310fe177c3da872785ee0bea34ec5f30d391c062c787d90e011a1606380f50472073c34282368e4b0b9430f469d8b26163c1bb869c8cef004c33b472380261dba38ec5f30b251c6e0bb81ff10e51c46293833a8e03115c2e44127804204f409346998c7e1a2c35286990365) (ReplayFast.packedGroup 6 0x258a1dcc029004e0ee21e5c4c30cca131c026429385262172137c2f704dd0ee600f8970876f009c0108964876b006c31d411d84a604720b4c169023103261da80c913b50ed60fb81fd14b50ebe23684ee875b140418685710bc50e6601c84330f4200d40a084c703110d06004800f02690cb613486468467124440682328643146c02942eb805e1f02172c02f0a610b5e1fc8692856b01ec2e342b3871e235a14bc4ff0ac90a56017853e85230a144564281852a1922136c0790d89097e1c8889284b3149c175423b80f616e2119c045047508ae0148654844f135415a405f861e017a10ec03d0f3507862bc87a2832701ec360419181d20d0201ac0351131061e04181e28307148c1cc417b88aa1dd20afc5031021056e2648724827f141421741378072107a097c22704b1047e0fb837f05062bf43bc411d84ae297a085c07f010628d207fc6d91582009420786b481e7008c2c040e1825e10f2069c3cd116103260fc89e8818b113c1e584ee815f09ac2dd40ab8466128a047c3bb077e14d2037ca1704aa28aa02bc25d15010156560867080a71c740ad8053045a15c42f9858d05220afc185851f0be615c422840538be6147c29a84e30e3a056c15f85710b1a0a442e6815f0b920a5c190868309ce136c220856709ae15f4244836d02d202ac029819f00de169c047853d0e4a187c06282df02660474123805700aa07f41da405792de25740b0896880a705a402980af0326015c28c80c901fe038425683ad01a603cc3b340e1909e038448540f3832612b4069885f11ca122c07980ad03c103fe42a891101c30cb407f825e81931d94429890f121a24241db8625019102be2c383b7015e1dc4401880510021fcc31480c9895a0642057c3b7032a1464407880902161fe2029c16900a6161c3f187ed0fca1fa43f08195026d02ae115889101c20c2c019808905ca0322029c19302d202ac0c1805309fa140c39240ab832605a40c1805305ca1f9c136818680a7014c47e875f11f623dc48088db110618a424780aa80a7122c07980530ec6240c48388f911c2222431280ab85ae047c05540538c52014c3ad875d0e9a0ebc16b80af0ec2064c256811f02f5014e10e828100a60acc1dc813e83071d244248841108a212c42181378772042e2568442811f169c0478753117e22dc45d88b3091e04da047c52b0b4a0edc312808f03221c640858183119a12b4460452b8eae1d5429587588b4f20cc4188747106a20dc41c84ad075a065406945a59192234446288d3091604de25681368b0f1d0439c873f0e7a14ac3a1457d8be6057c38e85710b1a0a442e4851f0a6a17941a6848982b607c4452415f8be6147c29a85710b1a170c244815e89f718542ef448986ca0da427784770c2617720afc5710be6163428f853509c617942ef85f50b4a12ec2d3815e8887110c069c6250912034a271c71d02b615c42f9858d05220c3c188851f0bca177c25d847b09c2138c24985c90a6a1844116856a81a7034c31a44d785c61c12228c5df0c3218542b584e70b91056e2b885f30a3e1e2c27d830f0622056c22884c90bca17d423d44518bba124c58f415b8ae217cc2c6878b0a3e14dc1e284fb061a0c44228800d00261c7414884d702b6177c16f85a904dd135e28f85f30ae204e4098845f0bbe16a426b445188a210ec2ee85a705cd10ee24984b709dd056e2b885f30b1a13ec0ad8311061a10ec22888a30b4e17720adc15b09f60c44187878b10fe124c23d415b89f613d43c5851f0be614dc1e285710b1a1c7414884db02b616fc2e444fb89f6159e2f9851f0ae2177a27dc78b0a3e17cc29b83c50ae2163443f8493097613bc2e184fb0edd056e26d815a8ac31c9c2b5452b895a0eb4312819089f7147c2f985370a8e1cba1c2c4b908e20e1427744f980862212131c26704c60c2a1cdc03f0a0a0e6a268c52708f20d52265c089007e0e821cfc57707c90b6e14787cc80bf021c07a836700be0ab2105c031041509ce0fb86b70052134207bc019027a03da12cc04504b108d601280170c7d082e2d08abb05b506ce12a81b2837b006439a41a38182132c0614181862215dc0de4011801a00441cf8181041603220aac1a302aa06a20d1c22d0a5e08d20adc6130c2e1724181856a82ab056c14881550b0e159c2e584e104e614bc0d284db09c20c4427d84f9061e08c42b586110ac1056e0ad857d0a56159c0d1852b0afa159c46e457d8a56159c11886010469159e14885870b89061e44a81868a5713fc2b58231045a06920adc52b0afa15d42ff82ff0606159c2e584e102b618122b3c57d0a5617cc15885668bff15f429582b10ad515f629581550afa15bc2ff86018a5e06a22bec57d02b617fe11a82ff0bfd15f60aa852b0b86209c3bd81a3845a068a295c8df0b921714270857d09fa14ac11a856705fe148c30048df86060a4414a88dd846a14bc0d146018c02180c2be85e2886f137427384368e47149c1aa45a58a3e17cc39185df0b4a16322eec5710a3e17723dec3550f7a0132423c247049e052c423859082b300bc0ac48d981120a9a46bc5250f2e140400483250eea0d6246ac1f106de1e2a27bc4f70b21233e2798590907f0cac41f83289197126427748c789e6230e0e581a7039207040d248bd858a013a45cc69103c50256007824f048e0fdc04a811688bb))))) (q (q (q (ReplayFast.packedGroup 6 0x57205ec15704d2010405e87a1051e131c395436d8af20d22194c3290f950dae1be8ab70dca1a7a178c42d05e10da623783f486cb095c351435584ae009c351428395722b04308852300622b84141824b03ea0a6c1f5855c869b15dc27084db08fe106a13dc42b04f50d26021842b055e03ac4534183826a073c1a440d78306035a194c37b09190c9600b863085ff095434c42fb8a0a10cc02187cf0fd6117c2dd42f18a0e15dc18880eb0f4e09a41cf85bf09761cb42ed84fc85d7095c175427b8ae603ac02188a704f50ba62ed888c824715dc09140bb88661e841cc80bb00690b9e23787c48333008c42c4069833201a2171c3bb11950b0e1ed84a6857f094c51342bd897e13ba159c29f0c6504c60c4813082d3140c0b44297805612aa145c5b5051616fa13bc2c904ed0a3e219813884b314941aa83870725025e1de809684a30e241ca423381d62ba2116c00f0f8508962828577073e16d400587a48447223c09c421f8dc621f2106c4f3119e08342c6421380720c9a106c2c30c05082644d81bb857e07ca0cbc03907220e341a6836d00ca0cdc19584f307ba11640cb41b987860ce2062c089007e068c062832883071c1c331812682f71b742f340e58346039411282f70e1104a612e812882df262409e89fe82d712dc25f835482d315cc2f141678fae124c3c9415d8af213bc371842707c904b628483e104660f92092c1690351048e28381ad085208cc1f04121939a00644b3411394520a945074101936a07444b040df93920a844db40d1802e263203cc473075d01961b4836509dd0026004806389d6013e15282a114610026032838f0a4a132c027806300120074022804300720a9c33c835908c2034450f80df141a265c00c807881bf1db44df8a01147a05744f24079852e29244f88ab3141a298403c817704ba04f409240d181a2044c1c78065009e018c004867908c200e400e84cb061e037c3b683ad13d622bc521807902ba03f415889c681bf0344089838f00c6002433c852506b2118401c801d09960a5c4c68aa313ce28fc00c810081a3044c1c78065009e018c00482a70086140433c847108ee14941ac80d109de0ba423084cb078200e4022801d140627ec4b689cd13ee1db403c817701be22bc4d0862b0c6203340e88ab90dc21cec378812107b1044e031804314420eb4512410180f203f2068c50109ce0f141e180d108720c92031c5010a4a0c3c19d838f0a020ca43cb844f0a4a09640898355078604041b484ef030613040314101871e149412c811302020d52089c38f0a020ca43cb844f0a4a11dc4384101871e140419487af0a4a132c1e18167020214cc0dc8819091104060d4850104b20e3c1948065009e1494265889b0ada156c12886190bb204041068355034a075c3164065801e002c1d0404f871e1404292830f009e0d641aa800908ee11c41948797089e13bc1e4806504a104063138100809f0e3c027876d071e140402780870cf20dac292830f00ca155a04dc9dd03ee2952027c501071e013c089809b025a048c00481bb0cf211c40b7412d851e0bc2091c09b0226013c1c7879702f6119c450816e8137044c1c7850110c60f0c2808863013610841a14113871e140401c87af06521e5c381844f078605ec0f0812309de0da425082970226050421c412389b2060c260837900c714b42f0404f871e140402782f305fe0bf41048115022e0ba4164816b00c6048c57f803906521c0c1e185e10c2e13ba091c863013610c409140638a020e3c174852509960d641aa800908ee0ca43cb84ef07920cd443b855b04a22bfc096820d0bb2018c3c2420985fa0e3c28085250e2e0c140dd83290f2e05ec26883550f7a124443b83fd0c5e084a0ddc501071e1c5c2928208809f0e3c2808525009e1c5c0dd82098012010c153867906b20ddc23b83fd056610e41d6829683771404027838f0e2e0c143cb8525061e05ec2688355092224820bdc50106521c5c1e1870302f6126421184c106f217741fe404f871e149408a811705d20c140b9804f09420d520dcc1e703e608b42ad41b783ee03ca099c1d303aa0c2a060c1d303aa1dcc122830a80c70b8c17d82090bb612ec03181b9036e06ec27e818d062212f43e486f30271018e0dd8013043e018c2ed80658bb213f2031c21f001e088c171830b0c8206ec33c806309b6187c33b84ad035207bc526406380ca0af410f80e701d6003c11182e3061619040dc81b70376018c04d86b904261322031c2e70266018c06085c904262a6454289eb155a227c2de42138ae217dc2c74065857a087c07382e3036e06ec10980650266130430f86770993290c256c29f14d90af6264815b04121c7a109c0eb0c8206e40dd832905ce039c007822305c606dc09980630182084c30f8677150a2a3c1bf89ea84270b8c30b8212843f039c17181b70c36087c26d84c10266075c0a9422984520af2094c17703ee04a2251ca5501e62602119c0450465123e013821c89131cdc2ad421d80fa18fa0ecc1d9043911560ff85b315ee0ee2228c0cb014910ee229843a886f139c26e870f086d037e1e380de88870c3c410444180f607dc568862a885f17ec29b441f91020d6c1b484ee872b0e54277441b87de106c1ee4393872613ba1e6c6d30f050ee603c80270ef90ede1dc802d076d0ee61dc89d10046) (ReplayFast.packedGroup 6 0x25c23383bd019f281400c898e812f10a4282804510f6221422c87ea812b0d140318035009a14141b6842901d2068409181ad08c2085c512814d053e28b44bb8a4103fe0b4a026c4290a0a0c3401c813708820cac442804d056203a4371821f1016025c11284010b0a1782025c04b0032006c4af404b92d6005c4cf4035806a012c01c80630af22774537881901362954518809502860e8c5094095825209b4201837b0702033c5354035803a00d406e839500c615e404a8549085603ac1b682af025a1404230811702ea270c00d8a04812b018c10b801d0096018c2bc8094823b271c00d8a08822f27ec00d89b481bb018c10b801d00c6012c40c8579012a037408b89d481bb007401c80c90af2000c000842b01d60abc0a384610dc60cd406e832700d60dec0e7834b0d922ae40d88488822f123451340958072046c40c82710422032404a811d029902563f383cb07822c8a01ac33d022e0cf402580351032018c10b80e90af202540fd821113d609c41a9814314210d4e5378a3114d6295412e871a867b012c19e80e906a6188219ec04b006a20641388063012a27ac07481fb042e15e4108801d01920fac08ec11d043a0cf451643eb81d20c4c1f5848d86aa284210ec11d02ee21ca0fdc4c307821b6a025c01d009611fc058c29f0901012e1c98063009615e400e830d03f6284c5378a3102ee02c4284821c816326040238a550136000c00080b10d95012e0748579085604b402541fb81d20074246850903f6124e14f8a42891b1234247c29f141d123608e833d09130a7c5164485938a005c4c8433d80020cf2240c977003227da23fc981003227f223ac973003227ca233c97f003227ea22ac1e502c50e4e4ee814d853e276201ac819085600d41c9814c87bf28c41528a7087770a7c1508a46874b25dc00b89ac872b266400d89cc86ab000412a833c822f29b408b824e869b1d2c53643499302005c4db409581d20254310433d90b6058a08bc0e907ee0aa412388bd022d09ee4c98017138d04c612a8162803b0d3419e801d0aee14141a489d4803b007413d81ab06aa0e94098839486ab0d341aa43a5869a0cf44ea4395869a279a13dc34d04f60eec2b989ea84f7140419e834d154209ec4ea43878d161a5432d436983e2058a19ec083003a0b3c1a689dc826315e421580eb00860abc23a81311052012c1d2851f0af217cc374833c809703ac2bc82af08ea010c215813107c20da402541439426050c535433d8af211520a1c38702e9012e08681430096069a119c33d148905d60ff80290f7e08ac364817515720f7c1194393850e1daa1a6c01d06871214330839285db069c39081a8842f140421f41fb8ae619441fb869b048e20ec27b401d803a085c0fd8509061a15e459289e6843b2c9453441fb843a14241868579164a0db4176864b144201f401380070152123c37d8a9f131a0e040fd854308c2143c28882a90c46280a176c509061a15e45928aa0843b142421f4217803a0d1410e80450a1210a444282190c96085c1a68342842f14242bb830d008a13f409180e90852221410c887b05da153c2a8888d042e0722176c3a705da0e5210ec21d06ab277415089ee843b087400f801d0a120d5413d864b1321116626d83a686ab009c284864b07e9087600e821d0df60d545368a6f14e229a40b4848114d50d5603e860f08160074284808f04f6192c1508ab1132a28a41aa8aa5047205a40638aab13920e040fe8644811f0a84557401d93b611642bc8467003a009c00f847f09e22974508842b01d60abc173897f08ea051c277833514b20c9c2f9808e88ff0db4508446788b201f431886d114ba19d452c8a5b0f7e117e230887e88b30acc52a445584661f9c2ef417b801205ea227c5050bd1051627c8144875b01cc1d6414789b6051a1cac5770729089621482248177039c05d441f8a42107a220c57711510b0e24882c282d30c440b4443f8622193a1cbc05f072d10e628387de838700a40e1414581ce05121fac6d512e5020604083f4882b07d420a4011802211ea0dcc1b90e8a0ce2218c43114d502ee05d862088630ac4537442d85360572212c40d081e289a0c3c1e5030d105629184ff0c2210542a543078a3e1e2c3c0835f0abe0c1a1e2c51f0be621fc3c587810bbe0f142b043e98a3e014c2f983e90a6910762af85428837147c2b885f316090ff61be873287eb18c4368873287d7286c513803911510ef61c08454874714041b64369807215e4157842b028200d423a8188806b10ac01a429b8af20da214cc6c30d22064a0aac29b0532092c55a81f5096615741df8155074612e421a43bb861a21e2190c57106410ebe00b8734875b00a400b80cd066607443a8423d8be215e4043800906020d7411e43a1910e134420e842700c90e7e51c800914810e66282825a85770cdc15d40c383ea030a141c4ff05050e3e011802912cd0c062828300828f00e4210814702610be61c884db071e0cdc17c43938052110217cc78f099905ee3e1817b08461064032423d88f2149c18282f901aa08f426d839286bb13cc23c83990a4e0d744408323071a174a1ccc4190a290e56212843f07b90e4e30f82f3099d0e3e01c844282f707843e1857908f2149c0d6842302f6126c2f243898d1213cc2788ae30cd90e1e23082ae851f0fdc029415d81d6)) (q (ReplayFast.packedGroup 6 0x3760f481a4817705e40578179061a039c02180150f3e037405d8147022208e41238aad04aa1be43508ab90d7627aa088c14101ce05b408a8111093a1eea06ec1ab01ce1e7c00480c900860c3400a8071071e03740a2863f0d1606d412a89ed036e264a0a2c29f0749037602180e70f3e15d4282843305560bec06e814482f306ac04782d3050205e2169c575011e147c0bc824f0296091c2f981ef05a505e60bc8a8485d3008c192420b872e1db415687ef01a905e604781ab04160a040bc42e584aa0da20bcc2e504722ab454c86f902f21a82172c1a7039e00c455681b30d161a2434b85c115320954018840d0afe134a140c5710296091c2f980530b1e0fe438082808417082c171c2470925082e2ba808f0a3e069c0d480c7039e07940f7820b0be60b4e2c784fb0451082e4e2807704162a9c1588283061e1a3c3648a8f082a078a157c29f147108c611881de855715d423b86130f6509ce0d481a703ca073c1394297803a20fa039c01700e508ce28f874e832b01ec1194185868a02ba0aac195030901f630884ff0a4601f41bf834506260d2c2aa86c908062ae40aa429580562142149c4dd08790a2e14f89ac83870dfc03e802b038509c61508a9c84d700ac1c181fd079a064a134c30f0a06149427e425d881e057212dc507041909461c181fa847b11a436786df06520d2a119c0830d5501ce00f80730465024628f838103fa01ec18381e503260244347835f088e10743a74233819a1d42115c385083d08960c582f0843f140c21f4187905a07120b0c05307f20fec0b08477030d08460178210843b020c3534217805e0d92108c417052a1af4333420d861e1bfa093c669024d08261228592825f0114284812f04621bba0c4c01f03fa06220ffc7b708fa1ff209ac269026907ee00f818883bb115c2da41c385a2066c2ce418b862203ac0c541358a0e01041968135052620ba0d6c25705c90626039818881030df404041978a3e15e436d83e310fe179424d8464831b00ac1c184e88307010413481830871062e0448ac68313005c2f541878112094433c417b802e05720bbc383052d05d603a83b482cf00c419981d1002e070c18b40c386f6032c06141618a420224128806506b105760128333090d050e23486a8827f009c1fa40d784ae104406b4137861a1414078412b80521e241aa8598815f02bc031801d147e0c84521411383e203d40ed87b4813b003c06c81f1018e0eac04e8371020502be14f801d14d229b4152832114e101360a18052803b018c026801d14d901e62e88992809b124c00ec04d085603ac36d846f0af20f841f7815d003a00fc1c5832706da13c41e483c30e9e29a4026842b003a00fc07586db08de15e41f083ef02ba0e2c193836d09e20f241e1874f011d013600e80790a0a10a432b804d013f28ec14f8a64809b007401f80790a0a10a4195839d073615dc026809f0b62116c3f5409f8aee1414186801d007e13f4214832b0fd6203422d82e907b9013603c85770a0a0c3400e803f09fa1104074839b06f610a432b839d027e04dc1c5809f0b6214a402683f30bfa0f742c9849708c208e404180af02260d2c36886430d9a2b643648ab9005a16743c6812b029b006c4fe412b8cb626e2057c819145a2064588404d851601342e5409f80f2206400e839b026e0e2c2bb8505061a00fc27e844101d2003c2148885027e147c10f85d3093a0b8c145809f0c2a04ac104848303ba02ba095c7d9034e09ac227411782c203da072c0e5078e068a03cc07900c5023e14f8a3e80f3085c0478a13011e29ac047807914d90316041807f147501e6062808f03f229bc03c802d003a09743658ab914ca020c25a865d0c5607944fe847f0352006c12289b70143021405040c5822e2954047c48f0dd6031408b808f02560a7c529412b8256095c52e802d053e07e451d8455096904ae00e8089072211e433c40c5822e04ac1dd407980f203120a1c2ab10fd04ae095812d853e2912095c573061a095c244802d053e07e451f81b50ede1a1c03c8691078a061c51d412984621ed203cc4f1003a00fc04483910f26059c1ac835d08e6068c1e3807908320fbc193833708b603943b6820c818b15cc00e80890722195c21180c508da0fcc1ab849f0c11045e08b80628247148412d41178af2045c0c6851f147d048614f8a12822f018c18685090af22c9414f8a68803b00744ee801d0299013617a861c806b0a84558401d80c600740048579006a149c11e8479055e0c0408b804d0be2048400780e906b619e44408549064621f41bb8379032e0edc5118a110cde283a026c04d003a11e411e8527001200d408b85f10242003c074835b0cf222041bd832310fa0ddc1bc8197115e0324119404d8af2007423c82af0a4e002401a83130b2e09c40c5804c824311e43e1817b06461c8a026c2110192165c1a9821d145a01341cf4117803a11e411e85270af20c3419d835d001e078443f85e50b16069c3d581a881bb04ac0c4409785422a4a00ec01d14ca007404ac29f1475013603d83550b3500d629385790319007601a8063003a0d14026809508fe02541a28063006a0134282836d01d2048c0d6821714aa277423081f71426025c1698a6a812f26144ba8177045502561a28063006a013404a801d00c600d4282836d068a11d40908481042e) (ReplayFast.packedGroup 6 0x26dc00380290ae60c4413c803100c617cc0298a310e020f9c11c80fa81870004534405b806218ac329833303a21cd407980c300b500a60148aa100be034a0bec311030902d60be80b4805300a4547418581d605e601d8ac28053034c0088aa1018e03d40f881cf051a09241608179015e06144f5802903ee06c43458639150a07dc014837f023e1e0c1af8450830b021426f4179818e004407a889b03561bb204ec09d158905d601883d1010607e41be83870c7215a44ee83b9146105b600c8a0682cf020c32640238032008c432859e82c7147c3584161810600440188387009618fa069c00114d9017e02f80d2829f2c3c4c4414980322632098c6150b6d0476273814e81a70d9c05b82ad01ea07c429087b101a61cc2088c30f0a4213f207dc0fb02e904061858807103502a650e89ff0d02262204cc30b03d2206a032c00114c6018c0188077000229a40b08a6c809705344db401b8be605e402940018022006c057800900c60c040258001023a04c412a81e5109a07e4375404b800e006c031805d015e0d0c14f83010a4e0074189839f147a276452281f90722225c3c987d704aa196423b82bb039e084c0d784030711006e14f82af0096006c4d6405780620e1c367869700ae0df40328ab707660d2c198840908c60b5200dc03100ee006c31f83871481006e00d8098809726b41dd8523055e00c4008807713ee006c51f8a430ae20bfc2f980530096291204cc01113ed001e0038981000e00fa03cc2a11329012e0888178800f012c0038492809729b4003c007009619d40118079002206ac4fe89b714d6204c0fc8ab9094501e6003804b004619d400888af00ba18fc1c382ff155204dc54f404b800e01e4008804b14e227f44db80990292050204cc02300ee18c437088131572007453387cb0292100c535839d036e277203cc04f002222bc01180a900f2004445783430a260b3c35f863f053e0e1c17f8099148902a60b3800900ee04041508aaa81330c3428282791556050c5464079803a09c2003c079000e29a45418023002227045018077046a204c34581d10dee06645518283153d01e60038a69000e013a02ec07f00ee26b2003c079013226dc03b801113fa012c011816107a2008c31f868b000e02a431886c7136e017453141618c621b8402983e7030a299a04cc07907bd017604c827503a205ec2cf85d100ba100c2b48a13049604ec411414980ee0406011863f0d16066203cc16100f2058c03c89bb002222bc01181ab0c7e1a2c0808ae10b4206cc0ae824b13860c244e34079802222bc28f802300ee0ba431f86e10d160b3c17f838700f2063c088816c80f3008c03b863f0d16001c0548a2700f22a1c0e883af02f60ccc07981b70496016c1bd840300ba07d40a489ec831f014c1f385f30ae2063c0bc8185152d063e02983e71536061622f83d682f313fc21a861109220b0c0ee83fe82db0664375416182c2059a0a4c0cb027605220b3c2a11391058e03f89ac82c3005c01180770c7e1a2c00380a9031e043c0e883ad075e05742cf80f30ba20ccc1bd840303ea092c3a8805d019604ec15089ef1452052644a8822821f00441508a0a81f7197c07d40db81b604940878276828f06943e882b700cd043e0878247055204940638494824b0fdc123881e82230c4443340e5848e0bb406d40bb81761f72027c2a115490046027801101ca29c2087c24306c10396008829f148d02ee3c88b02805b00b453240b784160d9c221876d016e0ab2032c08300620e1c1be886e80af00c436b83868023004400e806f002202ec2f880e9054e07841f8847905521f0c46c829b003a06ac072850b04b20d444f58aa103ee0e8402b806481cb1f0c23c85790b5e1eca037c2af14c5015e037825300ad038626087e701c1019620184790a4e15e41f6837b09a21b9c03240db81d20fdc08740bb817603940d580110af20c4415880db14d90396008857906220ac40d5849301b703a41fb81a1048e164442381490f5102ee05d8011003a2a0c1478a848177004407480ba805b020c01640bb818a02ec532802d14d502ee06280950dd600b601883870d2e1b3c1b54011802200b45334011805a06ac09280db005a06ac53180bb01ca051c5358111005a0d145368611056215d4127814b048e17cc02985dd03de163c1fd80110451051e0188083070e1b3c1fe8a30828329940048a6a81b7036c01681ab024b29a409b8111850229b206dc02d0176039406d8a6481cb00b453440bb805a06ac531809b005a277403d80310175036e0b08a6c81771974536409994c627744c08167136d00b60168089853e28f201fc29f12ed00b60bc818502da149c0bc80bb035600b4043830509b602243eb803f07220be40d1809901b5022618080890d0a023a044c147028100b60b6852702f202ec0448039005a1f5c3c983990722118423b82bb042610dc12f8403087604941ec82390dc219ac11b86f9057d00b60d580090a4e0c4c064811504f605040168253036a1a1c348816303ca0a7c56f839e8113002429381110fae022401f8793072211dc0724111822209ee186885682db02bc0bc414780f627520a0ca2702562752088c111022b01ec03b8998822306ac06483b7022209540b181b503ca22e43434111944e09ec2cd8aa8817705e418680e70086005405d80870129))) (q (q (ReplayFast.packedGroup 6 0x9dc2b881f10c0501fe0a88453043101860cf81cb0382072202dc32f02761dfa018c0010062295400080310911015e18182fd03e61f6a018c061006229a45368a630f5a018a018c12100c2039c02b898108fe009409080eb1462004c5348a6d14ce01fc0ae840d14de00c42838081041a299202bc12100c228c400580e703ae0d8c0f28a6914da03d402b8069009607140fa82050836016c08a84ed0d59018604e8061015e0aba030c09d055e0484075800b01ce003c00488190a1204bc060817d011e182c1b3852102220e4c0ea85ad06f6018408e8265022e02f410c8421045502f618e85ee80c314240758819017a15ec06f81f50fea0184069417d8a120e4444b81fe82eb2a5433d8a8a813b0a7c09080eb011e05d40738013147a02744bb848102ba018c2068787148905d6062836700b9027609080eb0016023c073800f06c601a40318a43013a0c82090c121141d05ae010886b0c45059e015801f130d037e06f899513020a8c4bb40df83f6037a0a9c1d3034904fe1c982f310321eb459681a9025e08e404d8207080a092c09f84850d45050e54c8aad140e26443538a24826315d428382670261045e17982dd105d01d603a8116825713d4325412982ca075c01b817106c6192c11382210376141c13781c4824f1fac3898296823f1ea43178218808b111402285090ffa0e9c26d82bd0fd5016e02d89de823b075428f8133100e10ba089c41101e5019611f880700ca0692087c62d0f6d04062b885f300ae00dc0eb841b030d03ee20b8257024d03ce12b83d281c303ac2bc801d01c2179a06ec165102a01b416d80e903c1013602689e281b30df439a404d81b215e4134801d13c2036402680dd104a07841f387c30806045423c899913b203ec07989cc81f703ec0bd823902e2259a079c2a913d5037607589d4809b036406e801d0a4e11e42bc804d001e220433c83a9098a179a026c11b003a149c23c8579104a07843e1844d0bca10f424d84dd02d60de402689ea81bb149c18887f681b300044ed40d3834e06a40f78132819713d445a40c9820e054a061c15f013601943e840c1871a1e6204dc0410406057c18582610135027634d869d100e067c20d81c48137140c0af81330395026614287c6811b1a6c06080dc810b02bc53d407d83aa1a6c16c823f038e0a440d3406d8952205408e831e80d30a1c132880680cb04cc403868c80c3091409940438002140c01ccb11145900ce01587b88053000452e401b8a0a010c21987ea802300bc19f400795222ac404181428003001c00d800100be023a003c0010036017c5344001800200cc014801b01860044003803907bd016e15289d68073015c17b8039061e148413f8009003a15c42f980530ede21fc3da870108e2067c1ff833700d900ce000803280af1ddc08f40338066030c00d830f005206ac031876f0a16030c014806300a617cc2b8801b000e1ddc2908701048a040430c85de805b014c2f9820d0a4211e401683f30bba1bd42d7822c8067165c061801b061e00a4008804b14c600c43b48a30805b15bc2e183ef0b19006e008801b00ae06ac014805b006600b4087405b8002015e008801b13f900ce00d8011140500c6535827914dd006e057801b012a00ca016c031005900ce532801b8052019403181ab003600cc0168a828067006c014806500c600440d58a830063148c2f98053018e07c404d80230a761264122824107fe026426d861908f61772016c51f0be6031c07a81f100ae14dc1208230804710fc29185f300a607c446a853707de151c37185dc803700b403180650052008c019801b0062015e28f85f301ea07c446a853703b615aa018c083011a2a5454f894f12a2015a00dc05b0a4600a43bb8083006215c400d82730256091404c82f70c3201842ef84610be601f4551401b805215c400889e70036021202dc029002201a40474033804600b40318065002200cc014805b011e17cc089816280b70c44158808300620214095805a810b27b417289e680b70c44158812c8047020c018802d00ca018c011809d019618fc1c3898f010600c431586530c7e1a2c0d5859f01e6288c064803b010a016a065c083011a004400c80cf1156245c48c8056813b020c01880290356026c0a482ff0c5626340e882831545026e291809a804700a4011809d0143147c2f9816301ea07c40948536813b008c041803102920d0c31581670ca627a44c7817d0b3e288a011c0290356148c011809b8be6031c07a81f10a6e09042b181de80470c4415880830062052417f8343132627b4011817d144d00b6531806500c60234041809d005a026c4a2894914d6015c533409b8a4600a40d58a690be607c404d89dd0a760d7c069402d813a019403180a114d605d401640a18a7a0c441e88031005215c400881ab0136277421880d306fe09cc518835f04da15a40b082e70c7a190c3ce87830d6e032c430409d8052019404e801100d229a204ec09d002211fc1a189dc813b0194042801108fe020c4c0805b004600ec5094069818e07c412280a080b700c43158ab900b500ce188817d01b200cc04e8373037201a20b0c37f0d8e1b44338819b0d3d034e1bf80d280cb00040328a62823f201c306810080cb0004532800100c9034e08f8661068d019606989b70022012c03240d381a6058453540d38186) (ReplayFast.packedGroup 6 0x3b60478a6881d7052450140af800202bc5168169147d02be0758169043e02ba075c001162103a6000848881cf000452a40df8b1a1654279806081a30984132830a813303444e5401586fa1674274840308c20052002c00501310366002816081af00140bc40bb800a02ea060c005038502fe0028182817b001409a40b7800a065a056c005044502a600288d88147001443440a1800a2c32040c005051101fe002883c80eb00144154059800a1ca2026c0050bd9012e0028828808b001416b4035800a20ea018c0051585009e0028104804700143e14021800a0d3a00cc00507c1005600283e48027001409c4011800a0052007c0230141002e17a8130800f1ddc166400580220004244800b0062046c02585090042013422482f3080a0b7400c83d1015a075408f88190022004c007812709c2139c406807f0ffa009c1c880bf045e01d4040803504720114029805900060014041800702de044a02cc0750096002c284801907a200c408d88190042049c406804500a60134202824b0022004c05681d5023e112417984e109ce0b740078027017e08bc01a8239046e1a9403f80810ffa0e44054823d00b1011600880190042012c01383d10a1202b40ea811f001600c408d8819024e138440684e700ea01fc04087fd07222a2c551898d043a280a01ac0c709ee165419d8602804f0044249801100320084051804b004e002c1e8850900c22064018811b024e139c022812f015a075403f880d09c2047c0408315006a2a8c54f898d154a035c5014035822214842c140278096013400c83d1103200c408d85090016008409384e70146011405681d500fe2034270844905e6047c008800f035202dc04084f70b2a0c540ce860306b6031c1c98461022a22bc01380fd006902de00c83d10096013440c8031023614240058021024e139c0518045015a075403f880d09c2112417980bd023202dc0b940bd809600641e888190062046c284800b0042049c27380a3008a02f405b8114814700c408d804b0a1202b40058021009a11240e980a30ffe09f403140bd804200641e8804b10320044018811b0285028e025800b0a1200641e88031023620640108127101a028c05e8009015a075403f84e1009a11241798011018e065433f8142817b06a400580310236012c2848021009a112420282df015a075408f84f70b2a19f429785588147002c00c83d10096142403080090062046c40c80ad0042049c27384e1009a112420282df03a6004400781030146045403183750a4604fc33e4059941626543538ab0809b016400882e3009901660258509015a07d40d481e500b204cc10280bd018e0e4c0258819022a00c40138011053e078c34a83a50c7d02f600c83d10096142405680590266081400581a903ca07d401088190062046c093839309ce1ff41bd807b03c600c4013868f0d2a2bac31f80b3008e263202cc01907a206a416282c703da012c28480ad03aa008408f8819002200c408d800b024e139c406807f0ffa165408c8143022a0e4428940218096008402c8404804300840258509015a074c131824501790166010804b0a120164180820d015f2a941528a3e80b300641e88021009614240fa8059049e079406281e30d2a018c09b889d02e90166057801314061e1c02c40bd835200842b7804b0a1202b40e988190016098c16382090b1e20342d587ea816f0d9c55040218096008409b8aa08043008455740598042282a025c04b055e0042025c04b00020162057c03101de0062025c04b00eb124c008404b803200c4025807501fe25dc00c83d10062046c385817080eb01d400c803107aa0f9c029806280eb012c51f405989120042025c29f002100861508011800229540088a63004229940a08a6910322604284800f0a420d9c09185ad136e27741bd8188804300c40008a550022298c40c89810042020c534804b08fe0d341a4404b8a12006400586310b9e28c2008ca6d00620064207802f0626000452a800f14d2012c5328521016e00444db807702f618c44c086b30299012e53680310032103c0008a550106012c4c080ff0ce628c2025c0310032103c017864b02e2075c281824700961c34535404d806203b400cc001009a0a7c03a8089015e01640268031005e006405e80c1034e08e45228031005e002c20b82eb0a9a03ca060c1d7006200bc05ec977066603ec5224019809a0a8400c40ad8016230a00cc089015e02b402c8075002615dc28384fd0c9602f44bd80190182148452740c19476031406c40bd8a0e192c00987870be228ec062837d037a25e2056c08900b2004c05680bd043e1e1c52540bd94a206045274075811201d407489f6815b0a840264075853e013202cc489009b02240578a5501120074026810b0aa602dc534404d811203a4026847f0b1202f4044801d04ea00c409e802f0c56194c31d865f0c621b1c3078691001605640b58059039e086c0d281a703ca08e403081e301f203dc283848b06321c5451b894d0826101c1d880ad00ea055205ec981009b02241b181e50c96141c28181d7001600c401780bd0c1e1a440f181f5038a092c018802f0c621b1c005800f14d628c453780630baa18dc108804c817b075c074804b94d203d402540af813a0074531409d853e007451c40898112299a040c247049e04642c885950592)) (q (ReplayFast.packedGroup 6 0x240378015003e192c01b81d706c6010c28381e5000e0a7c520801d0726009c51d400780de001c5358a6f07260a640bb401f807e2602004c30d0a122064004897713221dbc15289948013027c40c850900be048c08a8393003e028400486950c7e05141a4401b851626da004c50902460e4c0048521103200b409781e50a720d440874005800a00560018088800b0004041802f00360054018806f053e2914206806702ba283c4bb812b000900c601782a1053e291c3d68a42802b00bc00a8819053e00c200ac01b005e0d14037829f148a00c40eb812b009a016c07a8a0f002a022a018c3a509021d2c521401b805e141c325801b006602c40184033805e04dc1dd40318a0e192c017808300de0a7c4bb83330e6a0974252837d141e0e4c3e98a408037141c3258597005e08fc03282f308ba0e4c019856f0e96091c01880450176006c08d80c300de00ac37540338016018a018c74b028900be5368003068a0c840314029800600a41508a6713020974509402980062a744ca825d1451000600080388047032c018400781ce00a4011802f130629cc01e81d709aa04ac041801114f228cc53a846b000e0d8c50a81eb08220a943fd80a7010a00cc53b402f80462994014898109aa04ac0178a3714fe0df41268a19002a29f2017c4d514620ae453540298006299a011c02700b200044be4021861e1c4200ec26b0a2e08ea00cc1fd04a1000e0018a69053e000c51f40058082075c1b1804d000a07940348071072607143ca86ae802b001c02640038006018a007c4530191001e0eb80048007147c2bc8311007600843c3802900060a3c02985f3001e02dc45783db08f20054020800702b6177a00ac01d0032284c5318a6b14ca00bc00a400380420c443c38003003229b2001c03b003a008c542800314d9008e18880210082004428f857909fa00ec00e802905961e1c1c9802300be07c407a80c7042a054c3ed81bf0f6a038c2fc85fb04920644216836f079e02942af8109068203842018461150a15542868a8c80470074014839302ce0c4401080410022147c01d808b00460e84201842706f60d441d483bf0a720794016868f15820c6c542402d83261bac5354029804200ec18881d7006e1f540b8836301ea0044014802d0116059406e87f1049100b6188803b004200a401b801103ae03d4002803514d900a618887870201008601d851f0af20c4427e8001003a296c2858029005a295c04889db0042295201dc0010a3e15e418884fd0a0602bc52e403386be08ca001c0330622000c06b803b0022062c02e800503ae013c14f8046809f1bac1be8094808f26b41d78976800b00ec0d287d1034e01a40e280ab01720012019c001004200742858a5902c60aca010c00100060894244401581060052003c0ad0102138426d8020800700cc00180e90032141c1888047041e001c07580db0552175c092404780062a82019c06b00f6000c00c8577013a03040274003813a00d4074805f062200c41c980190aee141c59280030066129404b4003891e03a4188809d006a00c41c980190a0e192c2bb8b25030201e4023800300be00bc1508a9315560dfc06c81fd0c7a02ca019c0e9013a006418885770a0e2c94325833300f1006618880e9013a00d4018848f003200cc0288055018e0e4c11c805680ab0154035c0e9006a0c44018839280ab03a404e8035091e0064019805100aa015c11c81a903ca2a8415a857304d22a7a02bc07b042d0156074809d006a00640198051091e105c1688a8a80a303a401a8311006227b4028857315590146074809d006a006401980c11546012e02f8a9080670c44074809d006a00c4247808f00be031c1c98239025a105c12b803305d608dc02886a100aa262201ac0e9009601ac03b80350132075c01b805702e20d8c3ea81290376079c17b881d03b100d62b9869b006a01b407288ae80db075c01b806d02e20d8c3ea814705b601d406f407781d2141c325806b009622bc0728aa100d703a4025831100d6141c078864b00ee2644074804b062201ac28380f10c9601dc00b89c480ef036c457406b81d20274025848f025a016c03589c5115e0a3c06d406b8096005c24780e9013a016c150806b1321016e0b882390066016c175406b80d6036c2a0406b80da0a3c4574067805e18ac560844b0e0e02a2025c0e9013a019c025848f005e0c44035807f0aee141c078818100ed01fe025806700d603a404e848f005e18ac560844b0e0e01fc0498169155a02a620b82570afe0562049c48f013a00bc3158ac1012615cc5538a8f0c6e2ab2049c09d091e00bc03bc2a100ed01fe03580e90af2087c04a809d091e00bc00a86ea80ef2a4c00a8aaa80d703a404e80b50a42123c2258707025a0274247841704ae168c03186070af2205a033c04b00ce013e545809d091e00bc315888b009e0274074848f0622149c05487f7147e279c0d68aa280cf012c247809d00ce00bc3158ac1153e005431b85771545019e0578aa0809701dc145401983ae00dc4638311009a0074325817106c6141c049806b00ce041c03f804b021a0ce4149801881570804102830a80db087c2bc81d7006e0d8c3bb814b00da01fc25480a90efe051c05583e8816b15dc2838110806700bc20b80f2805701ec01581fd00660e0c31586fd016a1512018c03d0061) (q (ReplayFast.packedGroup 4 0x53c38a400b800600741c9800900de005400584f50a0e2a9c0098019001a010420680111522021c4e3400b8006002400e839300de00540058aa70032003420789a700be2872009c06f154e1094006400b802a002400e839300f6002c0d487db000601bc12482ef02ae2a9c00c800d081a003e02589c6801b01ec0b6818c801701240f581ef001601040688061039a034c17080a3001e004a001c01d072601ec024800900de0054021801b03de026c0068003001707c402488af03ca01bc012863f0d2a078c0fa807d100e01244578029144a002c5368a070d4e2ab2001c00303e222bc1c9807b00520084190400d803607bc04d81f1009208fc00682470175003611f801b03de026c0f8800900de009402480150176000c032820703de026c28e804300c2067c00681c710ea099c16f857b084a15640bf852f06f612c42f0401b803a0e4c004806f035206940e7801b048e007c1998072803f2a3c02f89c4803706940e7801d07260024037801f066601cc00d401f803a0e4c03d800900de012400a805f029e097400f815f1439007600e802701890076004806f003a017c06383330472299400f802308ba28741758a90803f017c0468a8e803b00240378025002a009c19989bd002e12bc50e862b090e194c201840d017e2a42003c001000a) (ReplayFast.packedGroup 3 0x768001000a001c004806f002a000c005806505e60034201840d081e00440078425143a141c1068a24801f0194179801d0726002403780bd14de003c00b802a80232aa405e8a22801b000400280070016000c00e8393001201bc0068a8d00be21b44e186c7002e1394520400d80020014003801d072601ec004806f004a07f41c182950d86102c34880b3032603340f2824f003d002e001801d072601ec024800900de0054005840d001a0a740c68461115e03540a7400d8092033c0ae400b8016000c0068a8d04b62aa2006c00b003a0e4c03d800900de009402483830032003c283820d0666))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19519 : (runProg 6 (evenMask 217) (s19519,get4 s19519 0) p19519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h9 h21 h29 h50 h52 h66 h77 h82 h85 h89 h98 h116
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u93 := (R u29 Z1466 29)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s19519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5036,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1180,(R (R Z7250 u34 34) u98 98),Z1180,Z1180⟩,(R Z2188 u98 98),Z3207⟩,⟨⟨(R u1 Z212 1),Z5269,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),(R (R Z7730 u58 58) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2348,Z3460⟩,⟨⟨Z489,Z5772,Z489,Z489⟩,(R u96 Z1650 96),(R u113 Z2613 113),Z3852⟩,⟨⟨Z770,(R (R (R Z6829 u34 34) u89 89) u98 98),Z770,Z770⟩,Z1993,Z2978,Z4928⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5065,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1229 96),(R (R (R Z7357 u34 34) u54 54) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2224,Z3264⟩,⟨⟨(R Z296 u66 66),Z5342,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u29 (R u21 Z1484 21) 29),(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,(R u112 Z2389 112),Z3555⟩,⟨⟨Z522,(R Z6058 u89 89),Z522,Z522⟩,Z1800,(R u113 Z2713 113),Z3881⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z6907 u34 34) u98 98),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,Z2024,(R (R Z3023 u51 51) u57 57),Z4945⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5149,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1348 82),(R (R (R Z7449 u34 34) u77 77) u98 98),(R u82 Z1348 82),(R u82 Z1348 82)⟩,Z2242,Z3327⟩,⟨⟨Z348,Z5393,Z348,Z348⟩,(R u96 Z1557 96),(R u112 Z2433 112),Z3644⟩,⟨⟨Z593,(R Z6344 u77 77),Z593,Z593⟩,(R Z1869 u116 116),Z2796,Z4745⟩,⟨⟨Z979,(R (R (R Z6996 u34 34) u54 54) u98 98),Z979,Z979⟩,(R u112 Z2065 112),(R Z3075 u58 58),Z4976⟩⟩,⟨⟨⟨Z177,Z5195,Z177,Z177⟩,⟨Z1394,(R Z7613 u54 54),Z1394,Z1394⟩,Z2295,Z3397⟩,⟨⟨Z403,Z5547,Z403,Z403⟩,(R u96 Z1606 96),(R u112 Z2477 112),Z3706⟩,⟨⟨Z676,(R (R Z6721 u34 34) u98 98),Z676,Z676⟩,(R Z1946 u34 34),(R Z2864 u54 54),Z4862⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),(R (R Z7128 u34 34) u98 98),(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,Z2133,(R Z3154 u93 93),Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5043,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R (R Z7255 u34 34) u98 98),Z1193,Z1193⟩,Z2200,Z3222⟩,⟨⟨(R u65 Z233 65),Z5273,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1445 96),(R (R Z7740 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2360 48),Z3503⟩,⟨⟨Z497,Z5819,Z497,Z497⟩,(R u96 Z1655 96),(R u113 Z2617 113),Z3859⟩,⟨⟨(R Z774 u77 77),(R (R Z6840 u34 34) u98 98),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2007,Z2988,Z4932⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5069,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),(R (R Z7361 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2229,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z308,Z5356,Z308,Z308⟩,⟨Z1519,(R (R Z7764 u34 34) u98 98),Z1519,Z1519⟩,(R u48 Z2403 48),Z3564⟩,⟨⟨(R Z538 u9 9),Z6098,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1814,(R Z2731 u85 85),Z4056⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z6933 u77 77),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,Z2028,Z3032,Z4949⟩⟩,⟨⟨⟨Z141,Z5153,Z141,Z141⟩,⟨(R Z1356 u89 89),(R (R Z7469 u54 54) u77 77),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2255 48),Z3335⟩,⟨⟨Z352,Z5401,Z352,Z352⟩,(R u96 Z1561 96),(R u112 Z2437 112),Z3663⟩,⟨⟨Z605,(R (R (R Z6495 u34 34) u89 89) u98 98),Z605,Z605⟩,(R (R Z1896 u33 33) u53 53),Z2821,Z4758⟩,⟨⟨(R Z985 u81 81),(R (R Z7000 u34 34) u98 98),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u112 Z2073 112),(R Z3103 u116 116),Z4981⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5202,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1406,(R (R (R (R Z7692 u34 34) u54 54) u89 89) u98 98),Z1406,Z1406⟩,Z2312,Z3428⟩,⟨⟨(R u65 Z441 65),Z5610,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1628 32),(R u112 Z2482 112),Z3758⟩,⟨⟨Z715,Z6748,Z715,Z715⟩,Z1958,Z2890,Z4904⟩,⟨⟨(R u82 Z1133 82),(R (R Z7133 u34 34) u98 98),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R Z2158 u34 34),Z3158,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5055,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u85 85),(R (R Z7322 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2205,Z3248⟩,⟨⟨Z263,Z5287,Z263,Z263⟩,⟨(R u96 Z1452 96),(R (R Z7746 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2375 112),Z3521⟩,⟨⟨(R Z506 u66 66),Z5858,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u113 (R u65 Z1705 65) 113),(R u52 (R u50 Z2641 50) 52),Z3873⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6845 u34 34) u58 58) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2016,(R Z2996 u114 114),Z4936⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1245 96),(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2233,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z321,Z5373,Z321,Z321⟩,⟨(R u32 (R u29 Z1523 29) 32),(R (R Z7768 u34 34) u98 98),(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,(R u48 Z2409 48),Z3613⟩,⟨⟨Z560,(R Z6192 u89 89),Z560,Z560⟩,(R u52 Z1826 52),Z2776,Z4172⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6943 u58 58) u77 77),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u48 Z2039 48),Z3043,Z4966⟩⟩,⟨⟨⟨Z156,Z5173,Z156,Z156⟩,⟨Z1370,(R Z7485 u77 77),Z1370,Z1370⟩,(R u112 Z2274 112),Z3351⟩,⟨⟨Z360,Z5406,Z360,Z360⟩,(R u32 (R u29 Z1575 29) 32),(R u48 Z2463 48),Z3670⟩,⟨⟨Z616,(R (R (R Z6551 u34 34) u54 54) u98 98),Z616,Z616⟩,Z1901,Z2829,Z4785⟩,⟨⟨(R u52 Z999 52),Z7055,(R u52 Z999 52),(R u52 Z999 52)⟩,Z2083,(R u29 Z3115 29),Z4993⟩⟩,⟨⟨⟨Z194,Z5217,Z194,Z194⟩,⟨(R Z1410 u89 89),(R (R (R Z7696 u34 34) u89 89) u98 98),(R Z1410 u89 89),(R Z1410 u89 89)⟩,Z2329,Z3439⟩,⟨⟨Z471,Z5666,Z471,Z471⟩,(R u32 Z1642 32),(R u113 Z2511 113),Z3762⟩,⟨⟨(R Z720 u77 77),Z6766,(R Z720 u77 77),(R Z720 u77 77)⟩,Z1970,(R u113 Z2924 113),Z4914⟩,⟨⟨(R u82 Z1140 82),(R Z7153 u54 54),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2166,(R (R Z3184 u54 54) u58 58),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1215 32),(R Z7351 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2217,Z3252⟩,⟨⟨Z289,Z5304,Z289,Z289⟩,⟨(R u29 (R u21 Z1474 21) 29),(R (R (R Z7751 u34 34) u58 58) u98 98),(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,(R u112 Z2385 112),Z3528⟩,⟨⟨(R Z511 u66 66),(R (R Z5991 u34 34) u98 98),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1789 u33 33) u51 51),(R u52 Z2647 52),Z3877⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6891 u34 34) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2020,Z3005,Z4940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R (R (R Z7444 u34 34) u77 77) u98 98),Z1307,Z1307⟩,Z2238,Z3321⟩,⟨⟨Z340,Z5377,Z340,Z340⟩,(R u32 Z1533 32),(R u112 Z2429 112),Z3617⟩,⟨⟨Z564,Z6290,Z564,Z564⟩,(R (R Z1865 u98 98) u116 116),(R Z2783 u114 114),Z4733⟩,⟨⟨Z968,(R Z6988 u89 89),Z968,Z968⟩,(R u48 Z2050 48),Z3048,Z4971⟩⟩,⟨⟨⟨Z163,Z5184,Z163,Z163⟩,⟨Z1377,(R (R (R Z7592 u34 34) u54 54) u98 98),Z1377,Z1377⟩,(R u112 Z2281 112),Z3388⟩,⟨⟨Z380,Z5543,Z380,Z380⟩,(R u32 Z1581 32),(R u112 Z2472 112),Z3699⟩,⟨⟨(R u29 Z634 29),Z6602,(R u29 Z634 29),(R u29 Z634 29)⟩,Z1920,Z2835,Z4797⟩,⟨⟨Z1021,(R (R (R Z7072 u34 34) u77 77) u98 98),Z1021,Z1021⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3143,Z4997⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5237,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1419 32),(R Z7703 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2338,Z3452⟩,⟨⟨(R Z483 u9 9),Z5764,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u96 Z1646 96),(R u113 Z2516 113),Z3823⟩,⟨⟨Z741,(R (R Z6788 u54 54) u77 77),Z741,Z741⟩,(R Z1976 u98 98),(R u113 Z2936 113),Z4923⟩,⟨⟨(R u21 Z1161 21),(R Z7216 u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2178,Z3192,Z5032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1181,(R (R (R Z7252 u34 34) u54 54) u98 98),Z1181,Z1181⟩,Z2189,Z3208⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z5270,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1432 32),(R (R (R Z7736 u34 34) u54 54) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2349 48),Z3467⟩,⟨⟨Z491,Z5775,Z491,Z491⟩,(R u96 Z1652 96),(R u113 Z2614 113),Z3854⟩,⟨⟨(R Z771 u77 77),(R Z6830 u89 89),(R Z771 u77 77),(R Z771 u77 77)⟩,Z1996,Z2979,Z4929⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5066,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1232 96),(R (R Z7358 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2226,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z298 u66 66),Z5344,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u29 Z1485 29),(R (R (R Z7761 u34 34) u54 54) u98 98),(R u29 Z1485 29),(R u29 Z1485 29)⟩,(R u112 Z2390 112),Z3559⟩,⟨⟨Z531,(R Z6060 u89 89),Z531,Z531⟩,Z1808,(R u113 Z2718 113),Z3882⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z6912 u54 54),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,Z2025,(R (R Z3025 u51 51) u57 57),Z4946⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5150,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1350 82),(R (R (R (R Z7450 u34 34) u58 58) u77 77) u98 98),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u48 Z2243 48),Z3328⟩,⟨⟨Z349,Z5394,Z349,Z349⟩,(R u96 Z1558 96),(R u112 Z2434 112),Z3645⟩,⟨⟨Z594,Z6446,Z594,Z594⟩,(R (R Z1870 u98 98) u116 116),(R (R Z2810 u51 51) u53 53),Z4749⟩,⟨⟨Z980,(R (R Z6997 u34 34) u98 98),Z980,Z980⟩,(R u112 Z2067 112),Z3081,Z4977⟩⟩,⟨⟨⟨Z184,Z5196,Z184,Z184⟩,⟨Z1395,(R (R (R Z7688 u34 34) u89 89) u98 98),Z1395,Z1395⟩,Z2300,Z3417⟩,⟨⟨Z404,Z5548,Z404,Z404⟩,(R u96 Z1607 96),(R u112 Z2478 112),Z3708⟩,⟨⟨Z692,Z6732,Z692,Z692⟩,(R (R Z1950 u34 34) u54 54),Z2870,Z4864⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z7129 u34 34) u98 98),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2134,(R Z3155 u93 93),Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5044,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,(R (R Z7256 u34 34) u98 98),Z1194,Z1194⟩,Z2202,Z3234⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5274,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1446 96),(R (R (R Z7743 u34 34) u54 54) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2361 48),Z3505⟩,⟨⟨Z498,Z5833,Z498,Z498⟩,(R u96 Z1658 96),(R Z2626 u116 116),Z3861⟩,⟨⟨Z775,(R (R Z6841 u34 34) u98 98),Z775,Z775⟩,Z2010,Z2991,Z4933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5070,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),(R Z7395 u58 58),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2230,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z309,Z5357,Z309,Z309⟩,⟨(R u32 (R u29 Z1520 29) 32),(R (R Z7765 u34 34) u98 98),(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,(R u48 Z2404 48),Z3566⟩,⟨⟨Z544,(R Z6174 u77 77),Z544,Z544⟩,Z1815,Z2762,Z4060⟩,⟨⟨Z936,(R (R Z6935 u77 77) u89 89),Z936,Z936⟩,Z2029,Z3035,Z4950⟩⟩,⟨⟨⟨Z152,Z5155,Z152,Z152⟩,⟨Z1360,(R (R Z7479 u54 54) u77 77),Z1360,Z1360⟩,(R u48 Z2261 48),Z3337⟩,⟨⟨Z353,Z5403,Z353,Z353⟩,Z1572,(R u48 Z2457 48),Z3665⟩,⟨⟨Z612,(R (R (R Z6496 u34 34) u89 89) u98 98),Z612,Z612⟩,(R (R Z1897 u33 33) u53 53),Z2822,Z4763⟩,⟨⟨(R Z986 u81 81),(R (R Z7028 u54 54) u58 58),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u112 Z2074 112),(R Z3104 u116 116),Z4983⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5203,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1407 u89 89),(R (R (R Z7693 u34 34) u89 89) u98 98),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2313,Z3430⟩,⟨⟨(R u65 Z447 65),Z5611,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1636 32),(R u112 Z2483 112),Z3759⟩,⟨⟨Z716,(R Z6753 u89 89),Z716,Z716⟩,Z1959,(R Z2891 u116 116),Z4905⟩,⟨⟨(R u82 Z1134 82),(R (R (R Z7134 u34 34) u58 58) u98 98),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R (R Z2161 u34 34) u58 58),(R (R Z3180 u54 54) u58 58),Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5057,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u85 85),(R (R (R Z7343 u34 34) u89 89) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2207,Z3249⟩,⟨⟨Z276,Z5293,Z276,Z276⟩,⟨(R u96 Z1456 96),(R (R Z7747 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z3522⟩,⟨⟨(R Z507 u66 66),Z5883,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1765,(R u52 (R u50 Z2642 50) 52),Z3874⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6846 u34 34) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2017,(R Z2997 u114 114),Z4937⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5080,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1247 96),(R (R Z7435 u77 77) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2235,Z3317⟩,⟨⟨Z323,Z5374,Z323,Z323⟩,⟨(R u32 Z1530 32),(R Z7825 u54 54),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2410 48),Z3614⟩,⟨⟨Z561,(R (R Z6196 u34 34) u98 98),Z561,Z561⟩,(R u52 Z1828 52),Z2780,Z4236⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6960 u89 89),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u48 Z2041 48),Z3044,Z4967⟩⟩,⟨⟨⟨Z158,Z5174,Z158,Z158⟩,⟨Z1374,(R (R Z7486 u58 58) u77 77),Z1374,Z1374⟩,(R u112 Z2275 112),Z3352⟩,⟨⟨Z377,Z5413,Z377,Z377⟩,(R u32 (R u29 Z1576 29) 32),(R u48 Z2466 48),Z3672⟩,⟨⟨Z617,(R (R (R Z6558 u34 34) u58 58) u98 98),Z617,Z617⟩,Z1912,Z2830,Z4789⟩,⟨⟨(R u82 Z1016 82),(R Z7057 u89 89),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2084,(R u29 Z3121 29),Z4994⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5223,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1412 u89 89),(R Z7697 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,Z2332,Z3443⟩,⟨⟨Z472,Z5667,Z472,Z472⟩,(R u96 Z1643 96),(R u113 Z2512 113),Z3763⟩,⟨⟨(R Z721 u77 77),(R (R Z6769 u34 34) u98 98),(R Z721 u77 77),(R Z721 u77 77)⟩,(R Z1971 u98 98),(R u113 Z2927 113),Z4916⟩,⟨⟨(R Z1145 u85 85),(R (R Z7178 u34 34) u98 98),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2168,Z3189,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5061,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1218 32),(R (R Z7353 u34 34) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2218,Z3260⟩,⟨⟨Z293,Z5305,Z293,Z293⟩,⟨(R u29 Z1476 29),(R (R Z7752 u34 34) u98 98),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u112 Z2386 112),Z3530⟩,⟨⟨Z512,Z6035,Z512,Z512⟩,(R (R Z1791 u33 33) u51 51),(R u52 Z2648 52),Z3878⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6893,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2021,Z3006,Z4942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5097,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1328 u18 18),(R (R (R Z7445 u34 34) u77 77) u98 98),(R Z1328 u18 18),(R Z1328 u18 18)⟩,Z2239,Z3323⟩,⟨⟨Z341,Z5378,Z341,Z341⟩,(R u32 Z1534 32),(R u112 Z2430 112),Z3618⟩,⟨⟨Z565,(R (R (R Z6310 u34 34) u77 77) u98 98),Z565,Z565⟩,(R Z1866 u98 98),(R Z2785 u114 114),Z4734⟩,⟨⟨Z969,(R (R Z6992 u34 34) u98 98),Z969,Z969⟩,(R u112 Z2058 112),Z3049,Z4972⟩⟩,⟨⟨⟨Z164,Z5185,Z164,Z164⟩,⟨Z1379,(R (R Z7593 u34 34) u98 98),Z1379,Z1379⟩,(R u112 Z2285 112),Z3390⟩,⟨⟨Z382,Z5544,Z382,Z382⟩,(R u96 Z1603 96),(R u112 Z2473 112),Z3701⟩,⟨⟨(R u29 Z638 29),(R Z6686 u54 54),(R u29 Z638 29),(R u29 Z638 29)⟩,Z1922,Z2836,Z4816⟩,⟨⟨(R u82 Z1027 82),(R (R Z7097 u34 34) u98 98),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z2110,Z3145,Z4999⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5242,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1420 32),(R Z7704 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2343 u77 77),Z3454⟩,⟨⟨(R Z484 u9 9),Z5768,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1647 96),(R u113 Z2518 113),Z3824⟩,⟨⟨Z742,(R Z6792 u77 77),Z742,Z742⟩,Z1977,(R Z2942 u89 89),Z4924⟩,⟨⟨(R u21 Z1162 21),(R (R Z7217 u34 34) u98 98),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2181,Z3193,Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5040,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1191,(R (R Z7253 u34 34) u98 98),Z1191,Z1191⟩,Z2193,Z3210⟩,⟨⟨(R u65 Z221 65),Z5271,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1440 96),(R (R (R Z7738 u34 34) u58 58) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2351 48),Z3500⟩,⟨⟨Z492,Z5776,Z492,Z492⟩,(R u96 Z1653 96),(R u113 Z2615 113),Z3855⟩,⟨⟨(R Z772 u77 77),(R Z6835 u89 89),(R Z772 u77 77),(R Z772 u77 77)⟩,Z2004,Z2984,Z4930⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5067,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1235 96),(R (R (R Z7359 u34 34) u58 58) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2227,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z299 u66 66),Z5353,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u29 (R u21 Z1486 21) 29),(R (R (R Z7762 u34 34) u54 54) u98 98),(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,Z2401,Z3560⟩,⟨⟨(R Z533 u9 9),(R (R Z6062 u34 34) u98 98),(R Z533 u9 9),(R Z533 u9 9)⟩,Z1812,(R u113 Z2719 113),Z3885⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z6916,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,Z2026,Z3030,Z4947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5151,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1351 82),(R (R (R Z7451 u34 34) u77 77) u98 98),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u48 Z2249 48),Z3331⟩,⟨⟨Z350,Z5395,Z350,Z350⟩,(R u96 Z1559 96),(R u112 Z2435 112),Z3649⟩,⟨⟨Z595,(R (R (R Z6493 u34 34) u89 89) u98 98),Z595,Z595⟩,Z1871,(R (R Z2813 u51 51) u53 53),Z4751⟩,⟨⟨(R Z983 u81 81),(R (R (R Z6998 u34 34) u58 58) u98 98),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u112 Z2070 112),(R Z3100 u116 116),Z4978⟩⟩,⟨⟨⟨Z187,Z5198,Z187,Z187⟩,⟨Z1403,(R (R (R Z7689 u34 34) u89 89) u98 98),Z1403,Z1403⟩,Z2308,Z3424⟩,⟨⟨Z405,Z5582,Z405,Z405⟩,(R u96 Z1608 96),(R u112 Z2480 112),Z3710⟩,⟨⟨Z693,Z6735,Z693,Z693⟩,Z1953,Z2876,Z4885⟩,⟨⟨Z1095,(R (R Z7130 u34 34) u98 98),Z1095,Z1095⟩,Z2135,(R Z3156 u93 93),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5046,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u85 85),(R Z7273 u54 54),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2203,Z3235⟩,⟨⟨Z247,Z5275,Z247,Z247⟩,⟨(R u96 Z1450 96),(R (R Z7744 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2362 48),Z3506⟩,⟨⟨Z501,Z5839,Z501,Z501⟩,(R u113 (R u65 Z1701 65) 113),(R u52 (R u50 Z2639 50) 52),Z3866⟩,⟨⟨Z777,(R (R (R Z6843 u34 34) u54 54) u98 98),Z777,Z777⟩,Z2014,(R Z2993 u114 114),Z4934⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5071,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1242 96),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2231,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z310,Z5358,Z310,Z310⟩,⟨(R u32 (R u29 Z1521 29) 32),(R (R (R Z7766 u34 34) u58 58) u98 98),(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,(R u48 Z2406 48),Z3572⟩,⟨⟨Z548,(R Z6176 u77 77),Z548,Z548⟩,Z1817,Z2774,Z4068⟩,⟨⟨(R Z957 u17 17),(R (R (R Z6936 u34 34) u77 77) u98 98),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u48 Z2035 48),Z3037,Z4951⟩⟩,⟨⟨⟨Z153,Z5160,Z153,Z153⟩,⟨Z1363,(R (R (R Z7480 u54 54) u58 58) u77 77),Z1363,Z1363⟩,(R u112 Z2269 112),Z3339⟩,⟨⟨Z354,Z5404,Z354,Z354⟩,(R u32 (R u29 Z1573 29) 32),(R u48 Z2458 48),Z3666⟩,⟨⟨Z613,(R Z6527 u89 89),Z613,Z613⟩,Z1899,Z2823,Z4774⟩,⟨⟨(R Z988 u81 81),(R (R Z7043 u34 34) u98 98),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u112 Z2076 112),Z3105,Z4985⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5205,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1408 u89 89),(R (R (R (R Z7694 u34 34) u58 58) u89 89) u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2326,Z3434⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5612,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,(R u32 Z1638 32),(R u112 Z2485 112),Z3760⟩,⟨⟨(R Z718 u77 77),(R (R Z6754 u34 34) u98 98),(R Z718 u77 77),(R Z718 u77 77)⟩,Z1960,(R Z2892 u116 116),Z4907⟩,⟨⟨(R u82 Z1138 82),(R (R Z7135 u34 34) u98 98),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R (R Z2162 u34 34) u58 58),(R Z3181 u58 58),Z5019⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5058,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1200 u85 85),(R Z7344 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2208,Z3250⟩,⟨⟨Z281,Z5298,Z281,Z281⟩,⟨(R u96 Z1457 96),(R (R (R Z7749 u34 34) u54 54) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z3524⟩,⟨⟨(R Z509 u66 66),Z5887,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1786 u33 33) u51 51),(R u52 Z2645 52),Z3875⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6847 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2018,(R Z2998 u114 114),Z4938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5081,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z7436 u77 77) u89 89),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2236,Z3319⟩,⟨⟨Z326,Z5375,Z326,Z326⟩,(R u32 Z1531 32),(R u48 Z2411 48),Z3615⟩,⟨⟨Z562,Z6230,Z562,Z562⟩,Z1851,(R Z2781 u114 114),Z4276⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z6961 u34 34) u98 98),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u48 Z2045 48),Z3046,Z4969⟩⟩,⟨⟨⟨Z159,Z5179,Z159,Z159⟩,⟨Z1375,(R (R (R Z7578 u34 34) u89 89) u98 98),Z1375,Z1375⟩,(R u112 Z2279 112),Z3384⟩,⟨⟨Z378,Z5511,Z378,Z378⟩,(R u32 Z1579 32),(R u48 Z2467 48),Z3675⟩,⟨⟨(R u29 Z621 29),(R (R Z6566 u34 34) u98 98),(R u29 Z621 29),(R u29 Z621 29)⟩,Z1918,Z2833,Z4791⟩,⟨⟨(R u82 Z1017 82),(R (R Z7058 u34 34) u98 98),(R u82 Z1017 82),(R u82 Z1017 82)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3133,Z4995⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5225,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1413,(R (R Z7700 u54 54) u89 89),Z1413,Z1413⟩,Z2333,Z3446⟩,⟨⟨Z475,Z5669,Z475,Z475⟩,(R u96 Z1644 96),(R u113 Z2513 113),Z3820⟩,⟨⟨Z724,(R (R Z6782 u77 77) u89 89),Z724,Z724⟩,(R Z1972 u98 98),(R u113 Z2930 113),Z4921⟩,⟨⟨Z1148,(R Z7189 u77 77),Z1148,Z1148⟩,Z2169,Z3190,Z5030⟩⟩⟩,⟨⟨⟨⟨Z88,Z5063,Z88,Z88⟩,⟨(R u32 Z1219 32),(R (R Z7354 u34 34) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2219,Z3261⟩,⟨⟨(R Z294 u66 66),Z5306,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u29 (R u21 Z1477 21) 29),(R (R Z7753 u34 34) u98 98),(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,(R u112 Z2387 112),Z3531⟩,⟨⟨Z518,(R Z6042 u77 77),Z518,Z518⟩,Z1796,(R u113 Z2708 113),Z3879⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6902 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2022,Z3009,Z4943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5122,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1333 u18 18) u58 58),(R (R (R Z7446 u34 34) u77 77) u98 98),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,Z2240,Z3325⟩,⟨⟨Z346,Z5379,Z346,Z346⟩,(R u32 Z1535 32),(R u112 Z2431 112),Z3619⟩,⟨⟨Z567,(R (R (R Z6311 u34 34) u77 77) u98 98),Z567,Z567⟩,(R (R Z1867 u98 98) u116 116),Z2787,Z4741⟩,⟨⟨Z970,(R (R Z6993 u34 34) u98 98),Z970,Z970⟩,(R u112 Z2061 112),Z3050,Z4973⟩⟩,⟨⟨⟨Z165,Z5186,Z165,Z165⟩,⟨Z1380,(R (R (R Z7594 u34 34) u58 58) u98 98),Z1380,Z1380⟩,(R u112 Z2286 112),Z3394⟩,⟨⟨Z392,Z5545,Z392,Z392⟩,(R u96 Z1604 96),(R u112 Z2474 112),Z3703⟩,⟨⟨(R Z640 u9 9),Z6715,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1923,Z2839,Z4860⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z7118 u34 34) u89 89) u98 98),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2130,Z3152,Z5001⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5253,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1425 32),(R (R Z7725 u54 54) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2344 u77 77),Z3455⟩,⟨⟨Z486,Z5770,Z486,Z486⟩,(R u96 Z1648 96),(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3825⟩,⟨⟨Z747,(R Z6807 u89 89),Z747,Z747⟩,Z1989,Z2973,Z4925⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z7238 u34 34) u89 89) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2183 u98 98),Z3201,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5042,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1192,(R (R (R Z7254 u34 34) u58 58) u98 98),Z1192,Z1192⟩,Z2198,Z3211⟩,⟨⟨(R u65 Z227 65),Z5272,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1444 96),(R (R Z7739 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2359 48),Z3501⟩,⟨⟨Z495,Z5784,Z495,Z495⟩,(R u96 Z1654 96),(R u113 Z2616 113),Z3856⟩,⟨⟨(R Z773 u77 77),(R (R Z6839 u34 34) u98 98),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2006,Z2985,Z4931⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5068,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),(R (R Z7360 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2228,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z300,Z5355,Z300,Z300⟩,⟨(R u29 Z1489 29),(R (R (R Z7763 u34 34) u58 58) u98 98),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u48 Z2402 48),Z3561⟩,⟨⟨(R Z536 u9 9),(R (R Z6064 u34 34) u98 98),(R Z536 u9 9),(R Z536 u9 9)⟩,Z1813,(R u113 Z2724 113),Z3886⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R Z6922 u34 34) u98 98),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,Z2027,Z3031,Z4948⟩⟩,⟨⟨⟨Z139,Z5152,Z139,Z139⟩,⟨(R u82 Z1353 82),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R u48 Z2254 48),Z3333⟩,⟨⟨Z351,Z5397,Z351,Z351⟩,(R u96 Z1560 96),(R u112 Z2436 112),Z3651⟩,⟨⟨Z600,(R (R (R Z6494 u34 34) u89 89) u98 98),Z600,Z600⟩,(R (R Z1894 u33 33) u53 53),Z2818,Z4752⟩,⟨⟨(R Z984 u81 81),(R (R Z6999 u34 34) u98 98),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u112 Z2071 112),Z3101,Z4979⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5201,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1404,(R (R (R Z7690 u34 34) u89 89) u98 98),Z1404,Z1404⟩,Z2310,Z3427⟩,⟨⟨(R u65 Z434 65),Z5588,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1624 u93 93),(R u112 Z2481 112),Z3756⟩,⟨⟨Z697,(R (R Z6738 u34 34) u98 98),Z697,Z697⟩,Z1954,(R Z2887 u116 116),Z4899⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R (R (R Z7132 u34 34) u54 54) u98 98),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,Z2136,(R Z3157 u93 93),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5052,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),(R (R (R Z7297 u34 34) u77 77) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2204,Z3236⟩,⟨⟨Z262,Z5280,Z262,Z262⟩,⟨(R u96 Z1451 96),(R (R (R Z7745 u34 34) u58 58) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2364 48),Z3519⟩,⟨⟨Z504,Z5848,Z504,Z504⟩,(R u113 (R u65 Z1704 65) 113),(R u52 (R u50 Z2640 50) 52),Z3868⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6844 u34 34) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2015,(R Z2994 u114 114),Z4935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5072,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1244 96),(R Z7422 u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2232,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z320,Z5360,Z320,Z320⟩,⟨(R u32 (R u29 Z1522 29) 32),(R (R (R Z7767 u34 34) u58 58) u98 98),(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,(R u48 Z2407 48),Z3589⟩,⟨⟨Z559,(R Z6190 u89 89),Z559,Z559⟩,Z1818,Z2775,Z4124⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6938 u77 77),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u48 Z2038 48),Z3042,Z4956⟩⟩,⟨⟨⟨Z154,Z5168,Z154,Z154⟩,⟨Z1368,(R (R Z7482 u54 54) u77 77),Z1368,Z1368⟩,(R u112 Z2273 112),Z3341⟩,⟨⟨Z359,Z5405,Z359,Z359⟩,(R u32 (R u29 Z1574 29) 32),(R u48 Z2461 48),Z3668⟩,⟨⟨Z614,(R (R (R Z6549 u34 34) u54 54) u98 98),Z614,Z614⟩,Z1900,Z2827,Z4779⟩,⟨⟨Z989,(R Z7053 u77 77),Z989,Z989⟩,Z2079,(R u29 Z3109 29),Z4992⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5212,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1409 u89 89),(R (R (R Z7695 u34 34) u89 89) u98 98),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2327,Z3437⟩,⟨⟨Z459,Z5665,Z459,Z459⟩,(R u32 Z1640 32),(R u112 Z2487 112),Z3761⟩,⟨⟨(R Z719 u77 77),(R Z6764 u77 77),(R Z719 u77 77),(R Z719 u77 77)⟩,Z1966,(R u113 Z2921 113),Z4911⟩,⟨⟨(R u82 Z1139 82),(R (R Z7136 u34 34) u98 98),(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2165,(R Z3182 u54 54),Z5020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5059,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1209 32),(R (R Z7350 u58 58) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2209,Z3251⟩,⟨⟨Z282,Z5303,Z282,Z282⟩,⟨(R u96 Z1458 96),(R (R Z7750 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z3525⟩,⟨⟨(R Z510 u66 66),(R (R Z5989 u34 34) u98 98),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1788 u33 33) u51 51),(R u52 Z2646 52),Z3876⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6864 u54 54),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2019,Z2999,Z4939⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5082,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7442 u77 77) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2237,Z3320⟩,⟨⟨Z333,Z5376,Z333,Z333⟩,(R u32 Z1532 32),(R u112 Z2428 112),Z3616⟩,⟨⟨Z563,(R Z6274 u54 54),Z563,Z563⟩,Z1853,(R Z2782 u114 114),Z4384⟩,⟨⟨Z967,(R (R (R Z6982 u34 34) u89 89) u98 98),Z967,Z967⟩,(R u48 Z2048 48),Z3047,Z4970⟩⟩,⟨⟨⟨Z161,Z5183,Z161,Z161⟩,⟨Z1376,(R (R Z7589 u34 34) u98 98),Z1376,Z1376⟩,(R u112 Z2280 112),Z3385⟩,⟨⟨Z379,Z5542,Z379,Z379⟩,(R u32 Z1580 32),(R u48 Z2471 48),Z3677⟩,⟨⟨(R u29 Z628 29),Z6598,(R u29 Z628 29),(R u29 Z628 29)⟩,Z1919,Z2834,Z4793⟩,⟨⟨(R u82 Z1018 82),(R (R Z7071 u77 77) u89 89),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3139,Z4996⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5230,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1414 32),(R (R Z7702 u58 58) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2335,Z3451⟩,⟨⟨(R Z480 u9 9),Z5761,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u96 Z1645 96),(R u113 Z2515 113),Z3821⟩,⟨⟨Z735,(R (R (R Z6783 u34 34) u77 77) u98 98),Z735,Z735⟩,Z1974,(R u113 Z2933 113),Z4922⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z7192 u34 34) u77 77) u98 98),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2172,Z3191,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5064,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1221 32),(R (R Z7355 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2223,Z3262⟩,⟨⟨(R Z295 u66 66),Z5330,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u29 (R u21 Z1483 21) 29),(R (R (R Z7759 u34 34) u54 54) u98 98),(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,(R u112 Z2388 112),Z3533⟩,⟨⟨Z519,(R Z6044 u77 77),Z519,Z519⟩,Z1798,(R u113 Z2712 113),Z3880⟩,⟨⟨(R u82 Z920 82),(R Z6906 u89 89),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2023,Z3018,Z4944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5133,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1347 82),(R (R (R (R Z7448 u34 34) u54 54) u77 77) u98 98),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2241,Z3326⟩,⟨⟨Z347,Z5380,Z347,Z347⟩,(R u96 Z1556 96),(R u112 Z2432 112),Z3620⟩,⟨⟨Z591,(R (R (R Z6312 u34 34) u77 77) u98 98),Z591,Z591⟩,(R (R Z1868 u98 98) u116 116),Z2795,Z4743⟩,⟨⟨Z971,(R (R Z6994 u34 34) u98 98),Z971,Z971⟩,(R u112 Z2064 112),Z3051,Z4974⟩⟩,⟨⟨⟨Z173,Z5188,Z173,Z173⟩,⟨Z1383,(R (R Z7595 u34 34) u98 98),Z1383,Z1383⟩,(R u112 Z2287 112),Z3395⟩,⟨⟨Z401,Z5546,Z401,Z401⟩,(R u96 Z1605 96),(R u112 Z2476 112),Z3704⟩,⟨⟨Z671,(R Z6720 u89 89),Z671,Z671⟩,Z1924,Z2840,Z4861⟩,⟨⟨(R Z1040 u116 116),(R Z7127 u89 89),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2131,(R Z3153 u93 93),Z5012⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5268,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1426 32),(R Z7728 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2345 u77 77),Z3456⟩,⟨⟨Z488,Z5771,Z488,Z488⟩,(R u96 Z1649 96),(R u113 Z2612 113),Z3829⟩,⟨⟨Z749,(R (R Z6808 u34 34) u98 98),Z749,Z749⟩,Z1990,Z2976,Z4927⟩,⟨⟨Z1167,(R (R Z7249 u34 34) u98 98),Z1167,Z1167⟩,(R Z2184 u98 98),Z3206,Z5035⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19519 ok19519)
