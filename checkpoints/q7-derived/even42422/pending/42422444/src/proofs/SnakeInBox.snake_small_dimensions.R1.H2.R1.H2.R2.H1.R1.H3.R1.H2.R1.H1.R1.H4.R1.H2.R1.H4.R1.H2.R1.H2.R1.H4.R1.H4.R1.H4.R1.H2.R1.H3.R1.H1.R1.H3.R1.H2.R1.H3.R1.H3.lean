import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 130855977467986) (lf 57349)) (node (lf 127004935774343) (lf 6715425577628246376478) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486237360290619402) (lf 141297177165844) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129722466349) (lf 6124985643284297842702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 614411) (lf 7379382255796850196496) (lf 614411) (lf 614411)) (node (lf 105015105872015) (lf 7896134299634698403884) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 1107996569813041226) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 738671709997269012) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316511015049) (lf 6715326495137909162008) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639541) (lf 9371909862027747311674) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 8781316786604770230280) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 8781541981979301953572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107160587) (lf 9297870667660967264284) (lf 6107160587) (lf 6107160587)) (node (lf 9371806279240076607646) (lf 1107974028146950152) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 7305577262904345001996) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 1098989367538040882) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3514795) (lf 16778215532) (lf 73735)) (node (lf 92919941079177) (lf 7527109338470707314718) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 909818394999078950) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452495) (lf 9002749776382260445198) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 80999653353768227677749252) (lf 7526983229984559317008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879653521) (lf 7600977388355065577518) (lf 11879653521) (lf 11879653521)) (node (lf 981902380739747986) (lf 17248993398) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372063017957162926262) (lf 1107966880112853012) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29139004465157) (lf 7895963151853741735960) (lf 29139004465157) (lf 29139004465157)) (node (lf 8254890043) (lf 9372081008709192351820) (lf 8254890043) (lf 8254890043)) (node (lf 16711884953) (lf 7305658325498614562824) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 11006738468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846764701413179532) (lf 8043600157037493141532) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1515681) (lf 17248124940) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 8781388846397831544844) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 135247849947186) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 12550791307) (lf 7600977379558972555294) (lf 12550791307) (lf 12550791307)) (node (lf 131405666967755) (lf 141300800766002) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662547) (lf 7748524301755060109326) (lf 16443662547) (lf 16443662547))) (node (node (lf 17043571204103) (lf 7379517363785671557136) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593222676) (lf 9372026952319524274228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 5239505895649074839560) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827377979451) (lf 9932996628) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117110136348821) (lf 8043600154838469885976) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 9372026971011221946454) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 909801898767892488) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 11140481062) (lf 3227907) (lf 3227907))) (node (node (lf 999903581619609742) (lf 9298122869240100470812) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468216364308684806) (lf 141296774037518) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1810593) (lf 1098955282677383180) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 9076743949046417866822) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 9372026940224896368670) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 108862456561734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576181) (lf 9530343438) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113811198828687) (lf 9371927853336512643088) (lf 113811198828687) (lf 113811198828687)) (node (lf 7986405427) (lf 9298140897932261146678) (lf 7986405427) (lf 7986405427)) (node (lf 135804250415315) (lf 639585917232857096) (lf 135804250415315) (lf 135804250415315)) (node (lf 138004481663163) (lf 8781397866791225835556) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 725157614459142152) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 9224443968341068857352) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 1071947978162143270) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 7822176178857304195102) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1157562552718147598) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9076743917160580661260) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 9076743951245441122378) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1071972167417954386) (lf 1138823)) (node (lf 819750800968704134) (lf 8043591150937750011934) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129207314800843) (lf 1157562553120800788) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 7748299121773691174926) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171595) (lf 9150269686876188377104) (lf 1171595) (lf 1171595)) (node (lf 3288719405) (lf 9372080991117006307372) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 17248698450) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775440087) (lf 747678905359712276) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7674566190327676371080) (lf 7600770210677578252312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 6125057697579801018376) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 7748542328248197529636) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1270064574955225098) (lf 6862963500321660567580) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1056829) (lf 666609719321985036) (lf 1056829) (lf 1056829)) (node (lf 8523604055) (lf 666609717912698892) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 115455969345586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3260783) (lf 135256305746036) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 8043618172535514284062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432077) (lf 11141390374) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017710) (lf 7453232281387094294542) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95118293049483) (lf 6715371526736136437776) (lf 95118293049483) (lf 95118293049483)) (node (lf 168228903354419) (lf 9298086850338686091310) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 141303216980076) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 9002902902068126203924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836931263069331460) (lf 7379481339386699038744) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16845873339) (lf 9298122896727891165262) (lf 16845873339) (lf 16845873339)) (node (lf 8255152219) (lf 8781397851398063046664) (lf 8255152219) (lf 8255152219)) (node (lf 1056895) (lf 137449960325156) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615890572) (lf 7822257242551085383708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105505) (lf 1098966829160628236) (lf 2105505) (lf 2105505)) (node (lf 1056861) (lf 747674507313201164) (lf 1056861) (lf 1056861)) (node (lf 3309863) (lf 1108019656671526962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (node (lf 128654538801290) (lf 8043708244528061857822) (lf 128654538801290) (lf 128654538801290)) (node (lf 131405666967695) (lf 1056818) (lf 131405666967695) (lf 131405666967695)) (node (lf 1126035163149394130) (lf 111060204470286) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 25840603750411) (lf 7600896307069098344464) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915996881045) (lf 9297996782744185028662) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 630578717978099720) (lf 14832803989) (lf 14832803989)) (node (lf 1702428837122097210) (lf 137448886583316) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 954862087519248530) (lf 7600896311467144855576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091067) (lf 9298276025712291807322) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 945830695786921992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 8781541983078813581350) (lf 3293443) (lf 3293443))) (node (node (lf 270361) (lf 9298140883638609985564) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 1157536164438687758) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 108861046964236) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 134153707094086) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049777679) (lf 7896026211044618059816) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 1107994370789785670) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664330421) (lf 137448483930126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7600842271574581174410) (lf 5829873772398985314328) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802505322663) (lf 9372026953419035902006) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 78074452492296) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034554964132026) (lf 891802890870865956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 119309428007049) (lf 6420178592157042720796) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341871) (lf 747686057956655112) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 5460875833932270125068) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 9076897053841562697766) (lf 3211535) (lf 3211535))) (node (node (lf 12081004709) (lf 9297915704756752678942) (lf 12081004709) (lf 12081004709)) (node (lf 14564270279) (lf 1157515274120101908) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720617126) (lf 135249326424076) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424585) (lf 134153975529546) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 872488965) (lf 3424597) (lf 9076870056433054236754) (lf 872488965)) (node (lf 1035927981531652230) (lf 7600878300367170224158) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576194228362) (lf 909817295487451172) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1648379043718479918) (lf 9076464695083194810382) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 15944059559947) (lf 6715317483540607893520) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703057) (lf 7896026214343152943150) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 1108000967859552338) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310323415) (lf 9002758786880050085908) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161191059) (lf 8855148807692109463576) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 9372081006510169096264) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 7748371176069194350600) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711701987074490430) (lf 9002920925262728740900) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 747686058225090572) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 9224038646573628030988) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 1126015363751493682) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 1108016358136594540) (lf 4765048839)) (node (lf 828759099802173576) (lf 9371783745845017919518) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61028331806795) (lf 1157555957258895398) (lf 61028331806795) (lf 61028331806795)) (node (lf 9372022478413690945710) (lf 891790796242960398) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112711552966797) (lf 7379481334988652527632) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579237) (lf 9298276001523035996206) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879316) (lf 141304022384748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775554745) (lf 909808495837659156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516071190675) (lf 9371729699350954491928) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124077) (lf 9371927887421373104206) (lf 4094124077) (lf 4094124077)) (node (lf 8255168603) (lf 9127215112) (lf 8255168603) (lf 8255168603)) (node (lf 2105599) (lf 9003083054849314373668) (lf 2105599) (lf 2105599))) (node (node (lf 778271) (lf 9150422815860589019164) (lf 778271) (lf 778271)) (node (lf 1671368) (lf 1157562552583929868) (lf 1671368) (lf 1671368)) (node (lf 1827037) (lf 9076545758776975998988) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 111063962566726) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 8043744273325080887326) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491851) (lf 141303619682354) (lf 131406606491851) (lf 131406606491851)) (node (lf 8121131093) (lf 9076707889463073259534) (lf 8121131093) (lf 8121131093))) (node (node (lf 43433863667727) (lf 7600977371862391160848) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9371864823832450269238) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401683) (lf 76974940848136) (lf 5973401683) (lf 5973401683)) (node (lf 140204713140411) (lf 9224443974938138624020) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 5838725145) (lf 8855337958876459368472) (lf 5838725145) (lf 5838725145)) (node (lf 12684992669) (lf 9372081028500401651824) (lf 12684992669) (lf 12684992669)) (node (lf 1126020867820241098) (lf 9127690248) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3416479) (lf 115459861659686) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 6346436652957855711262) (lf 1319065) (lf 1319065)) (node (lf 127007083520135) (lf 88520216379406) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 111060070252556) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1098987168515063878) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040468655) (lf 9372026945722454507560) (lf 16040468655) (lf 16040468655)) (node (lf 7583965257) (lf 1157540566511796298) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 9076897040647423164430) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9346855575561) (lf 7379400274593406222360) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252279746726) (lf 8043699252721969889338) (lf 135252279746726) (lf 135252279746726)) (node (lf 1108007568621101266) (lf 9224011622776840503304) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732084845) (lf 1071946878650040356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320454280) (lf 7379409283991684235292) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 909815644542287880) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 7453124193896525578252) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 108858899480626) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038726) (lf 8043555122140730982430) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14564270217) (lf 891801246838079508) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 1107962482066817036) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 1107996566927278154) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 2483134469) (lf 3408225) (lf 9224480037820018114642) (lf 2483134469)) (node (lf 10920724719606218145800) (lf 9150404802561591132190) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928551710733) (lf 1157560355171254308) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 7453223274187839537166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42333143965709) (lf 9371648630159615164432) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 9297996778346138517550) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 17248927854) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968363734) (lf 945837291111596052) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46731190542357) (lf 6420223625954293252120) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 8855419052257054507084) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 9002749773083725561864) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824415) (lf 945846088949710884) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6241361933) (lf 8855247889082935050268) (lf 6241361933) (lf 6241361933)) (node (lf 1548465) (lf 909815644810723340) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 7453223273088327909388) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 16509747250) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 9076897093423981297774) (lf 11208351879)) (node (lf 15772016813) (lf 7896107270340352737310) (lf 15772016813) (lf 15772016813)) (node (lf 61028197556239) (lf 1157562554328760358) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731607728) (lf 1071934784022134798) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 918828892453707914) (lf 8855220860888101011472) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 9297978767246163886132) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832804051) (lf 1157562559160598638) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315055288) (lf 115458653700116) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117110136283283) (lf 9297969744653746339864) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 9372026969911710318676) (lf 4094074909) (lf 4094074909)) (node (lf 8255135819) (lf 108860778528776) (lf 8255135819) (lf 8255135819)) (node (lf 3162371) (lf 9224471005331995918372) (lf 3162371) (lf 3162371))) (node (node (lf 104464343359630) (lf 8043699236229295472668) (lf 104464343359630) (lf 104464343359630)) (node (lf 47834058006599) (lf 1157515273717448718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 945832893065084940) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 115462009143366) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3277179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686285) (lf 8855419026968287068190) (lf 11879686285) (lf 11879686285)) (node (lf 122609439662223) (lf 945864784204152902) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 8781596013080202592270) (lf 8389566517) (lf 8389566517))) (node (node (lf 81605370723245044522893318) (lf 9371873810140984098832) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002857885867424645268) (lf 8043744286519220420662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667603) (lf 9224002615577585745928) (lf 7986667603) (lf 7986667603)) (node (lf 140204578857147) (lf 7453232293481722200100) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1252030385236410374) (lf 9371873814539030609944) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 4228341815) (lf 141303619682337) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 137448081276936) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 3557105701) (lf 6862945487022662680606) (lf 3557105701) (lf 3557105701)) (node (lf 963883583378350214) (lf 1098966829294845966) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 892965) (lf 115458116829196) (lf 892965) (lf 892965)) (node (lf 3506497) (lf 115462277578826) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 9371765739143089799212) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 141300801044554) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 7305649324896429572116) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072136) (lf 6198817661073102192664) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9371873833230728282170) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 7453376408669798318116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107160605) (lf 7895918118056491204636) (lf 6107160605) (lf 6107160605)) (node (lf 17114325175) (lf 88519813726216) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9224011624975863758860) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 945866977925742642) (lf 3293461) (lf 3293461))) (node (node (lf 96218610196615) (lf 7895990176750040891422) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486237360290627659) (lf 1157540562887917588) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584194637) (lf 9224443970540092112908) (lf 7584194637) (lf 7584194637)) (node (lf 3342667) (lf 9076897073632771997770) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 134154512400466) (lf 90117)) (node (lf 100617059360903) (lf 6862999530218191224862) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 1071945231933227028) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389500973) (lf 666610813532012558) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 7600743184681767469072) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 8043708252224643252268) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948553) (lf 1157560357721391178) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 8781388850795878055956) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 114908697059465) (lf 6862900447727854010392) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825541145) (lf 8855419042361449857082) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 9002677715489687502856) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606779068) (lf 9002902910864219226148) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389983) (lf 9371657643955939688476) (lf 6107389983) (lf 6107389983)) (node (lf 516153) (lf 725157614727577612) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 7453151215494289850380) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 1107996566926999602) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 134156391448686) (lf 2617319431)) (node (lf 97318121824393) (lf 7600896314765679738910) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738507) (lf 1157536166049300518) (lf 14832738507) (lf 14832738507)) (node (lf 140203773452463) (lf 9076536752677232869390) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000833945388945089052676) (lf 7600770206279531741200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 7896134300734210031662) (lf 16174686377) (lf 16174686377)) (node (lf 1089988771796639890) (lf 16778215457) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372058511608756486326) (lf 7453376399873705295892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46731190509573) (lf 6641611576436974796824) (lf 46731190509573) (lf 46731190509573)) (node (lf 8254906427) (lf 8043744299713359953998) (lf 8254906427) (lf 8254906427)) (node (lf 1794139) (lf 7748380183268449107976) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 130852890460196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990879889489035404) (lf 9150404801462079504412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2105529) (lf 88520082161676) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 9002749775282748817420) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 137447141638194) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3342711) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016779) (lf 7896125284738862252062) (lf 15772016779) (lf 15772016779)) (node (lf 114912858300559) (lf 115459526115378) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846348531) (lf 108861181181966) (lf 16846348531) (lf 16846348531))) (node (node (lf 25840603766799) (lf 7896026197850478526480) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449557) (lf 5460866824533992112136) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 130851816718356) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 810733705035423890) (lf 8855256894083166552088) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685107381) (lf 9372081014206750490710) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 8781559980984648679432) (lf 138003676356819) (lf 138003676356819)) (node (lf 3252619) (lf 1071947978161668134) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 9371909845535072895004) (lf 1318945) (lf 1318945)) (node (lf 1468220762355195910) (lf 891801246435426318) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1777873) (lf 1107962482066341900) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 9224317901636362715206) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 141300532609094) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028053) (lf 130851414065166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6420178585566483398790) (lf 9372026932528314974224) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7986470967) (lf 9371927874227233570870) (lf 7986470967) (lf 7986470967)) (node (lf 135804250415303) (lf 7305550239107557474312) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501134042) (lf 9002758795676143108132) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1677893641) (lf 9372080980121890029592) (lf 1677893641) (lf 1677893641)) (node (lf 4228309023) (lf 1157503178686709768) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 9076897037348888281096) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 1107976775717978150) (lf 3244301) (lf 3244301))) (node (node (lf 98967590600869) (lf 7895963155152276619294) (lf 98967590600869) (lf 98967590600869)) (node (lf 1477229061658452038) (lf 738671705165406228) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16577781959) (lf 9396125708) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 9224317903835385970762) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 1098993765584830546) (lf 1204359)) (node (lf 1035927981531660455) (lf 6863008537417445982238) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416439435) (lf 747687708901818404) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826572574767) (lf 81373390077966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624270987) (lf 9297843639466133225488) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 7600869301964008489006) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 141301337915474) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775308983) (lf 7305658332095684329492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850316) (lf 7822131139562495524888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 738665109035188232) (lf 5973286937) (lf 5973286937)) (node (lf 69827243663423) (lf 111061680865316) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1270064576834289692) (lf 8043555121041219354652) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 96718788214909369626001440) (lf 1157506477490077708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 8781316788803793485836) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 1071972167417741362) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 137455329034356) (lf 4764852231)) (node (lf 828759099802173604) (lf 8855274911780210950174) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14832738445) (lf 17248337958) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 91268994875406) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479093899) (lf 7895963147455695224848) (lf 112710479093899) (lf 112710479093899)) (node (lf 168229171789875) (lf 9371927869829187059758) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 141303619682412) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259286072) (lf 9224263830953043476500) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10182981059645284720644) (lf 7600842268271616311320) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16845889723) (lf 9371909873022863589454) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905995) (lf 9076545756577952743432) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056893) (lf 1071946878650515492) (lf 1056893) (lf 1056893))) (node (node (lf 1302559) (lf 7896044218846057807900) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 1157559254048997388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 7748380185467472363532) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 1126034055449444402) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164741) (lf 3473785) (lf 22541666164741) (lf 22541666164741)) (node (lf 128655344107658) (lf 8855364983772758523934) (lf 128655344107658) (lf 128655344107658)) (node (lf 122609439695047) (lf 2105394) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 909805197302775822) (lf 2007157) (lf 2007157))) (node (node (lf 43432789794827) (lf 8043618164838932889616) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460773) (lf 9371783759039157452854) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416725) (lf 7305541231908302716936) (lf 16443416725) (lf 16443416725)) (node (lf 1702429936633724986) (lf 1098959680724369428) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 954862087519273109) (lf 8043618169236979400728) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685058221) (lf 9372081016405773746266) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867210) (lf 8781596009781667708936) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 9224263840848648126502) (lf 3318163) (lf 3318163))) (node (node (lf 270353) (lf 9371927859933582409756) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 945844441963970574) (lf 113812943986823) (lf 113812943986823)) (node (lf 1712289) (lf 891789699281633292) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 135253218738246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756688309946753158) (lf 3539325) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11142328850567662002214) (lf 9371765736944066543656) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465169) (lf 1157560357452955718) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863572) (lf 1107963581578444814) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842271574581174406) (lf 6420169582758764707864) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 104465954168998) (lf 9372062982216054931510) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804653068487) (lf 8781289765007005958152) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298289549712696230074) (lf 909817289648783396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635262088) (lf 6641539521041959993372) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523341855) (lf 88519813251080) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 6051171644292049518604) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 909835981346619442) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 6862963501421172195358) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 747686058761961492) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 137448349712396) (lf 16846282987) (lf 16846282987)) (node (lf 3457353) (lf 135253487173706) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1409359877) (lf 3539285) (lf 9224444009022999085138) (lf 1409359877)) (node (lf 1384489) (lf 7896026205547059920926) (lf 1384489) (lf 1384489)) (node (lf 1053962173263995018) (lf 11007172644) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1648386740299874350) (lf 6125057700878335901710) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 15944059559941) (lf 6862891436130552741904) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702701) (lf 9150404811357684154414) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 1157560358258262098) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310323383) (lf 9076545763175022510100) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14094074003) (lf 9150296712871999160344) (lf 14094074003) (lf 14094074003)) (node (lf 12416622745) (lf 8043708269816829296716) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 90169080578056) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889967) (lf 9076707901557701165092) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1946329101) (lf 7600842270470639566876) (lf 1946329101) (lf 1946329101)) (node (lf 1564833) (lf 88520081686540) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 6125057699778824273932) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 884786) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1126030756914511980) (lf 9597689991)) (node (lf 828759099802157192) (lf 7527172388865490616350) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61028197556295) (lf 1098969579348983846) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 909805195020877838) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 774704907479523466) (lf 7527055287578597376016) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538661834789) (lf 7527091336166825705524) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230484) (lf 1157559260625666158) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905641107641) (lf 8781559987581718446100) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108257235091) (lf 6715425574329711493144) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124061) (lf 9372026966613175435342) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 1071931485487251464) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 9076870031144286797860) (lf 2105597) (lf 2105597))) (node (node (lf 6375596047) (lf 9297996768450533867548) (lf 6375596047) (lf 6375596047)) (node (lf 1736904) (lf 725160913396727822) (lf 1736904) (lf 1736904)) (node (lf 1827033) (lf 9224119711366920847372) (lf 1827033) (lf 1827033)) (node (lf 3375405) (lf 909835983628353606) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3195259) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316686594672459788) (lf 8855401012569777553438) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439694991) (lf 135250735710258) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 9224281842053018107918) (lf 8121131061) (lf 8121131061))) (node (node (lf 81604190059559036492267526) (lf 8043699229632225706000) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675520925844) (lf 7896134305132256542774) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6376054867) (lf 8781280757807751200776) (lf 6376054867) (lf 6376054867)) (node (lf 139105067163867) (lf 9224470996535902896148) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 5838921753) (lf 9298059816646293913624) (lf 5838921753) (lf 5838921753)) (node (lf 16980091053) (lf 9372081032898448162936) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868874) (lf 130851011411976) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 945847188461338662) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 6420223629252828135454) (lf 1319057) (lf 1319057)) (node (lf 127007486173319) (lf 141296774512654) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990891) (lf 909804097791148044) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1107994367904022598) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318524477583) (lf 9372080988917983051816) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 13557309514) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 9224470993237368012814) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 26939175854089) (lf 7600761203478323494936) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974287311014) (lf 7896134307331279798330) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108004270019068102) (lf 6051198663690790535176) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732084797) (lf 1098968476816916516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7969822190145161560200) (lf 7526983236581629083676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325179) (lf 945844441561317384) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 78074720927756) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 1071965570347876402) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549830) (lf 6715398556030482104350) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 972891882211819656) (lf 909815645347594260) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056427) (lf 1125976880844734476) (lf 2056427) (lf 2056427)) (node (lf 3244363) (lf 9003083075740035301450) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 2483200005) (lf 3440993) (lf 15972810860) (lf 2483200005)) (node (lf 10920724719606218129416) (lf 9297978755151535980574) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12249052440094493458444) (lf 91270270042150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507191861423) (lf 7748371179367729233934) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 42334217707533) (lf 6715326490739862650896) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 9371783754641110941742) (lf 11879686313) (lf 11879686313)) (node (lf 120410953375891) (lf 16375881844) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372063017957968363702) (lf 9932521492) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29138736029701) (lf 6715371531134182948888) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711622809) (lf 9298140910026889052236) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 9076536749378697986056) (lf 14564368537) (lf 14564368537)) (node (lf 140204578693311) (lf 9002956954059747770404) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 85837127663781805736230924) (lf 9371756723147742019612) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 945844441829752844) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 7748371178268217606156) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 16778215474) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3211639) (lf 9224471046013926146158) (lf 13355835527)) (node (lf 12550774923) (lf 8043681222930297585694) (lf 12550774923) (lf 12550774923)) (node (lf 61028197523471) (lf 108862456250418) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663295664) (lf 1098956382189010958) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 918828892453732493) (lf 9371729694952907980816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987297813) (lf 9371765743541136310324) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785941) (lf 1157560360539963508) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410180837560) (lf 8781596016378737475604) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99516339658901) (lf 7379517368183718068248) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107765) (lf 9372081013107238862932) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 891787500258377736) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 9224480012531250675748) (lf 3187075) (lf 3187075))) (node (node (lf 122056529404046) (lf 8043708243428550230044) (lf 122056529404046) (lf 122056529404046)) (node (lf 47834057990151) (lf 747686058359308302) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810649) (lf 9395650572) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 945864780647383110) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605864921497911300) (lf 3309947) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 9150566932148176764958) (lf 12684992677) (lf 12684992677)) (node (lf 131405532684431) (lf 1157540566243360838) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 9002956941965119864846) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387271) (lf 8043744265628499492880) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 7986733143) (lf 5460875831733246869512) (lf 7986733143) (lf 7986733143)) (node (lf 140204578791643) (lf 7748380198661611896868) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1252047977422454790) (lf 8043744270026546003992) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 4228341807) (lf 137449759055994) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1098953083654602760) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 134151559610406) (lf 3383707) (lf 3383707))) (node (node (lf 2751766533) (lf 7379454321087469649950) (lf 2751766533) (lf 2751766533)) (node (lf 1035941177416278150) (lf 1157559254183215118) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958501) (lf 945832894810177548) (lf 958501) (lf 958501)) (node (lf 3522881) (lf 945866979670638666) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033271307) (lf 5829855753602429288464) (lf 5033271307) (lf 5033271307)) (node (lf 12819226767) (lf 8043618180232095678508) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 1071967772794011722) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 7453223277486374420500) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 6346391613663047041048) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 8043735281518988918842) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 7453151213295266594824) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 7748524313849688014884) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660555) (lf 8043492070646436053020) (lf 3959660555) (lf 3959660555)) (node (lf 12819226783) (lf 141296371859464) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 6051198665889813790732) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 13556596786) (lf 3326229) (lf 3326229))) (node (node (lf 127005338443943) (lf 8043564129339985739806) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500821782538) (lf 10805739540) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584194605) (lf 9076897039547911536652) (lf 7584194605) (lf 7584194605)) (node (lf 3391821) (lf 9224471026222716846154) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3195219) (lf 135254024044626) (lf 90119)) (node (lf 127005875364007) (lf 7379508364282998194206) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 1098966829697499156) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792233005) (lf 7305577264003856629774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155211) (lf 7895891089861657165840) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 9372026947921477763116) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 1157562556744679498) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 9076536755975767752724) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697043081) (lf 7379409281792660979736) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 9150566947541339553850) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 9076464691784659927048) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 9076689887159191650340) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107389963) (lf 7600815248872875294748) (lf 6107389963) (lf 6107389963)) (node (lf 516145) (lf 1157503178955145228) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 7748299120674179547148) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 1126010965704917042) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 135255903092846) (lf 4764803079)) (node (lf 97318121808009) (lf 7822257243650597011486) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980237) (lf 945847192018108454) (lf 13758980237) (lf 13758980237)) (node (lf 140203773255855) (lf 9224110705267177717774) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 81000834017446539126980612) (lf 7895918111459421437968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 8043708253324154880046) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970819895442) (lf 16778535034) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2039929) (lf 7748524305053594992660) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 6715398552731947221016) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254873651) (lf 8855401038958056620110) (lf 8254873651) (lf 8254873651)) (node (lf 6241869907) (lf 91268592222216) (lf 6241869907) (lf 6241869907)) (node (lf 9445881518900173848766) (lf 134151425392676) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 990895282853224596) (lf 9371765730346996776988) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1450145) (lf 141296640294924) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 9076536751577721241612) (lf 778321) (lf 778321)) (node (lf 3227943) (lf 1099009158747635762) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271621) (lf 3408249) (lf 13745036271621) (lf 13745036271621)) (node (lf 102266259734666) (lf 8043699237328807100446) (lf 102266259734666) (lf 102266259734666)) (node (lf 131405666967751) (lf 141301337702450) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880275) (lf 891790798793261070) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789811215) (lf 9150404794865009737744) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 8043618185729653817398) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368533) (lf 6051162634893771505672) (lf 14564368533) (lf 14564368533)) (node (lf 69827243499579) (lf 134150351650836) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 954848893111279762) (lf 9150404799263056248856) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685107373) (lf 9298239996915272777818) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 9002920909869565952008) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 7453376409769309945894) (lf 3260675) (lf 3260675))) (node (node (lf 270367) (lf 8855419025868775440412) (lf 270367) (lf 270367)) (node (lf 1468220762757849094) (lf 1157533965415399438) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2105561) (lf 1125976880844259340) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 13288439878) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 7379517376979811090472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297806) (lf 1071965573770756166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028021) (lf 134149948997646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600770206283894702214) (lf 9298275985030361579536) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7986405415) (lf 9150666024534118629430) (lf 7986405415) (lf 7986405415)) (node (lf 122609976631495) (lf 7453124191697502322696) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501134010) (lf 9076545771971115532324) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3825410057) (lf 6198817663272125448220) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 725160912994074632) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 9224470989938833129480) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 9076870032243798425638) (lf 3260685) (lf 3260685))) (node (node (lf 11544101029) (lf 8043537107742221467678) (lf 11544101029) (lf 11544101029)) (node (lf 1477229061658451976) (lf 738678859507204116) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16577781927) (lf 130851279847436) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 13556875338) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1108000964973789266) (lf 1204363)) (node (lf 1035923583082487942) (lf 7379517371482252951582) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053962173398221003) (lf 90170758414372) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856700463) (lf 666610817424326670) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1663115) (lf 9371630615761105649680) (lf 1663115) (lf 1663115)) (node (lf 3288670225) (lf 8043591159733843034158) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 1157555960211685458) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310421719) (lf 91269397528596) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7674638256168252850312) (lf 7895918115857467949080) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 9372080998813587701818) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 7305649318299359805448) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 909817291930681380) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1270064576834273290) (lf 9371720694350722990108) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 1564861) (lf 738678858970333196) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9002677717688710758412) (lf 8523603999) (lf 8523603999)) (node (lf 3162395) (lf 1098993765584617522) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3309935) (lf 137455463252086) (lf 319495)) (node (lf 792726454291169416) (lf 9150422816960100646942) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 990906280989769868) (lf 91270270517286) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9372026984762365821102) (lf 8781397854696597929998) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 112711552835723) (lf 8043555114444149587984) (lf 112711552835723) (lf 112711552835723)) (node (lf 168229171806259) (lf 9298239972726016966702) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544200349672429731860) (lf 141303753916524) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070710125068344) (lf 7748542319452104507412) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10182981059645553156100) (lf 7895990173451506008088) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 137451705696443) (lf 8855419053356566134862) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087635) (lf 9224119709167897591816) (lf 6376087635) (lf 6376087635)) (node (lf 1056889) (lf 1107975676206350372) (lf 1056889) (lf 1056889))) (node (node (lf 253967) (lf 8043618171436002656284) (lf 253967) (lf 253967)) (node (lf 14295867593) (lf 1107974028415385612) (lf 14295867593) (lf 14295867593)) (node (lf 729121) (lf 91268860657676) (lf 729121) (lf 729121)) (node (lf 3424553) (lf 1126035154961088562) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (node (lf 128655344124042) (lf 9371873817837565493278) (lf 128655344124042) (lf 128655344124042)) (node (lf 131405532717255) (lf 17247862834) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 8781559984283183562766) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863536651) (lf 7600959357463881646096) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322458773) (lf 7896107283534492270646) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 7453115184498247565320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204713140459) (lf 9003083046053221351444) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 2080579591) (lf 7600959361861928157208) (lf 2080579591) (lf 2080579591)) (node (lf 12685058205) (lf 9298276037806919712880) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051474) (lf 9002956938666584981512) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326211) (lf 111061815083046) (lf 3326211) (lf 3326211))) (node (node (lf 1319071) (lf 9372026939125384740892) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 10805690382) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 9002902897670079692812) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359035) (lf 137452242026566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900803498022609030) (lf 3359103) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702695) (lf 7600896320263237877800) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 1157562556476244038) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863540) (lf 9003083042754686468110) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7600842271574514024582) (lf 6715317487938654404632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311014) (lf 9372080996614564446262) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 9002650693891923230728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372076526007534436538) (lf 945846087204618276) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 972865490711117960) (lf 6715326497336932417564) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325111) (lf 141296371384328) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 6124958620587021942796) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 945864778902454322) (lf 3293455) (lf 3293455))) (node (node (lf 30239724216359) (lf 7379472335485979164702) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 88520618557460) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 1071933684510982156) (lf 16040943819) (lf 16040943819)) (node (lf 3539273) (lf 137452510462026) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 9076897078030818508882) (lf 2483101701)) (node (lf 26940786663461) (lf 8043600158137004769310) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212746) (lf 141298250907684) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735783) (lf 738668407570071566) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42332338626565) (lf 7600761199080276983824) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879702697) (lf 9371765740242601426990) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 2105452) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310192311) (lf 9224119715764967358484) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 9297870665461944008728) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8855365009061525962828) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 738665112927502344) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889951) (lf 9224281854147646013476) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 4093878293) (lf 6862999529118679597084) (lf 4093878293) (lf 4093878293)) (node (lf 2105535) (lf 141296639819788) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 738667308058443788) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 15972810802) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 1108019656671527020) (lf 11208302727)) (node (lf 12550791341) (lf 7600959365160463040542) (lf 12550791341) (lf 12550791341)) (node (lf 43435743043599) (lf 1107976778603741222) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323012656) (lf 945833992576712718) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 918820095555379338) (lf 7600842263873569800208) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 29140480991253) (lf 7896026217641687826484) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368595) (lf 1108016361022341230) (lf 14564368595) (lf 14564368595)) (node (lf 1153058410315284664) (lf 9002920916466635718676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626131) (lf 7600869289869380583448) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107771) (lf 9298276019115222040654) (lf 8389107771) (lf 8389107771)) (node (lf 6107586635) (lf 1098953083654127624) (lf 6107586635) (lf 6107586635)) (node (lf 2105593) (lf 9224443983734231646244) (lf 2105593) (lf 2105593))) (node (node (lf 6375858207) (lf 9371783744745506291740) (lf 6375858207) (lf 6375858207)) (node (lf 1736908) (lf 1157506477624295438) (lf 1736908) (lf 1736908)) (node (lf 1827025) (lf 891789696731332620) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 9076707920249398837318) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 9298122870339612098590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405532717199) (lf 909835987185123398) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 115458251046926) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81605370651179753903570950) (lf 8043708236831480463376) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1098979476296204436) (lf 9150512902146787754038) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426781003847) (lf 9002641686692668473352) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 747687701452734500) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3691241479) (lf 7896134288639582126104) (lf 3691241479) (lf 3691241479)) (node (lf 16980091037) (lf 88520216551438) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 8781596026274342125606) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 6641584558137745408030) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 1071945231530573838) (lf 127008023044231) (lf 127008023044231)) (node (lf 16242262246) (lf 8781559983183671934988) (lf 16242262246) (lf 16242262246)) (node (lf 3440961) (lf 1126008766681940038) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 8855220876281263800364) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 17248632906) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 7895909108658213191704) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682399910) (lf 8043708259921224646714) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108007568621101254) (lf 6124985639985762959368) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658419804) (lf 1107975676205875236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080612363) (lf 7600770212876601507868) (lf 2080612363) (lf 2080612363)) (node (lf 12819292335) (lf 10805641224) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 639588120148426764) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 1098987168514752562) (lf 3178773) (lf 3178773))) (node (node (lf 1324087980348203014) (lf 7379481342685233922078) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1663051) (lf 1157536164841340948) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 9003083041655174840332) (lf 1925323) (lf 1925323)) (node (lf 3260747) (lf 9076870052035007725642) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1105927) (lf 3473761) (lf 16375513196) (lf 1105927)) (node (lf 97318121824421) (lf 9371765731446508404766) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285802504204) (lf 891803996489564198) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140203773485263) (lf 90169483231246) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42333143932933) (lf 6862900443329807499280) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879686289) (lf 7600959373956556062766) (lf 11879686289) (lf 11879686289)) (node (lf 133605361344659) (lf 17248977012) (lf 133605361344659) (lf 133605361344659)) (node (lf 9372063017957968232630) (lf 81371108622356) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 46730922074117) (lf 7379454317788934766616) (lf 46730922074117) (lf 46730922074117)) (node (lf 1531963) (lf 9372026965513663807564) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9224110701968642834440) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388927) (lf 9076743930354720194596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386137229) (lf 6863008536317934354460) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105533) (lf 1157540562351046668) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 90169349013516) (lf 17114587343) (lf 17114587343)) (node (lf 3473693) (lf 130849266565170) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 9224480053213180903534) (lf 13356032135)) (node (lf 15772115117) (lf 9150485867354883948574) (lf 15772115117) (lf 15772115117)) (node (lf 100948774286038799349235726) (lf 141300532297778) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 1107963581577969678) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 7600869285471334072336) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 8043618184630142189620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416787) (lf 1126034058066739316) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 9002956945263654748180) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 7600878297068635340824) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009373) (lf 9298140915524447191126) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 7748542312855034740744) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 891803990382493734) (lf 3195139) (lf 3195139))) (node (node (lf 122058542678175) (lf 8043735265026314502172) (lf 122058542678175) (lf 122058542678175)) (node (lf 1468220762757857351) (lf 1157516373229092878) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 76973062111244) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 8781596043866528170054) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869319544422404) (lf 3342715) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611185293) (lf 9298140884738121613342) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491791) (lf 13288874054) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852433461) (lf 9076743918260092289038) (lf 7852433461) (lf 7852433461))) (node (node (lf 113809185431687) (lf 9150566924451595370512) (lf 113809185431687) (lf 113809185431687)) (node (lf 3691405351) (lf 9371909859828724056118) (lf 3691405351) (lf 3691405351)) (node (lf 7986667591) (lf 6051171642093026263048) (lf 7986667591) (lf 7986667591)) (node (lf 140204578660539) (lf 91270471270436) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033067526) (lf 8855401009271242670104) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 4228341791) (lf 725156514947497992) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 9003083039456151584776) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761))) (node (node (lf 3557072901) (lf 7527028273677414498334) (lf 3557072901) (lf 3557072901)) (node (lf 1035945575462789254) (lf 1107974028549603342) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577847527) (lf 8781596011980690964492) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 8781596046065551425610) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122891) (lf 6420151563962208682000) (lf 122891) (lf 122891)) (node (lf 16040583343) (lf 7600977387255553949740) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 1157555959674814538) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 7748371182666264117268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 6420178589958019465240) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 8043744288718243676218) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 7748299118475156291592) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245789) (lf 108862657576996) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389981) (lf 8855148809891132719132) (lf 6107389981) (lf 6107389981)) (node (lf 17114325167) (lf 1071945231127920648) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 111057922768946) (lf 3211543) (lf 3211543))) (node (node (lf 100616656707719) (lf 8855220868584682405918) (lf 100616656707719) (lf 100616656707719)) (node (lf 1486230763086635018) (lf 17248190484) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727060930637) (lf 9224470992137856385036) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 9224480033421971603530) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 141837671120900) (lf 3227987) (lf 137453047332946) (lf 141837671120900)) (node (lf 127005338427527) (lf 7896017198347805163550) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314784459) (lf 1107974028952256532) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 7453151216593801478158) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 8043465042451602014224) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 9298276000423524368428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 14094180434) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 9224110708565712601108) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6493974569610265067656) (lf 7526983234382605828120) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 9224038644374604775432) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 9224263839749136498724) (lf 2089087) (lf 2089087))) (node (node (lf 1270046982769180682) (lf 8043537106642709839900) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 1056831) (lf 725160913262510092) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 81373255860236) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 14093533234) (lf 3424537) (lf 3424537)))) (node (node (node (lf 122887) (lf 3244399) (lf 137454926381166) (lf 122887)) (node (lf 101716168319113) (lf 7896044219945569435678) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849485) (lf 1157540564095877158) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372026984762366017742) (lf 7305658328797149446158) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81000834017453136196747268) (lf 8043492064049366286352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1378133375436881971) (lf 9150512897748741242926) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089990970954113170) (lf 17249026170) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46732801122309) (lf 6862972505321892069400) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751533025091634) (lf 9150548944137946316878) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869899) (lf 747672312182259720) (lf 6241869899) (lf 6241869899)) (node (lf 2105473) (lf 135250937036836) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224588) (lf 7600896313666168111132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 1157555955514064908) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 9224110704167666089996) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 1126030756914511922) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541129293829) (lf 3424633) (lf 22541129293829) (lf 22541129293829)) (node (lf 128655344124076) (lf 7896134291938117009438) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912858267791) (lf 1318962) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 7748542316153569624078) (lf 16846315731) (lf 16846315731))) (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 8855274924974350483510) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482325) (lf 6124949611188743929864) (lf 16443482325) (lf 16443482325)) (node (lf 1702429936701104218) (lf 135249863294996) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 954862087250813074) (lf 9371765728147973521432) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685107357) (lf 9372026973210245202010) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 115457848393736) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391))) (node (node (lf 270365) (lf 9150566931048665137180) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 909815644944941070) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 7748524300655548481548) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 130855172161606) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 7600878305864728363048) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1157555959406379078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641074869) (lf 135249460641806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842263877932630150) (lf 9372080975723843518480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 9298239977124063477814) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 7748272096877392019464) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501002938) (lf 9224119724561060380708) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 84628054252200188107194376) (lf 6346391615862070296604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 738678858701897736) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 9224479997138087886856) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 9224443984833743274022) (lf 3326221) (lf 3326221))) (node (node (lf 12080971941) (lf 9150341752166807830558) (lf 12080971941) (lf 12080971941)) (node (lf 14027399367) (lf 738671711406555156) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 130855440597066) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9799024774) (lf 3391829) (lf 9003083080138081812562) (lf 9799024774)) (node (lf 1035927981128999046) (lf 7527091324072197799966) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 981897982156300426) (lf 891802896977936420) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438094895) (lf 9002677718788222386190) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155085) (lf 5829873768000938803216) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 7600878309163263246382) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 1157559258746617938) (lf 185823505580115) (lf 185823505580115)) (node (lf 135805995245751) (lf 8781397857995132813332) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674638256168252833928) (lf 8043492068447412797464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 9372026963314640552008) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 7453223270889304653832) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186097745982) (lf 8781559996377811468324) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1270064576834289674) (lf 6641611578635998052380) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1564857) (lf 1157515273583230988) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9076464693983683182604) (lf 14967070935) (lf 14967070935)) (node (lf 3195163) (lf 1108000964973576242) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3408241) (lf 1099009158747635820) (lf 581639)) (node (lf 828755251310133384) (lf 9297996769550045495326) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 141298385125414) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 9076545759876487626766) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112711552868493) (lf 6715398548333900709904) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 9372026949020989390894) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 137449758998636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 111060607123476) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86321931657363) (lf 8043564126041450856472) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094124085) (lf 9298140911126400680014) (lf 4094124085) (lf 4094124085)) (node (lf 6376087627) (lf 945830694041829384) (lf 6376087627) (lf 6376087627)) (node (lf 1056881) (lf 1125990074984267812) (lf 1056881) (lf 1056881))) (node (node (lf 516127) (lf 8855274910680699322396) (lf 516127) (lf 516127)) (node (lf 14228750536) (lf 1157560353560641548) (lf 14228750536) (lf 14228750536)) (node (lf 106390194915959185433296928) (lf 8781397853597086302220) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 7748542346939895201862) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134925950981) (lf 3539321) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 8043735266125826129950) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 141303216980018) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 9002920913168100835342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43432789794823) (lf 9150485859658302554128) (lf 43432789794823) (lf 43432789794823)) (node (lf 846777897163456660) (lf 9371846809433940754486) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 7748263089678137262088) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 9076870022348193775636) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3691241497) (lf 7896107267041817853976) (lf 3691241497) (lf 3691241497)) (node (lf 16980091061) (lf 9372063014101892137072) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051466) (lf 9076743914961557405704) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3350935) (lf 8781559997477323096102) (lf 3350935) (lf 3350935))) (node (node (lf 1319069) (lf 9372080982320913285148) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 17248141326) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 9224263826554996965388) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1071965570348187718) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294115631238) (lf 3383707) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702671) (lf 8043618178033072422952) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 945866983227408458) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004367540) (lf 9224443971639603740686) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1187857) (lf 6862891440528599253016) (lf 1187857) (lf 1187857)) (node (lf 135252682408119) (lf 8043681238323460374586) (lf 135252682408119) (lf 135252682408119)) (node (lf 999917878962176198) (lf 9076437670186895654920) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072701) (lf 11006263332) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454292) (lf 6862900449926877265948) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325103) (lf 891801246032773128) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 639588116256112652) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 13288128562) (lf 3440913) (lf 3440913))) (node (node (lf 30239321546759) (lf 7895981169550786134046) (lf 30239321546759) (lf 30239321546759)) (node (lf 14027399305) (lf 141297176690708) (lf 14027399305) (lf 14027399305)) (node (lf 1958123) (lf 1098955282677858316) (lf 1958123) (lf 1958123)) (node (lf 3162443) (lf 1098989367538319434) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1409392645) (lf 3375457) (lf 9224471030620763357266) (lf 1409392645)) (node (lf 22542605918217) (lf 8855256897381701435422) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1157559255659610148) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 7305649321597894688782) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 24740957921293) (lf 8043483056850111528976) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 8043618181331607306286) (lf 11879702673) (lf 11879702673)) (node (lf 133605361361107) (lf 15973228654) (lf 133605361361107) (lf 133605361361107)) (node (lf 135805189939383) (lf 891794094777843732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139004497941) (lf 9371657641756916432920) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 9298086866831360507980) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 8781388844198808289288) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889919) (lf 115459727441956) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 4093878285) (lf 8043591149838238384156) (lf 4093878285) (lf 4093878285)) (node (lf 1548473) (lf 891801246301208588) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 7305649320498383061004) (lf 14967038159) (lf 14967038159)) (node (lf 3326235) (lf 16375513138) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 1126035154961088620) (lf 13355786375)) (node (lf 11745468555) (lf 7822320294045380313118) (lf 11745468555) (lf 11745468555)) (node (lf 61029271330891) (lf 1157560355305472038) (lf 61029271330891) (lf 61029271330891)) (node (lf 13577380161132188794928) (lf 9529868302) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 918828891648401546) (lf 8043564121643404345360) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 8855256909476329340980) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 1157560360137310318) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 9076707892761608142868) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117108525670547) (lf 7896017195049270280216) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074925) (lf 9372062995410194464846) (lf 4094074925) (lf 4094074925)) (node (lf 8255135827) (lf 7453376393276635529224) (lf 8255135827) (lf 8255135827)) (node (lf 2105585) (lf 9076897052742051069988) (lf 2105585) (lf 2105585))) (node (node (lf 122608365592719) (lf 7600977378459460927516) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 738678859104550926) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 909804095509250060) (lf 2105567) (lf 2105567)) (node (lf 3440941) (lf 9224281872839343685702) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134926082057) (lf 3244411) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686309) (lf 9371909846634584522782) (lf 11879686309) (lf 11879686309)) (node (lf 131406606491847) (lf 1157536168196784198) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566549) (lf 945833994321805326) (lf 8389566549) (lf 8389566549))) (node (node (lf 81605370723237347941498886) (lf 8855364976076177129488) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098981675319459988) (lf 9371900852629469298742) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5839151175) (lf 9076428662987640897544) (lf 5839151175) (lf 5839151175)) (node (lf 140204578857179) (lf 7305658340891777351716) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 5838921759) (lf 8043708241229526974488) (lf 5838921759) (lf 5838921759)) (node (lf 1564735) (lf 88520619204628) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 135249057988616) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 11140956198) (lf 3514795) (lf 3514795))) (node (node (lf 29139809902597) (lf 6715371534432717832222) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035945575865450695) (lf 1157555955648282638) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 958573) (lf 9224281840953506480140) (lf 958573) (lf 958573)) (node (lf 3473729) (lf 9224480031222948347974) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 11745419407) (lf 9297942734051098345516) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 111061479817290) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 738671706104954900) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072140) (lf 8043483061248158040088) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 9298086856935755857978) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 666607514997129224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 1125990074983792676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959676957) (lf 7822131141761518780444) (lf 3959676957) (lf 3959676957)) (node (lf 12819292319) (lf 17248092168) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9002650696090946486284) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 1126008766681628722) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 7600842271570151194654) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 945844442366623764) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 9076870017950147264524) (lf 8389533805) (lf 8389533805)) (node (lf 3293515) (lf 9224444004624952574026) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1006706695) (lf 3490145) (lf 16509747308) (lf 1006706695)) (node (lf 101716168335525) (lf 7379535385880762466334) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432139) (lf 1157533967026012198) (lf 14027432139) (lf 14027432139)) (node (lf 140203773485231) (lf 8781388847497343172622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 7379409277394614468624) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 9150485876150976970798) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970954121427) (lf 16510099574) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9150697582724241866934) (lf 1071938082557018132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801155093) (lf 7600815246673852039192) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124083) (lf 9298276018015710412876) (lf 4094124083) (lf 4094124083)) (node (lf 14564270233) (lf 747672308289945608) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106302) (lf 9224317882944665042980) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 121506572181645) (lf 7896026204447548293148) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515697) (lf 10805673996) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 738667311950757900) (lf 14966972575) (lf 14966972575)) (node (lf 3490077) (lf 134148204101682) (lf 3490077) (lf 3490077)))) (node (node (node (lf 891803995215036551) (lf 3277175) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 15772000395) (lf 9298059819944828796958) (lf 15772000395) (lf 15772000395)) (node (lf 114912858300615) (lf 111061479538738) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 7453376396575170412558) (lf 16846332147) (lf 16846332147))) (node (node (lf 25839664226315) (lf 8043591143241168617488) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593337364) (lf 9298122882434240004148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 1126035157578367094) (lf 14295916693) (lf 14295916693)) (node (lf 69827377979483) (lf 9076743921558627172372) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117110136316053) (lf 7896026202248525037592) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107757) (lf 9371927891819419615318) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 111059801817096) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 909818389160411174) (lf 3219847) (lf 3219847))) (node (node (lf 999903581619609742) (lf 8043744272225569259548) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12027664488512367419398) (lf 88520215904270) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105565) (lf 1071933684510507020) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 9002956972751445442630) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 9371927861033094037534) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297862) (lf 17248600134) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 9224317870850037137422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113811198713999) (lf 9298140877041540218896) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 9150566945342316298294) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 6124958618387998687240) (lf 119311441748167) (lf 119311441748167)) (node (lf 138005018534075) (lf 747687705345048612) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1252047979033116678) (lf 9371909843336049639448) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 8523341883) (lf 1157502079175065608) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 9076870015751124008968) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 137450094542886) (lf 3211529) (lf 3211529))) (node (node (lf 10773132750418941878276) (lf 7600815249972386922526) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035945575865442438) (lf 1157560353694859278) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911047) (lf 9002956940865608237068) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 9002956974950468698186) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033287691) (lf 6715299469142098378768) (lf 5033287691) (lf 5033287691)) (node (lf 16040452239) (lf 8043699245025388494892) (lf 16040452239) (lf 16040452239)) (node (lf 16174948557) (lf 1098989370558283850) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923153974) (lf 90169885884436) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 97316511015053) (lf 6641539518842936737816) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 9298122885732774887482) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 81372987424776) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 891802893421166628) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959676939) (lf 9150296715071022415900) (lf 3959676939) (lf 3959676939)) (node (lf 17114325151) (lf 1157555955245629448) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 666609714020384780) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 1071967769371164722) (lf 3277079) (lf 3277079))) (node (node (lf 127005875314855) (lf 9371729702649489375262) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486237360156401674) (lf 88520619032596) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 68727060930605) (lf 6051198666989325418510) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490125) (lf 14093746258) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p35622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3282647c7df18a31cfc3f8840097df00c40ef8bef0f7d31164d183c497df1cfc3ef8ae589ba0f12571c4d515bf0f14549c49113471f7c39dc8551009038641e87f281b71ccc39885f301b61ba4371863f0c86191c647831d01c2202c3a587c50e76175c65681df18991cee6288cbb03bf0b7c15640e1a0ca0c7464c839503d60e8c176906101c2123464e873b055a1efc39f883b0ca21a02070c39d03d616fc1d481df011a104c20a8425034e038439a873115be19dc57140e18e6e1cd41d3839517de19dc57289a30c1605e45498a1901c20a1a5f7c7310b6e0ea41ca89a502f22db60de8a1c83bf327439a81df15be14d482741df8e6219dc63a853515c5036e2f980db03be175431f8b6c972b10941da41df81b6077c5b6c73b18a12d3603c878d8326005c053473b8bae31320efc5bf0b6e077c2a585f30e66174406d85230e6a19ac26585d10e661cd433682af0cd612a439886e5073a0234622831d07462fbc167873b04ce092412e8b9500f2064c00b818d025a1e343bac8510ee91cee2e887330e6a19ac254848f0ba21ccc39a866d055e19ac25488030e761dd45a68001003a008c0148031025604b45b68bc1187a05840c983eb00da03f45ca4b4d90121d1c3a288050e7e1e8c2e887330e6a19b481f81f1163f084c0f240db83be148c2f987330e6241ac2e886e5063a036c58f8c88966b064c0c64b1f8ba21cd43998b1f091e12a43358c9c963f202c3a587c505ba0ab206dc0db20a12ac616f8a8789aa2eba472c64f0c9a195e1558b7b091d037e40a880a81b716fc2db854b209a148c06d87c50e96202c24784a90e6e1cd439987310ca2195c5a68b530c122cd420183b481b70e5418e85bf0b6e152c0f587370e6a1ccc39883a70556421432c8653169a2d4c305860915622cd411a828701be100c54388e5163e026c3008ba501b63052844c82b101141ae620863f193a417e2eb8c94996700c40f94c418be617525d7c491055a2dee40588150f892ae6014826903e9077e2f9864703be17524cdc8550f7d266639a873107460e54175869a83bf17cc323854703be313429181eb1332266c3d085d718a12ade24c800e9333310404087350e662e5420c83ff0fde1cec3ba85d718a219ac336908109520abc5f783d38326005c09641df85ba0f4c2f986470a8e1ccc39886e50a4632cc0ef8999005a0abc18e81e7042607cc559c7a30e7e1efc15643d587460e5417543d38be6191c2a387330e621b9483585231966077c2df85c903d626644cd842d073a0ea40d383a3072a0f4c1ea82d305ba0bac39b873315662adc2fe8ab887ab0c742e283a9074604440a284a3099e2dec007801d07aa05c401982dd054e421c3df82690e7e2f143ef904496f70c7411d81e504260b7482f82a687a741ac2918cb303be07ac4cc899b092612641e9908b16f642321e9c1eb0b7e17242169089073a0ea40d3831d211e2dec0f28235212200742f1803b07a62ebc16f908704d2175c5ed509183d61cd439883a3072a17a4175869ca11f07ac1d383a303ce050c02f8230a1130e9c1d1839d05a6422484683b100c608c2846c00f047607a2845c1e50476003a844c3a3073a0b4c0f35087854e07d4841d04b0f7d2dee157831d0e6a1cc42e485b7042607845bd82490112119484185e30d3a0b6c15387bf0e7e1e8c0f9802900622f12841cbaf05be0aa482fc7bf0e7e1e8c63cc02d03e52ebe2df85c9085a320c5ef8baf087209a420c8aa096f70c741338241001e00740f887a30e7e1efc155499b8e6a1ccc1d383a3073a0e54042825d03d207941248287133629dc169499b8b92171408884bf001e0ecc031803b07e526663d085d70bb2305a4c7c1112105077e63c831d03d61cdc39885bf07520e8c1ce808103be105c5bd80db034e2e941da84bd097e32ac60082d303260ae40f48999133608d4305898e81b716fc1d483a7073a0e54042825d016e07a412480b9050e036c0d28135001d2dee60a87a10bb632aa3d0c7350e660e8c1ce866d21020b3a0efc7350e660ffc3f787f10fe61cec39f87430f421f7c3a087c103be2dec655866d055e0aaa5bdc7350e660aac3298659163d077e0ef81110b9216fc2168085097e003c25183b3003a133c1ea83e10786318a0efc1eb0b9216fc1d483a7073a0e540d2842d180202140ef824901660a1c07e8b7b0046417a0efc24f04ba305400d82b503be001c0f782a6a10b0adc155476190a21d82841c4bf029132ce6598ca8a1031cd439984c10cd532ce39a8733196541fe41587c2a0fb0ffc83dc0070fe62cde41e8740955b03f4019808301cd19ee33d8b3694eb1cdc3998aad14e941e640a87f6a0ef020420050758076003a839c43320e31004837c3c520db2aa43f8506b8e6a1ccc53b4cb38bae29dc65950698e6a1cc42748698a0cf175c659506585ca4182556c7370e6618043028aac94ef12f43354a7594ee17f453a506385ca00b40fa5061995a175c65d505f8026001a82ec01b0102094420c905b8326029a82cc08320af00cc00750558106003a554c8550fbd2a9e63e853519192a2e39a873315162a9c3278aa8a0a713bc34c50518bae32a2827c5d718f1323e647904d8bae322a825c8550f45412621983c4a08f1cdc39882790c5141161e1904387c20eca820c03103e940fe166825d17de2e5400b8079000d) (ReplayFast.packedGroup 6 0x23e40c88c5103c235ec0a284cb221931460208045125e06b400a80110026072c07a804700920804079877f06c2442c0c880030002050c47f8d911afa35fc13a85f30656439c1268903018e02340be82a518a2360a1b0c1ad06c2274c47c90f1171f2e3c47d511383d208ca5c7c33d120a094c3dc87550f3a066c2b08565171e242a878c9d3120a06442d488ff067243c487f8353122a1cac2b3819b0f3e1d5c43486f70c96196c327890b1226145c35d50ff8b5243c447f829b075617042e38b870296132c3828ba90d7624543278912a1e323fc399873517162454489814b0c9e132c5d549d383a2444a1b0c19106c223e44e988fb067a2e348788b8b1af62e1c6be821d07560d3c48a85672163094c0cd90b10f7143c619e89050322051412987b90eaa1e740cd8565171f0eb44834b8d828607a46bd49d3853616a40a18b8b1af62e1c12d83aa8b530a6c1a581e1171e2e341d54361832242a487f84f90a36147c290851513da28e451b8a3d067a1584396819b0f321e6c3a887531032204426884ac840306440d68049008a011c07981cb01de02f40098011002a0104100800d016602d487882f7071e0e5c1d190fb13a623e4188830b11fe240419c910721ee08d447e8361219216a448a82c10c9643ca883c339220d274e1d082f706260c5c186831b221227644ed89e713ae275411a851f0672274c0b68361026616a44f08655058143c60778191001a02cc0e580bd125e43c41c88393222623e412e8232a22705ac85491130262147c19c8a04a1e3096412f825d21e1445e0e890a90b8a0eaa88ac1e10465444e0e8816b215204c4099851f0a42281451b8a3d0602158432a910f83360b043cd910190921f2a100c77f032206b40248045008e03bc05e8013002a010404280b3016a0974880838f21f6443c47c800f06220c2c0a189011cee3a1c73a82e10be6080474291118c861752887c3a103220c4c18b89db0a3e05b41d68148a203064407780850166097412c892f22164402878c23321e143fe0e890ff02d524be05e81cd0372249c0be892ea21b07841a582d0a21742a428d8948a2130ccc17b8313062e0c344ea89d7220f0a941ac85a9057944162f385d4a207132c1685101846623e287fc1d12152171428d851f0292276c1a5829b075543f60cd879b0f3e1d4c3ab881110d212cc37b8505122a1994489495783a205aa497c393017a06ec1bd85b30b2a167c854892f018e255a87dc1cd037143e685489498a3e0eca493c393017a06ec1b8837b0b66167c8548949018e249a87bc9d9062e240a87ac5cf0dd943ce2bb8704a1e343bc0dc83ab11f2171485450ef839a074447c50ed858643ae10f81e6a1d3050c86e8148a1cf27d486988fc9e5f3ce42eb8f2ea1cb124439dc73b0ef931460ac8c510ef9438e20b83fea1c33c4486fc5d71e19437628d90a8a1b3105c1fe50d383a2147c0b850a983a205c284fc1cd06e206e23b4c76910aa1fc26e1c6f121b11dfe84f8047008a06b400890a90efe005402080130322434c6e150db81c2201a869c01121a54366001818f0d92435e3ca90d5902a216a869c5d71b79434686087e0a153000485450cfa0961fc2866c5df0ba9432e2fa85d4a1930d0485750c78bde42f2862c0d921871e94860c83d0ed542fe2fa841489a717c420a44d189a613442d750bd8bba175285dc7df0e7e1fc41fe50b98e26177435150b789d2129a3e6c86f0f991dfe00082e50efd42d608890a6a167177c79150b1906a1e72388c7290e2142be39585670716066c3e988630f3142b6397863521570e2c41988350fad427e0d68045008e000484f90a985ba1dfa84fc191002a03bc84f50a7897e1292852c003031e1e4c3a387f50801428e4038857907a215a850c0850165427e04280b304ba3bba84ec08504ba02ca3bfc1590efe1d1c3d381f29b87370c5c98dc11afe365431e84cb059a19bc0a586af0d6205c284dc087084a02d284cc2cd03d1425e2f1869e8b531f243e587510ea61f4c3cd838b0b52066a84ac7a7212720ac3bf50918b6e0ea41ca81bc933319144cc5051a0a20f02847c8150fc91d3e3d584910e9e2032846c03301c9422e00b906b966a001c832cb370f2140fe2eb8c9c8e97001c3a4c74b0e9132ee83683c098331d3c3d54bef8f560f143a1c74f0fcd036e06d81eb0e86190c2ee8998956706b40c780d90f1e1fce42a87688e87036c2f587370e661cc462587430c4e18b42e885df04ce1b9418e8c5f00621e8c16f8ca08f472acc0fa47439896036c2f587370e661cc42178bef0dd21b8c18e85d10c7e191c3148267046a09fc81f87a3192631ac5ef8cbb089a01f4641853508021fcc3a187c10556421415781e918311e8e16f81df0f7e1cfc3d181f500522f6c2eb8bd2a07f41940ef899b207d41960188c931976419426b83c4a0cb00c43ef87e50e7e1d2c3df87a9210a07c458f8c18a0a31f9440a87a897df10bc62580db0a462fbc2a3844d0806317c01890511926419439f87df209d4196402848f20c312a41da5051806217ac39b87330e620b7c81f873f0f7e0ab418e86e50ba218a413381f50f521d2c3f2904f878241361f083b0a07f00c43ef83c509aa32225f7c523085e312c06d85eb0e661cc42df85b70a96191c372831d0baa177c5f78c6b18ae02040ef87c10e861fcc2004bef97de)) (q (ReplayFast.packedGroup 6 0x23ec2be83ab05460a5448890e7018e24242d4841d120e15e43db81a6883b1574300841c8f6f11dc055800f07960fcc21285b308c11e761e5803e8b53011402388f911d20d340e783ab052a0054008814106d223ec198833f120624542bd81a7065a17cc04282488afb1ccc39a8737122a244c488855f067e193428285ff0966095440888490f6d0da62d480b10769080602080150022004c0e580f501e6011c0228049035a078c09d816b11f223a447f820106d215f40e781a5075615e42bd829b120e245447d833b09f10da60d68045008200540088013039603d407980470092078c09d816b11f223a41b4857d87320d4488944f98ac6181420ec255083a1eec41087fe86d3072c0798045035a078c02080150022004c07a8047009204ec0b588ff040223a40e7890511f203bc1d5829b05460a5447d891121ce0cdc39780c712120da427c81a70aaa15d42bc857b1216241c48a865b0c0a095437d87b9106a219a27cc1cf033e13e21b4c72f066e004400a8003000215f42c8859d0b2e243c48b890d06d2182c3ce81590efa1cfc3c781870d8a094c38787010f651e7617c867d07161c443cdc7d10e0321bc43644f988ee23fc2e684f90a22147428b890d1226051c4858301001a044432a8361016e155c48784030a95080600980150006000439387310e661cd448b891512260cec327830105821f243a887d307160d7c1b2818702b21e3c0dcc8550ef905ae02080150022004c0e580f501e6011c0228049035a078c09d80bd039a06e40dd837706f60dfc4938357071a16c42d985b50b3e05ac0d281a70f361e7439482bd04021f2c3808919018e247a3e5c929018e2532380c3910e011dfe78f85351e291c060a0813500821dfc05583b4857b0cbc17c82a507161c0415e479d9262031c4ac479b924a031c49e477f801e1486118803d07e5080649180c7126905ae47580c711e504ee05e81d102d642a427c85b30b76171428d851f0a4214540dd89db147228dc51e89710e5a04ec5028655060208041b0855d0abe28cc51f83550756069c1ab80b113da0cdc160838b0e031f2443187d286c31cb4259880f0ea2206442285af09b61aa2100c29b13da0cdc16087cb0ea61edc12941e3835a011402380f3039602f40098011002a078c35e820105ee0e3c1cb90fb06c223e4188830b11fe2404883832d21ed0d861cb838f062e442419689d88403078c35e877f035a0124022804701e603d40e5801300220054020892f221623e4482820106c22e2c6bd8b89170e35f410e87010756274c47f81e111f60cf43cd833d075a241c2b2819b0f3a1d543dc82550c0a245433486fe93a70d5c19c89d3121615840cd87990ea21f4c1c582f90602240448982e9171f147435c49d386720d5c28b83ad120e15940cd87990ea21f4c1c582f90602240448982e90d711c0612d81e9068635fc192890286c324140098011002a010438083910466274c1ca8391071a1af40c881e111f6447c1b0814493a71af40c8836102951c060098011002a1c042d48b8e8e0306440098011002a000c0a1814b022212a438089d31b2a366c19285372143123c6c4c18f171b201c3c8c83d0f21274e12d81e88e03064487f8b8e84030104022892f035a078c885870104011e6e485856121611c060208045008e23e41c8823301de1e6a1b0c39507220e3426484cb21e21c041a0891484030104022892f0092241402388f90d7a06440778013002a08043cd89d3171a0d824e9c19113a62e361a590a093a71af40c88b8d028a2e541da811108560cb44e94b8d83220eb44f4c0850169274e2a8890302fa243a3cdc191213908060228049120a011c47c86bd01de004c00a8041213a08041b0839904650d865f28be907560a6c15180bb11f624442158e810e06446a100c143029600341d680b483c71dfc0c881ad0092011402380f301ea072c05e801300220054020820106c20e3c1cb839f074643ec4f481e311f2241418888ff06721e6c10f90fd1af51e6e47f8339032243f46be41e380160c4c18b830d221227644eb89d303c6364c6ca879b041d27a60c889e911f20c440a18d7b043e35f24f4c3a307420e5c0c88313062e0c3418d910913b2276c4f389d713aa147c0b6814913a6078c26484cb1b46193c38289e893a7079c6c982351b2a082c3cdc2e10bca36921b0c2010efe06b40248045008e03cc07a81cb0026004400a8041125e0d841c68391072a2e344e988f9120a446447d9113067a447c6c4890b076a15840cd879b0f3a1d4c3aa88110f72095488e864b0962448624381129b130e346c482d2a23f0cf409c890b0ac2066c3ce87550f72095411982cd076a447623e90f30c76244488dc5ff12294466006911903c2369c88d8d92a23306b44e98905001a44646c88d7d223717cc19582750499446647f8339072a0e441c6819121fb052c878c4c9075a132c483856503361e743aa87fd083a1c1448a85fd1b072444628c4830c752e3602080150022004c0e580f501e6011c02280490efe08044978361072a0e340c881ad2216241462888fb171a0cf46c18b8905a6192c6c4890b0ac243f26c4c8fb075a19a448389150c0a36226c1c191171a051488188fb059a0cf426483ad120e15940cd879d0eaa1ee412a86050e0a2452628c045008224bc0d68047002a004400982012216) (q (ReplayFast.packedGroup 6 0x3a475c39d072a036c196486f80fe0ff2436c4911013001c404882b0e89219e2ee862690a3177c1ef475d90a21d723d5c7ab0e871d0c1e1482385ba1e8a40fc533091d1ffe398859d0b991ff62b781a68fa30e542db81be8f7b143c1d947bb8b5e1f442594135869a073c09a81a48f731f2416047b3839e069218dc31b0a951e7606380c511f91e6e31f85d48f1f1f7c1e1477d8a2e1332135c4770b2212c413585cd0806145c1da473f9746175c5d4469d8e6e314231dc5b70b720eaa2d4c64305dd15f65ff85d71809155639b863a896315a42b583b4883b2fa45f283aa8713100c23043698bde18a21b0c909018624aa19bc7d3071509ae23b826b0b990cc606189248637128425186470a9d0bde17b80c7018a27d217bca3501862a7215ec79b071506ee0e681ba84d70fa423042018796003a0fec69d0ba21a820f1c2dd1d2505b63ac882282d707dc175413b93361df207ac753108d03ce0248045008e03cc07a81cb017a004c00a8003000206b40f1813b071e0e5c1d090fb02da23a447c831106160c6447f890112261cb410081870f1e1cfc3be815b02d606942aa856f0aea243c485857f0ffd05ae0e580f501e6011c0228049035a078c09d80bd071e43ec0b688f90632244c0008003002a004c18888ff061624043968201030e1e3c39f877d02b613fc47483a3072e0bdc0fe816b0c961954327890b122a15d4382420186b20af20fec1cb01ea03cc0238045009206b40f1813b017a0e3c87d816d11f20c64489831111fe241447483a1072e0bdc00980410006000419b833b065e23ec48a90f7030e13e42bd878f120e069c39f80a90efa056c27f81fd121619542ae836083fb145c09b800f046a0da447e416d87420e5c17b8013002a0104001800106260c5c186831b12ca276c4eb89d513ce147c0b6813d13c21954282816b066e0cbc4e8818709f21e3c4ee873f0aba1df41b0815a82d71cb416087c90ea21f4c422838b05c61aa209dc1e3035a0124022804701e603d40e5801300220054020813b02d623a40e78201071a07f40d285750af20ed20fec4b104020e541c8838d035a011402080150022004c0e580f501e6011c02481e3027605ac47481cf120a23e40a0890b222a23ec0fe890706620cfc13589150af6069a198c41d1b0509ae07781fd0082005400880450092004c0e580f501e6011c0d681e3027605ac47488f904020e442589115016e021c0cf81411216241c2ae88fb000600041c48331067e240c0c3891506e60dbc3c7891721ce1cfc063877d1212056c2c487ff121e164436a854e83fb06b40228041002a004400981cb01ea03cc023804903c604ec0b588e911f208041c683910962445447d8141121604d41ab81cf120a02f42bc847d034e02ac00785a90f7224241e5879d03d607f40fc90e70afa0c741c082530b3a1ecc233875b0c0e1ef4135457d871a23a40e78579034e004c00180011206061c1b9878f122e1cfc394877d0afa056a3dcc391018e439c0fc82308b53010400a80110026072c07a80f3008e011402481ad03c604ec0b588e9096204d4100838d039e15e40d380ab001e23e41c8911511f605044858905017a000c00083890662240c0c3837306de1e3c48b90e70e7e031c3be890902b60f2c2bec5890afa164448785570ffd15f623e842508c113e60e785790162069a258c201071a06b40228041002a004400981cb01ea03cc023804903c604ec0b588e9039e23fc27c81a50aaa15bc2ba85790af6243c258890a89f3010400a80110026072c07a80f3008e011402481ad03c604ec0b5820111fe0e4447c911304020e340d68045008200540088013039603d407980470092078c09d816b11d2073c27c890b0afa069c2aa856f0af215ec48784b1920e24542d4872b0cb61ee436186f710ca219c3a9875510221ff42588535083515f60d6804502d6010400a80110026072c07a80f3008e01240f1813b09f2242c48282010afa439c063890908ee0e5447481cf000600040cf80b1120e15742d487b9063a1eec48b83810e520b6c0ac877d0e7e1e3c0c485830ffe243428885970b991ffe27d84890b5e12b43e8c8190f97218c40747bb88ee0e541ab83790b3a24042e682bd0a3a1cb448947b986ae000c0008903030e0db41b9878f1202245c39f82f90e521df41c5815b0fb213ec2c487b78eae207c2d7457d86de15f448145a98aba08041ab816b008200540088013039603d40798047008a01240d681e30276000c0008389065e240c0c3836d06e60dbc3c78901122e439c39f80c70efa056c27d85890cfa16bc40b88190eb61d4443687fb0e1a106c29c90a489f308041ca838d035a011402080150022004c0e580f501e6011c02481e3027605ac47481cf120a23e405e85750a2e04dc0d380a9001e13e418e857d21ce031c48484770f3a17340fe859d070115f61ab837506fa240448b8729057913e602080150022004c0e580f501e6011c0228049035a078c09d816b120a145c100890306de439c1b4c0c7121211dc1e583f2840306b40228041002a004400981cb01ea03cc023804903c604ec0b588e9039e23e4100834d0afa06942ba85790af60da4483891511f60cfc27c457d835a011402080150022004c0e580f501e6011c02481e3027605ac4748201069a073c48288f9017a04d40a0890b06d2) (ReplayFast.packedGroup 6 0x2a40558a8507ca231c302425384a60e8c1ce862f0f6a0b423d7c8350f5d18be31782530f6b09740f2433f82f22d1a129c7310e6e0e8c19f910d150a0e7416881d521222984098825312c10cfe19f82cd0c5f1cc439b909114c204c44b087350e660e8c1ca88330cd618f41778a32867f1cc439b909114c204c44b083a3073a0b3c0ea81e1150a094e1298a3285131cd4399862e84a71ccc398873716a20cfc8488a61146e1cd45a7813112c20c1c0e4808f0e4e07dc557836705120e2c3e987510f6a094a3c3c8490f0d29ae3ea838a947f0cb45854a3782621cc439b89610e6e1cc42db83a907460e540de82eb14c228ce0a780b092470e8c1ce82d086d31cdc39885df06d11d5e0988a330e621cdc2db83a9072a07043ab4201924601442e485c507e6002c00487370e6216dc1d48395040200ec5998b63038203145304a358392059c07d878710921dba519c03b006600e4502c5c90b8a0e9c1d1823107e6248a4fac7330e621cdc5a88735169e19343278b39027e2b02098c3a707460e741ca9117011e1cdc39880850262003c84880330eaf203c530413187520e8c2e2816f022a1ccc398873716a21cd45a787270b7e16dc1ca8111026604c409781bd16722b0433989cd14c2157c326833b16b227843cf81790eae2d1c43489ed8a9a1af437b46058c0a32aa3c5c8210f1504f6045813c93cf04e400749e18682066a4eec1110945245e327891693b30e9c1d191148ee317241d483a701ba042a3aac7550ee127562e285b7022213ba4e9c7370e661cc453185fd14c1274634189a58f7e266e42a883a92cb08840f34959891a2dec154494d989a0e8c1ca82ef195a24d617080b092631cd439885e30d3524be018892983e6249e3d38913a0fe0aa20dac3a7073a09940da80b48c031cdc3998731122618045a849258ba619aa3d8cc4d195a0e8c1ca87b08c031804544405f80160b340a1805f03cd244e39b87311225248e39b873112c229c4587805716ed244e2fe86051509231e26583b490970cb4126483387460e7488182ce906301445bb480f835a2f3a3f6c085016d1fae2e483a9074e02ec05c808302191fa60e3910e8a4317bc82340638b9217141d383a300c614823dcc5c907520e9c033810e8f6330bc176875985be02c21f2c7310e6e2c743998b210bee325212ac755106506d61d3839d010a09920d9c6ad07ca212c0d4c8350fd504f601c800e81631cdc39a87330e621c9c5768ae915d6203c56784710a1202c453c828b0bfe18dc41887530fd20f940d4808f0e6204f44a3880f159e17241d483a70082014c08788c683531cc439b8ae9101e2b3c238873515d61ccc57680b114f217fc393828b0c6e20cc3aa881d0fae20bc3a887b5035232ac3278abb067e04f44a38307039224a428483a3073a09540ea82d9028206d44d240b18e621cdc574873315da2494398873515d604f44a383070392203c56785090e6e2ba423881b30eb202c405789a5118e0a4449187710eaa1f5c40e81b48eb306cc398873515d61ccc57687b90c9e2aec09e8947060e1cdc574880f159e142423883a7073a09940ea81e107ca29ac3f6828f04361d643d847b98e621cd4575813d128e0c1c0d4873715d2203c567850908e21ccc576872719561ab42fe884b15a21d543f583e503671cc409e8947101e2b3c0208053120e231a09ec9290e621cd4575880f159e14243998aed0e4e0e9c1ce8913124e23ec08a813f027a2aec4d2833b06021ab40d9884504ca1d440ea87b8924f24a4398873515d61ccc576864f157604fc47d49138e621cdc5748733124e2bb20d9c08f0e621cdc574873515d6203c56785090e662bb43938913036617f446380af15a106a6398873715d21ccc576873515d6203c5678c950bfa2b442ff8a790c9624a428485c507520e8c26581a9011e02bc05888c7134a06cc183816f128d06a63988bfd0b7e0ea41ce8ba10352064c4d24929901e0eca493ca790bfe3252407c7310e6e2ba43998aed124a0eb4398873715d21cd4575892914d60c1449380410e662bb439385c507520e8c56b864d0a0a157c35688450ea2203c64a85ff14f2241c4638051128e05cc08a84b29253249c02087310e6a1ccc2e285bf07520e9c1d1839d125e24c46558233075a2b5c33982cd180205cc4a38119125124c6398873515d61ccc576864d075a2b5a0d9c7330e622bb42b3873715d211cc14881cb0e6a2bac39383a90d5a211c3a9876f103603dc2d781b3017a1f4450e492f8e661cc457683ad15ae1cd4575864d0e6e2ba449380410bfe29e41d383a3046607843398c9c925306944d241b58e661cc457687270b6e0ea41ca8567068216bc1c581b516d9249e4978927125124be398873515d617141d18307125e42a44a340ad815a003a494cb770e621cd45758ad70a0a1ccc576864d0e4e1ab442587550f5e211c3a9876f0e6e2ba464a85fd15a217fc53c83a7073a24a4491826503aa327410d867303c229aa491c08f015e231c0e58922925f0c141838a6b00d2251a494c28f052229ac03388c6924f1cc439b8ae90e662bb41d6892595a217f464a492388e603ea48fc53918e1246614884730c6d245e19d86fa92270d042b386ad0df62114485c86310c1241e2e483a9074e02bc087462f8c8229da316c62f0b9e18b247dc5c507520e8c0b748f38112)))) (q (q (ReplayFast.packedGroup 6 0x18c473883114e506d6399873100ca0ea42db83950066026e0e0809a83671cc4399862f00ca23ec4b18009139e0ea42e485c5074e02ec58883f3036a00ec08680b481771cc4399862f11f6258c39a8b53060e192c02f87270366058c5fe409b901e298a032c7310e6602ec561862f0c961cd45a9805f0e4e0ea42e283a305120194588809b008206cc183816f12c5026e399873119120ea42e485c50b7e16dc1d383a302e62ddc4b1805700a629cc47389d9021e1fac2128c750a9614d45a5406585121cc439989cf038e18bc325873516a6017c39383a90b9217142df85b7074601940b983f312c6026c183850d011e06d4590846f0aca32243568845108e218c42487fb1036106c2d783f50a5a152c5a541b5851218bc39a87330e6216fc2db83ad084a2cec33581190c7e2fe46048bf50a9214cc5a540658e661cc439a8b5300ca0c141838a7300d2258a032c7330e621cd45a9806512c614341f58289038e18bc325805f0e4e17142db8bfd19121ab408c8847167621241d6881b164211bc2b284d109de2d0a032c3eb00820a240e3864b0e661cc439a8b5300be1c9c03288e7052211cc6448c5f036a3284353863d108e19ac42483ad0ede2c8404c80fa836b1ccc39885c50b6e19d426a84ed168502ee3998731139e18bc325873516a6017c39383a90b8a0e8c15783010dea258c0b98041036602ec58841b388e214240d940bb8c5e0ea41d185c502e61ccc39a86730e62273c1d6806500d22c8447381e7013206d405d82be8deb18bc08b8bfc8dc3322426b8b428d1f19043d0462f89961cd4399866b0b6e190431e87330e620ea41ca862f037a298a317c7330e6217142db83a3072a13c41778b4302ae02c215fc2bf07c918061f583b08ac720843cf45058c7a1752145c3eb00e1026e1ce839501360cb404d80db0c7e0a2c282868e851718fc06d86bd0c96231c145862f0a0b179c615428b80be0f9423785bf073a0ea40d387330e621c9c3008505139e26342b186f5051621843a8882f0c6d1a3e2e485bf219610b2317c23d0ba9026e2df839d0752069c398862f013642441eac3d5139626d40c1898287ab0f545188179161118be39987310c7e17cc372409b8b7e16dc04d854d0c821cd43998ab70cd508fe1d6866a8137022411f808d0b920e9c1d4810b0b7e0e740d38731085a0f9446386010a0a2e9404d88988a0b2e940c98c00867f42ac31b423f87521f44046823b047e0cfa27fc3eb00dd0f560be817714bd0cfe2e485bf07aa10b41f2833f0f6218f4498433f8b7e0e741d481a700be1ccc39885fd13a6273c0bb8b0c847f02342db85c9046e0da4232823f0bce0f6c14483eb0baa18fc19f443d8bbe189a04dc0990136263219fc5b70b7e15242e483a70752042c3988ba118ea2ddc5e78c89194e03c429988e0826330ac65082df1895017e39b87310b7e0ea41ce813100be069c4e642bf8c022e9202fc7310e6e0cfc59c805f0e6e1cc42e285bf0b6e0ea41d18395037a29840bb817916162d1c2a7854b0dc20afc4b084bf02dd0cfe02f87330e621cdc5a883410ace1cd45a787270b8a16fc2db83a907460e543268505037a29840bc8b470a9e152c35e84870dee21943a988110c5e12ba100c3a3072a0bac2f282ee80bf1cdc39885b707520e540de8a61067e023410085f500be003a15fc7310e6e0e542db83a9037a29842e28151029e2d04058849309e21a5c21e42018e621cdc1ca85b7075206f4530817716161ccc5a883410ace1cd45a787270b8a0e7419686bd0a8e044c08a8201167204e40998ac112c2193c180850d02a21bdc5a0886109e21d4433a88450d51080639987310e6e2d441a085670e6a2d3c393864d0a0a1bdc4328753102212ca02fc7310e6e0e542db83a9037a29840d68131074e0e8c1ce805f04020f94208877111c602645c280330072445c5af8229057e2582100c3f50e6e1cc420182011665017e0d68191026217141d184ff170a064c5da868f215227d402f8bda8d1f007439b873102ea17241d383a90262042c47181ad170a024c00387450e8e1f0c0c98bb5001605dc0c889610286053c15782a7178113fe1d383a3073a0e54019803b0072445c502443d8d1e1752100c01d0e621cdc1ca85b7075206f45308175036206b409885c9074e0e8c1ce86fb10be21843ad87511002206421e80330072043c88b822911c625841008a70887b1ccc398873716a2159c0e381310e6a2d3c39385c907520e9c0858b851772238c00c846b000e16bc21e874d09fe14243a146fb8e621cdc098873316a21cd45a783a7073a1bec1328a850f32248c560864f182e09445d547998682159c39385bf0b6e192c14489ec8df71ccc398873716a20d042b38735169e1c9c1d1839d122e1bec560864b05a11d5e01988f28c5f045408c816f12c11816046800e857f014453842538c824202098c7330e621cdc5a88735169e094c560864f212229840988961060e1434047872707460e540a780b105de19d435488450ea21e6430282bf139918160e48567022e278215fc7310e6a1cdc5a7813112c20c1c28687270e662d441298ac10c9e4244530814f01620e8c1ca82ef0cea1aa4422875110c21f2419d87570b7e0ea41ce81a5022a0afc302800f026e2ce42af86f70d7a0c9451f46058e661cc439b8b510e6a2d3c1298ac10c9e) (ReplayFast.packedGroup 6 0x1ccc3988b2916561afc59148638062414482047738e661cc43b9806316021afc57f4827907a209a430c42d0769217e83d840090631c24365482380f22cd2400c0810e851dce39987310ee62bf234bc8310d2e31b461e8c1f013e173c1ce8395065a09341928267005a208a34bc7350e621a5c40047e583ea1d2600387490f511a5e04f85cf073a0e54196824d04ce177434b885f0fca30ac16e8c4a8fcb0e741ca832d185602c4267809f0b9e093413387370e6600c40fa87a9102a1f941e28609158e2b9c3608ca690bf32e46188c4f0062211e1928822906320c42f4479980621e62422c709107a209c3094831872a2f3c04f85cf073a09fc4254821904220c4635482189ba20823d5c7370e621eac551483584ce1e8a419cad30cf22c9a418c4d918b520be26b8825805e1fea3e1c03b0f85208626b8c9290231b2c85184908eb30e541d182ed17ae2ef45ef8bc10e121d623d8c7b11941203e26b8490900308040fe47fb878a1fae00387df10aa1cf23c7c8550f1d1f4e40a880b09211d3e3a781f48fa330ac62f8131189600c43d147c98e12184a3e1c09f001d1ec664c8c4b0e1224d23d5cb2b0c162c923d0c85510491e7e1d1839505da04c4058479997de07d23b9cb3d0d822cfa3adc4cf07891d4e39980b1158a1afc56440638d8a1b0c03147518e8e2cc43608b2e8e8f1ccc3988af515f21afc57b47438a721002347c85507c21f7c1e0460d82f229ea1f2c609117203144fe42bf8b9216dc2f085e708bd090600b80a4813f17242db8089011a027c3a18464813f023463a87310ba2173c399809f0dca090439b862d0112023404280db047618342e485bf085a0ea43e883a702160f943a3868f174a2e9c15f8a750872182c46b468f810a0e9c1d485c90112042c3e887310ba2173c399809f0dca090404685bf0e6e08ec21680db0c1a0f943a3862d0b6e1b8c2a585c50d1e079420c8c2f0bce08841f983b08e8f22cc46880d111411a3e1d1839d0d1e0b443a38ca9182a31346558439056e22f21f2c7310ba2173c399809f0dca090439b862d0112023404280db047618342e485bf085a0ea43e88753174a2e9c1f284390ea229d23a9c7310ba2173c399809f0dca090439b862d0112023404280db047618342e485bf085a16dc371854b07521f441ce81a701e21d6c0f2877308721d4c0618aa10132264a3b9cc3104422dfa3adc7370e6218b41d1839d0d1e0b443a38ca9195610e4545875181861d4a3a3c41920ce0f9621c83e48c1b17242df842d0b6e2e145e48bbd17a617842f3841908ca2f5c5e2843307c9027e1d480890fa202141d385c90216023439b87310b7e16dc2a7860d0bbe11843168237085a1d1c3a88c750b7e0e741d481a717421d6c29c88ad11a6027c44b475181120234042860d0e6e1cc42e485b70bbe118431682370e8e16fc216854f07521f4463a85bf073a0ea40d38ba10eb614e43a88a831376027c589475b98da32c421a8419162626dc0bc8a408ea310d40628c63083229123a3c5c90b7e10b42db854f0e6e1ccc5c28bc917c22f4c29c84190e8d183604685bf0b6e153c1d480890fa20e7404281a7074e17240858731072a11943068c85179231f43a88241050e0f542f2870919051d4639b87310ea21d6c6118269117222d430488ba8eb71cc42f385e518ae320c21d870911b11d4639b87310eb6031406389fd0c1227fa306c08d0b7e16dc2a783a901121f4404283a70b92042c1ca87510c1a10e421a8cb918ce14e42f382870ee31dac45380d1116d1dae06280c713f5183639883a7072a2f5c5f084330a722f142f385e3050e2f7c384805f0c1a2aaa3a8c08d0b6e02242e484650b7e153c1d487d1073a02140d383a702161ccc3988751174e2f5c65c8539165e26ec59888d514921b0404b80c315ea2a0c11a8aa48ea302342df85b70a9e0ea404487d1073a02140d383a70b92042c3a88be10ed608dc11d87530eb623240bb88948ed72ec42e485bf085a32c420c83e48eb71d4c061899302f22a923a9c7370e622934525860b13ed1d4629c87370e661cc45968b2f1662182c3608aa504822bd23a3cb1b163217fc53f43e587ca1cdc3998b150c1229f42ff8b168e87177c2304727835a009c06c8007166e1daa37dc1c702320c0c0b3465f8cbe175237cc29d02151bd62c98724871311d41c446e188fa15ac2e646358e5e18d2353c485021518be1a086f88b5316c42da842c8acb14442cb84770b9914260e580990aca066a268c1c7067a025c0cd4471856e0aec74b441b800e41940c343018c82044426084a48437021c20741718a2a05ba04dc7ab03e5018e180841b0e661cc462f806317fa026c10d800e8137026c3998731075217242e283a7074600cc01c8b7707e608c40b88b1114e6015c4b1421b82222754370406380c63274399873107460e7408a821a8837026c01d83a3073a0e5420d88eb065a30ac2f985e704ee17542d4821088370c04625809b0e661cc45868325194e036c2f98c2b060b09dc12643018112026a10dc2d318960ae456141b38bc606ca0e0c085001d06d6182821a8367191483441a587521f4204dc7330e6216dc1ca83a9013503de410877281770a4423980f680c718bc1d485bf073a0694031406589ae3222031c62f0e661cc41d485c9074e019447d8963036a02ec0d98b11021e)) (q (ReplayFast.packedGroup 6 0x6820d3c1cf034d06f60e681bc8c731cdc31c417383a205ca0b7c1d102dd1c1639987048d771cd435d47258e621c9235cc7350d711ade39a86b68d6b1cd435a41bf839a06fa391c7310e451c8639887208e3f1cc438f47038e661c0a37fc7330dfd0da61b480628fb715bc09a44f986a213e23eac08d217d14862f08520843308641c587d50f5b21243d6416d871616bc0b687da8fbb17647ed47d18bb23f923e1c38b0fba1f6a3dcc5df08b61eae01d83de8f3f123c3b9c41720c11d6607e80e48e4f03f4071446989aa14cc23480050d43100424bd0db092111a626a853315bd118e23485b508c50ea603e8726826319042ea409b884a0992032c0310135018e62f87d1013e1cd439885c90b6e04c403286450d361a6416d84cf092e17cc2fa845f133223ec1d4802f10ca0f143ef88550f7e1fc46538c4b179e31d403f840100c60ab21d4c3a90b6e0e540de8697811209dc01c80ec892f027c09880650c8a1752182c08906090196098809f0e6a1cc42e285b700ca190c82940658262027c39a87310b8a16dc03285d320a501962e285b709de23ec2db85c90fa2125c2338ca700ca2f3c21d879f0ee513b6046824c892f0e741ca80890eb21eaa098c7330e621a5c2fa84ed0262191c464413189da1a5c2fa808d0d4204c43e885c90b6e0e741ca8497187113b63e8880b19321ee434b808d0bea1f0c20a8523101616dc2e284ed1076324c5ef802b10422b7a41dc3a3072a0bbc0d2480b916a1eaa3e1c5c50b6e13b434b85f5011a1f4404f87330b920e8c23387ab04ee00e43a8820d049a092416d831d0f86212c31f910d189632844108c89193a0ab43df87c510aa205441d880b0d02235c246484b8d2e20ce2fa88b88f5704c461546978d42027c34b8ca70ea717cc3a346978d4217243e885b708be04c43a98697116a219465387310be61ccc2df854b0dd2171427688210f3f1eac11a88b319291a5e09886a10ea61f4404f8cb90be61d1c3e88cb70be62264646869717ae00ac4258aa715bd1a5e3e8809f011209dc3a8824d05b62a9c18e86968ea717243e885b708be027c2e283a3072a30c461b8c23187210cc2f982ed034a13b43a3c6470ba906960d287350e6220ca350c7d10b9216dc1ce83950d7a1a8447d8747011a17d43cf8497865a093413b8467082a1d4c04f85c90b8a003c01a85d507e6125c1d94753813e12742ea474791f61af409887d10b9216fc2db845f18561d4c45a88650a9e1d1a45bc02b20e122d604f83a3072a0bbc3a847f78d9643543fb4865909610cc5e447738e661cc45948af30d822caa350c6bd0b8a16fc2db84ed0d4217d42a488210ee51a8647d86bd0fa217242df85b70d4202343cf8753049a09dc23388b48f7310ec5e7479f826230dc384879e8d431a8447d47738d7a0e741ca832d0ee51d163a280068ea309dc01c82108d4317142db84ed0fa2172422f88210b7e16dc35e85490e6221942198c830f721c2459f413183d604c404f89990d411d1e3a380630ea11d4e35e88b68ea31ccc3988750826316fc2db80db11d61d4c2fa854f194e07ac098475391d607ac06d8753011a233c126475381b6329c2df80db0b6e153c0f588eb02630e541d182ed02621d4a483c08901d923ee3e88c9891cf03c406b48e395521efa350c09f0e6a1cc42e285b707460e5417586a091af19543268abe8fa3027c2908c2b18be027c39885210fa21cd41d1839511ae133c470c2eb03f9236629b848e91af1cc404f87370bde189c217862904ce1f442db852113321cd42e2879905b61a8627786a08fa3027c29087d1185522e604f85d48fa3027c29087310e6e17bc314826701b61f423b6c5ef0ba91d0640a876c8cfb14dc248467b9426031446142bf806e003a0d2c7350e62069433d80b0834b19dc33e8ad4813f0afc05e85c90b6e027c2f085e70bca119c65088b9034908063a08006834b312c15f80bd034a080417081ad1421234e212841091a300d4007409f9856036c15f80bd072a0e9c04f82870bbe1774467c2670fa3329c62583250fa1231650c80c51189027e615809f0b9e23ac12648c98a8e1b8a45ec547065922ee1e286810fc620fe415883e90b320ac42c48b998be10ec64c483390662caa45bc39d072a0cb2459c7370e662c9459485ff1501212e459884b18cd22d62a68414916710e421d8c569133319c26a8c8c912b28f454f80c3119d212e21a8c7c857f0afc5e74697996e319c6278a8719190afe34b803904ee212c39885d10b9e1ccc371809f075216dc1ca88950a8e0afc0de80ec912b1a5c2f283a3072a0bbc34b8277007208242f387310ba2173c399884b0dc6027c12485b70b7e152c2e283a90b920e9c44a822104ba0fcc08780e708060ec244ac5b707520e9c1d18395046606f404f85cf0d2e09dc1248039074e0e7407180fd04c9212e5e78697013e173c3e1c39d072a1d6613b884a8d2f225434b87590f862f3a3dcc537123d1d6634b85e30bbe027c2e783a90b8a0e8c1ce839500161d6444c90911166113c20880e5116a044424d832d02de0f6412580af120e1ee414548b58b7e16dc2a648b38b7e16dc2a747598eb22f8244cc5e3072a0e8c176839d065a04c465387538ea6018c44c48ad8a6e2c2244cc73301621d4c3608ae080bf1cdc399805f168a1b0458146978d2e225606d8c2a90cb) (q (ReplayFast.packedGroup 6 0x17142db83a3072a036c02f48c592f2053c47a452192da054447643698c86310206dcc410c8e190c27882ef07be148403180b1013e16dc2e284f107be10bc63a80db184e30dc04083688a4302c404f852104211cd64dc8a4502ee2bc22e4c42d0a9312641da43cf92ce27c40be89ea8797124c2a543a78222003a02fc05f194d0da626c8a4c851318fc620405f992a40fc1448c8918ea14cc64a85bf0d7a16dc2a48733073a0e541968c4b064a2c1c2fb805e84a714e464740b180c602c401e8c2a8367137417280648163018c2e483a7006e00ec08681b307960f3c05841a593ae29a40a8891a81630e8c1ca81eb11c20bcc2db81bf0e6a2f3c65081a505ca02c433d8677118906ce01d81eb18ea094c0d988e1099e2f3c64480db00fe329c2998491100e038445983fe84a700dc01d8c750b8a16dc1b484cf09e22f3c64a8b77194201fc17289d917fa094c81f4369807616dc00e8c75013e17241eb842f08ca2f3c650836900fe0b9413381f50f5241e453f4b8b85ba0aa25c4c4bf0769238639a873107460e544704b85960e05dc4e44b7f8112092240bc0f5102d2db601e820e96c706ac13380ec90231c244084ab380fa009c5594b5f944e282c0a9890296b3023412548d3810e234a5a9c3e116a310d40158cbb10dd2d3e01e83dc8a4317242db852104ee11925a5c035044201c2472c6bf0d821cd439988e5055632ac157863d0cd913fe01b84fe969308840f24af784262bda5a3c7350e662d243608b04968b06b406c4737813e1cdc398844d0c4d2d0e3e282ac968309a401481f0967f00dc1ee4b3d92161f624a1c94302a2285a052c0770149246603b891891cb1b044724b3b844200d41064b398c4a1c9259bc0090216042415080708347068c0d3834d028d2cd62b4854e9667022c0074b31853218e2597c03d04212cb61f483b296571fac1e04b2981da0394593c297021d2c9621983fc96470c241774767814e1d9c3fc460f8c1e1a0a590c6f712160cda58fc193014e1d8c10049638042258a58ec2e105592c6e1278b1e96331d143c98188962f06f40764b1586960a4c1d54b138bbe0f6a588c6ed0dca15b45534b0f973a2e6c1d54b0d85be0aa2585c5d71f912c2623f855496030fac1184aff8bae379a57cc51b02dd2bde15781e695e720fc3d34aed85ca07ca45cc02b117128fe26c82e5147d2bae26a8a3295d315c42164ae788f20f6a15ec2bd0d512b962eb900295c30c441184ad78bae399256ac69d05460a7c0f24ad1858a079a567c4810df12b1e26c8ac6959300f401d8e12958f0b844ec4ac3899e1a0a560c23304112afe219879c957741fc3a24ab78c8e129425184df15012abe22286e88deb1bac37283790de92aae37686e306921c12553c34f0e092a8e18786b6917310d445c4aa1882e0ed217ac49f099e0ecc1f08a3285e30bd41c782f0917322e41e04a9f8306036254ec4bd07652a2e2eb8f1a9513044425d84a4950f191c08884bf13ba12941d784df07ce2a02542c523099e29e20d4c1a90b5d2a0629e85430b9929fe86c83b094fb12f41da4a798c8e129a53bc02100261d1253ac43321764122539c47f0c7129c623c863894c71004530d0db091d297e2f5879a949b14d43504a4ba1b61002520c809091928fe016815e947b0fac1d946e987ce0f6a373c6e90ba61b9a1dec433077928de0dc815e903320fc40c487381ea21ca519c031078528c62eb8ee2940b0ecc1d8850f0ae217324ffc2b7055127f61f084a9076527d600b874a93db148c1ff49e1805610d483783fc93470ec41da83e109520f0c4d1848c93b3058c009802113ab0574849874493a7007c3a549cf8e961f1415449cd80261d324e5c30b05dd26ee2f585e10f3526de16290ea936b175c7cb49998552047c2464993890204324c6c2c903d1260e21583b492c7004c3a540a581e202924b0c4790546155249ac4cf085e0f7a498c0210e95248e1a98704923f12ac15c89589233007c078801104021d8c0524917805e0f0a47dc5eb11d7177c3cd48d78f6e21da467c2af03d1232647183c291730ff445ac3e11167105c1d8478f8f1e1cf240ec02b1039049e2eb8f5a823b0004093811d02770aa409d815c91330fac432c03700d9215620c83fc90970ab4424c7c70ff120f629a8490905717647ab481d886a0f1240dc63304aa16ba40cc68309221c1c29186ec902b15ac2a643e58c1e0f923f4c3390fd11f3e0e390ae8f3b00bc57243618f3a0d82387c1c721911bee28386fa8c5f1cac317416b861605aa356c72d0d591aae39686aa8337071c0cd470d8e521c32354c7290e1d18de39686a881f7072c07d41c98e5e18da0b3c1c902cd1bde39586f68c671cbc319474d8f9e1d323e3c7cf0f8d1e5e3e787968f071f3c3c1477b8f9e1dea3b3c7cf0ecd1e5640a87948f0320543c04779902a1de23c9c82b0f251dde41587768ec720f43b1475f90aa1d7a2d7c81d0b5d205e40d85ae8fb320642d747d7902e16ba1c5c7d907151ce63eb838a800f1ce4003474d8e9a001a39ec73d000d03e60e580f8871316441c446f58e621bd241dc735171d1be60e986f88d4f074c353417183a205c205dc1cb0175208639789188ffb073c3fe480b8e6643ca3efc3112219043e0e9810e8213074c084410783a6041a086c1d30219042e0e9810a8347073c0d141a1839e) (ReplayFast.packedGroup 6 0xf7a857c34b059d362633e85371b1142ae20984750829428e2b5842ca12305f41554b3f87d62cfa846c01f0872217a840c7f9080141c62d08720987b09ec13782d4976319ac18a8670881f10942074aab8be22aaa205c4090806102c61e4a9986da07a45d881e684a70204219825320911cde23a86470e6e191c53c8a99094941be2f68414a0d314cc833c48f21461b22832c5730aee0ed25ccc5f5071a0cac6358c5e97072e0c03b807f17312e0e5e3807b17054186119820e95b701f403c8b8290cf1c4c4334a57863a0322529c5e104f218aa4aec1cd03a22b6c529814f12b9257e0e681d115ba295c0a7895ea0bf13645d74909839a07444848153148d033626b82dd123d032626b82dd175d02fe0e981cd0192033405f88a2a0a3074c0e6908c98ef31dc828505383a60744035505180f22e7a823c1d3039a3dce01d844f01c931de7b98c7696f32de42ec8b66a07f074c0e780b29ee7074c0e7909a9d2f2edc2ec8bd098ef02040e981cf00f22e6484e8c110bb231da6cac2dd1839360e1d083a5046600d41154cb98f0e29aa532c3410ded276e55d82ac923b07340e889db029e2472460c1d303a2299449d805111810c36186820e87970c44184820e81d715a42c783ca81d303a400480ea996f01ac03884850df132c6452814f110932b61728c20995700ac21a87fa89ef0a44239863489e713dc2d984f2995300a400f8d20994f10941d84ca18a2e143c1ee4c9d8bce00f42a8854f0b2213941ef4c998b6216f42324c958ade1532130c26104c60b52573c08b089e104234ec69d15ce1552649c5e52221323e2f684550821323626b848c96970a740f246a7806a1a9c18981e68d4f01ac3538b4a985f30bc645cc8b087210ec7b54c8b9efe10d47b94c8986fe16840df4c858ada1c0a5e2c379178a1c7a4b0c5e112c1320e381867098fb092c126825b04ae31d613a82d4985f38e471884331c65186e12e8c2e88f311e430d824904ae1552638c30f05a930be124824b0f6230ba62dc57718b531b62c986dd0e4131ae2fa837d06e613b2633c51d0a320eca631c5f506ea0db42764c5f8dce1bb431f8704986302342fa8c2b03d2079412583431861316e472870318af0d241254c518b3a0de43904c4f811a17d4626cc3d18090a663138631053215523dec58f05ae14443de4c4b8756165c1d9850f05ad30f61da84130762145c2c8856908ee0b5a61cc5f5180a1f541ed83df17a7163c5e94c2f84ba1ed460f8c2f03d1298e2998a62967b2cf437b4c2f868630ba61bc5ef049130c62fa8b5904920dbc617c29505a930ae0f4831103c9309e11381e49847089c0f34c1f84ba1ed418881e8968f00f45a34c158442305260bc0390bc20a141084c1583ca0d2c0f34c09807a0f7a602c08d08213006299849097ff096c84e834d03d12ff634d86a30a261aea5fcc59d0e452ce62ce8b38965f179c597405d82c60172350c5330d412ee60448277007217bc2f08bb906092fd626a8a4c97d3151c53c4be1849a0d141244bdf801a02342518b35094d2f6e13682a3053e0834004824897af17bc2f0863097a714442b24bcf887210025dac5e7007a2ed25e4c32904952f1617382d4976b08345da824c9783108c1f482d6977b02342fa85e7007a13b45dcc20d176b09241b68bb186162e925d5c24d174a09223b4c4010ed203625d4c5cf04212e9e2cf85a10c612d662fa8b58974b0a6c1a282d4974714e4365477b891e1dec4064ba1841a08242e7836d04992dde01c8b769737074c0e8803517352e760c98bea973708840354b8f83a607345bbc27701c52cc60e681d11552412c1e28c7902a6055c47c495583a607340e88955110a0314486461b88f2186c5984b478bce0f6a590c2790bc209340048210962b166c0dd4af182be0f1455bc7830fcd2a6e2e7803707d618041d983dd07b610ac23a8a998a1e2a5e2cb82d6950f1774389869892c318a4318896104192a062a3841294ff0dc42ca81bc948b0b743a481f2940b0d443d949f1821e042414b8b7e93d7144c35c49b98a1e124c27845ad8b4e16ac2d686c106be2c824b3c3190d751a562cc8694929b0ddc0de469586f21a5439048f58bea09341248345053a0992472c3530e0522b63cd87048cc319841a785d50bd61c0a419c64321791ec6042824906de092a39bc56b0ae21292399c0b9016a0a7408644bb8b76067c25d8149028a0c4c8544731804e1fcc0dc80d9126a057a02fc05f16291b8602f8a868c9b017c50245cd80be2ada2dfc05f1501159602f86e08757017c2b2426b80be09aa16bc05f0b990b5602f83aa813f0b5c1cb82d480bf417c02f809f188218fc64e43a380560f021cec523085e10521cac5230fa9018e5c28a5c80bf017c65380630e6e0e8c1ca82ef0f61017e1ce805f0c7a32721cec5d7073916de0bc89b2873b018c39b805f194e32a41ce8c8b0c8a32b4384894c873b0e741ca832d189a018c39b8ca910661934247880d0f8e121c65387330b7e16dc2a68731064a2d1c583870911ca32b2326cc4d090e017c65387330b7e16dc2a68731064a2d1c58387090c9a32b431e8caa906714dc6534731994e0c94398405f9066017a398cca70e6216fc2db8c8b0a9a22b2470ca9915361afc54b473780be17b439b45c58426079a06dc44f082902c653b909302b1017e03180b1013e))))) (q (q (q (ReplayFast.packedGroup 6 0x59452c847305da0f542b186750d1629442c4870d10ee1edc2d785ff8cca1c122b1c5c707421ae2176c5c707421a1c35c4043858205dc0e68063039e010c1ad835906be27ec50a83d503ee0d7452c856314ba14242ff83a107260bb22ffc7130bee32ba284c5b9072614222b1c5b9073617041c987030e0a1b3436187250d261e6a284c7250e46190c268c5f30dd50d762e583a50c3218e2021c2c102ee074c0e688a70086066e148819a80870b040bb831f039a0ccc03185c703861f0c435804314120d7452d89670c9619942d784ad8dee29721aec2c102ee07340e1831f0666059452c87c310d6213c1cd85c106ba1c1432586ac8087070c1608177063e0ccc53587870432045c021816686bb0b04199817700c607340e785af14ba18bc37b864f0bfe192c50487df079d0c860c980fa863f0734397819b82ca2962021c1cd058205dc2e583a500861cbc2aa8a5880870b040e681770432074c453804302f601143a6880d00a628ec08b82af0666070c0e787c30716204c2b185090e6a066c1d68a4e833714240e981cd039e172c2e081d1095215840a584d10336023c48c842d1766022c7b984ad101e2fc2160c2190742074c0e681c3039e0e6c2e083a503a225ec44b835d06422724382864b063e19943318997029626f419782ff023e141c5ab8529130e05944e2829114d61e1c8808167058201040ea82328a5301441468cb902cd0c7e2e0839b039e0c844e48705039a25ec1ae82190b960e944e38555138a14a418f8c468a53073c0e9889705221434183872d0c96070c29446c38c461e6a2c5c63f0a6317cc37645298f86213c3564321839a073c4bd835d04320cd419089c70dde0c1c28685290dce1cac0e781d3112e16e40e185cb074a0e4c2aa89c5052211cc3e1884f0d5642b433a86070e4914a60318ca486431bbc031832106471b9c65243218dde171c2dc83a107260c8439287210d6e17ac31f86ea864307340e7897b04321a1c0a789a080c716e40e783930d7a018c39083210d0e1a141918529043214c40bb89bf02ae2682298c1cd142a054c5284529839a07442e0839b0d7a1c0c0e981c3039e172c1d28a2911962c1c4d6894b15fa2b143958567068214042c582fb06c61554581829108e605b2191c6bd0b820e6c38181cd03a20c8c1c2852902f22d7a294c1cd039e25bc1c3c14f13390c8e0e681cf070d0c8603185c107361af438181cd039e0c841918387830605f4361898086471af42dc83930e4219d439181d3039e18cc1918529070e05e4449847308d626bc30b89a68a530e1428683070b820e6c35e87030b6e1cac298852903a6070c0e785cb074a1edc42685550c6e1bcc0b6836702f2224c14889ae86cf074c0e6889d052228aa191c5c107361af438185b7070a16e41c987230c0e1c8433a8367064518ce0e681cf145a05e44d845b7839a073c2db436783a6073c1c3817906ce224c4c884730c3226ba1c3c1d3039a2274239846b1456185c5114385839a073c0e888ef02f2240a191c38507060e1c2988529039a070c0e785cb074a14343db884d106e155431b86f10c6628ac0bc89ae86431af42dc839300c61c8c30387210cea17041cd870303a607340e185cb074a07442aa8839064228a44658b0712962c14581872b06820c1c286829108e61c440d787c28643074c0e681c306420c8c10c817714b62974453879914b120e60e981c3039e07444d689c9138e225c47b89c506420c8c3ccc72b060e143414884730f861c4642788390c6e1bc431945af82ee159c52e4219839a073c0e8890f02ee23da07cc72d060e143440b86aa80c717041cd86bd0e06074c0e681cf0b960e941ea80632212232c07c82190522182210cc1cf135a17041cd86bd0e062c1c2b38341039a28a42c6836b0e52070c2e583a504321f0c43c87110cea16bc304c555160516be0e181d11296074c46585c7074211cc0b6850d0d722c1210cc1cd145216341b581d11296074c46587290b8e0e840e182fb060e0bfc5628b05157a059458184730d7243c433a868b15f61c4457e84fb11ad05962e583a50aa903e62e0839b0d7a1c0c0e681cf07aa018c88489ad160e159c1a08a290b1a0dac0e8894b03a6232c39485b90386172c1d286070c722c0c305829108e618244708af50432117c23280bd0f3216bc0b6875502ca03e23ccc5010a162bf41e38aee8e7303e43aa8738843317041cd86bd0e06018c88485cb074a181c31c8b030c12074c465860b039a28a40e789ad160e0d041b581d112961ca40e183930f320a1c0f5821914de07dc0a78ac484330a44028830304311e6657a8607220e172c1d28639160607444a581cd1452411c13b814f0bee318461681510f31018e0e681cf0d8a1b040315109839a073c35f85b78b6e28ba883c5b90b9602240468464a1ff04cc0b74b39884a234c2098ae704d60ec23fbc5f30c8e151c3ea8b390dd91d0e04083250a721d0c38487f6a177435401887e707810ef621983b3076a0f8420b90bb077943f61498264a1f715bc3d94a058ade281209fc313027e146c0b950f784ee0832879c59b037930162fa8c04a1e30c5433386ba853b0a7408750eb80fa1d32873c4c3098e0b5a86cc5ef04fe0932589c85117a62c4a86ac0310e99432601283c4949b020452650bf8fe6035a3b4c43904d21da2858c3dd08ee) (ReplayFast.packedGroup 6 0x25c20b6c1cd03a2073c47485c703861f5c0b6870105f60c1c386896d12fe19d455141998b820e6c3828508832f073c0e681d111d214042868979036a25fa0cac0f9039e010c05d818303a607340be888f02ca25f423982910e5e074447480630386192c0ca89810ab20cd437b88690f6e141c280850d12ee25e44bf8667036a25ac1ea82ff0b5906562e0839b0e0606542f98c5e832b17041cd87030c7e1b342ea40f9808602ec0c181cf039a05f42dc83930afe160c297852d0b0225e41ea89750332073c02180bb02fa060c0e6858112ea160c1ea839b0b82188407c8335065e26044b586610e0903e605d8043030605f40e681cf0b060f542c089750c4a25a41ad860703a223a42bf8979036a25fc18381d3111e05944be84730522070c85640f7a1aa1f9a05dc1d3039a172c1d280bb113a065c0b28043070a03dc319850d038607340e780bb12de156c0ca80f907aa160c3db8837109a0c1c0e9889d14561ab42eb882081f3010c1c280f70c6607340e780bb12de156c2dc81c30726066c0d787250cea03e20d7c5cb074a15540e680bb0c0e0654021838501ee18cc28681cf12de156c0e1819b0f6e20dc51583670c69066e02181cd017616e41c9857f0a5e14b42c08a271446066c30e8621036206bc390868d0ba906be38981ae8363113463941af8b8e16e427a419b8b720e4c0ccc7250e461a4434681990be217520ccc5b90b96117c2748c6e81ef06540e680bb0086073c0cc819b01ee15fc2c18a27036a0f520cac1cd0176172c1d2872f0329066e0e680bb039e25bc02183850b8e0e8428385010a1628945138a1f036a0f540b2836703361ae435d90f10d16198c5018a0b0b6e0cec08b82ff06ca1f3a0cdc1cd03a622740e7896f01320eb45104199839a074c44e85cb074a065e239819481ef010c0e681cf017625bc2ad81c30f6e1f6443487cb01ed06562aa8a2a81ef010c0e681cf017625bc2ad838500c6171c1d080f70c961aea07bc1cd039e25bc1cd85c114ca28bc3828663144a046425940bb80860e140e981cd0386073c1cd85c103a205e42c2889301760f543948165135e11cc07b87030e0a317c32585f1032a18cc3318665135226540a585570a0e047c3ec8bf30f9614d42574195839e010c0bc8165135e16140e680bb07aa1ca40e9889308e617041cd80f70e0a192c3818c5f0be20e14183850d038631cc3568527102d03de05d8063064503d61cd85c10bd6317a05dc1cf008605e42e583a5017615544d740bb839e010c0bc838501ea06540cb860703a6073c0bc88931322030c23982910e5e16141c281c30a1a02ec0e781d3039a0e6c2e085590aae14944d989a90e061c1436680f70c4203a425e8bca832b010c0bc81cf0b720e4c0ca40f5808605e42dc81cf072603d40cac7250e4619d432181950c6606642ac89b30d9a03dc34886931356055c4ce419980860e14286830703a6073c0bc889308e61cbc2c281c3073617043db884d0c6e192c38284d0832b073c0bc8195070903d60e781790b0a0e14303861f0c4603dc07a81978c660656176838681eb143407a40f7839e0e6c2e085590aae26cc4d4865f0e0903d60e981cf112611cc148872f038602ee3db88370c69010e02185cb074a18240e88043129603d4582850d060e066c0e789ad03a6232c0e68a290742070c1d2829108e603dc05d8339067a06540cb8abd14f628d40208051222a29ba07bc1cd035e28a205dc1b108e60a440b6838b033203dc0d680ba81eb066c02181d11296073c0e988cb039a28a403185c7051a03d418182fb05fe29bc5628abd02ca0bb458183d508e616344b381d11296073c4d681cd1452070c32586670cca2bec5c285610a0e2cf20cdc043039a28a403181cf0736172c2e083a50e5e1ca43958b5b16060f545c286cd0c72185445640f580860b0414680f503a2252c0e789ad03a6232c0e68a2900c6171c1d081c307160cdc3c5890b043229bc02886fb15f6066c35d421980860b0414680f503a6232c0318165043211cc58142c1839a28a40e7836b06c60f541768ac4851b073c02189ad039a28a41cd85c106720d0455e85ff170908660e8894b039e26b40e68a290b8e070c19b890b12ce066c57d85610a0e06c40b6419b8c96198c5c285670ded03d60e988cb05220594581404380c6074c0e681c3039e086416081770666229c02185a30b56169c28385010a1a293c5288a5b01ea06d41ea828d063e066c3e1431f8b8e073418182ff13ca28243338966851b171c1d081cd10f221ac38686750d6e192c33184ac836b171c1d086850d7103d60e681cf06b20d7c50a82ed07a9010e0e682c102ee074c45383330432018c1d081c3039e0e6c02189e500a20a34181831f07aa0d7452c872f08e60c841ac8a1505da296c1c18a3501f6045408b876f141203d43d686ad036a192c0ea82d887070c0c1468051039a073c1cd83a5011e025c0c983cf02ce09943c481d50f5e06d2190c303051a01441c5852901ee0c821aec1d3039a229c0e185cb074a18e430b835d149203a44fd846b0ed60d6c5aa8738863f086418181d3039a05dc453828d00a20ccc0e185cb074a1ca41af85290f860e2c0c9887901ee03ec2d284730d522964303863880870734160817703a6229c10c80630386073c1cd85c1063e010c1c182fb060e0bfc50a8a5b1412)) (q (ReplayFast.packedGroup 6 0x26f61bc8bf89373100c5a38bd3070526ce17080f489c7138c1ee49b184a22462349c0810d2526be255848e935b020421a88d521010c3e18786ba93573e1c0888e9a916f10d445b49a9865609324d3c42f01d9239647282ac933b135c41e4997886a0ea24cac6f7213e3224376499382be060c15643bb877620f24c8ce7f02223c5a4c0cec102223ffa4bfccbb07f925f601590eb086a1fe4437497b8ff22c924bbc0791af5240e0d6890292df167c0de496b8e261bb2146c07905760a324b4c1a1068e0d4412546178f521f1430b496780f2435214fc29f0aa9252e2558c8c8c2f003430b48ff87c223fa49bc0770e9524ce3f980d4922f063c3ca87c4922b137417085a4921f10ec485c2690751240e26e815e91ff03bc03748f78c2a0ab245fc07d005620dc0d688be91eb00ac03e874a91df0844185820c9127224c20a48d785ba235a472ca370f7d23861928d8891af057c84981b90fc620141ce48d5805643aa465c0fd016522fe86880d485f70b9c108416782b6057c17d816691731f9c406839c80cb0b7c03248ad89ae2a4c407489d89aa0f0a449c38704fe29fc0764879841a0844185823290ef1c1c2394871900a2ebc0dc886b82fe057a434c2e113a104be006810510d204bc05a48698016041423b806c90cf1f1c42e4833805e20ca427c535010216ba19ec33d00dd1f663ec806a9073003441c484d90161baa41cc0fd10361654072481b8016003440d483789ae00bc1e2483389ae20866228c8c903703f455680e5102f0dec0de4815805e204e4048c8c891714d4325880d0915203e26b89168fef09e410847df89aa0f123ecc95702de147c03747d78b6216ec27747cf816602dc2bc87b28c770b5431d85c709dd1f2e26783828f870f8426783628f6f085c6744421810e108416b843f08211ebe20a84110b1e20523d6c44b08411e66059899301711e2e18a86ba8a2b0c4c28a90a88e6b0d341a5873507320d341a5810d01651e2626b802f15bd1e1e017874a8edf0d2c1a18b588e730c4c0a2473796f6123230fc02f0c3d1cd605c84810165109e1b682d488431084213472d8422272c106472b86da1caa10cc38d07320e5c177906082f305e410c896b02fa282210cc183043105e64ca8abd02f2280a395c36f165d1c4620a90ab152d1c0638986e28df72ad4500815112651bde2ca81ba8de71bcc503814f126d1bce0ab815311fd1b360e881cf02851aa63548e0f056a38ea361c2db04150cde04283368d6f0df439146ad84f22f82354c2b70576380a353c535091d1a4e29a83fe8d1b1cec0ae468784f20832342c44d082a2c4c2084665805a192a331d07920ed19862b485710825197e15b8b8a8c9702043a64637856e2c3231ac08708821084208439d878a0e7424846338a8e13dc39b8414895b0214257833718e212b2317c4e90945189629a808120f9188e08881c08c3f02043c746198e0e1b2a30bc2ad2082185618e826704990e562178394866f097c19b4609864a14dc5d74427884e0b5a2ffc54d008517f619285370cad16de5e9841484b3096413882488b5f202424742ed80fe22e20e5c1cb05d903e60e580f88b5b01fc65545ab80622cc22d3c02d148916960178af08b47021c59c45858fee0d022c0c2210d4d15fe0408bf48ac70f9c5e04561811a23d22adcbb5165d156603f89e0865f11d419740a5802202922abc5eb1065154e13a8ba08aa30a744f8452f977a2cba296c51b21fd14a601c90f6845f132c1d9422d845e0e7c1164527805632a2292c5ef14a514362f58866881f021c20745099772305a283c58f137113de2f88a8089db02245c744b381122dda257c643217112b63218a86892f17bc590447384f22f5a235c03103e10a2e01b828a82d70dd40b5433b8bea0cea1c5c51921e10e1e04490d8870b022c82343838bce30221b3c37f20e10d8e2f38b4e86bb14744b3435b86e631b21acc57711c90d062fa84ec867f083c108821f043a31d219ec31702dd0cee046841286730d4c2b98702866f17cc5e4433584f239b2197c47707610c8e1c8839f05d50c862a985b10aa10c7e26e83c2860f390c73184331c910c0e2e782ff883e0ec423b841085db0a44239833e8583020429a886c851b0f4c3ba8006843305dc4cb41c389ae29320dac087082506c626a89a2835f17942ea419b84ce03a2061c1d3039a292446a80c315490666013885e832f282445f80c3151906562ee850482db191485b416588aa41ba07cc29108e6206a07ac7090d0502ee24b83fe80c707340e889151436054c52a40438b8e0e840e981cd0386073c1cd85c103a2018c02180bb030605f4474888f02ca25f4397847301f205b4303819507aa03d41af87030d52260443887010ab20cd448587d70dee143432586bb12fd06560b6860701f2073c02180bb0306074c0e6817d111e05944be84730e5e070c1cd85c1032e065427b88370f6e15642ab898112ee1c0c38286cd0cbd06560e781d3039a223c311862112d203a44ba80c7179905b60e681cf008602ec0c1817d03a223a42dc839302da065439286910d2625e40a9896c832b05b42e780630736170462f8ca482db03e40e780430176060c0e981cd02fa223c0b2897d08e60a4439781d111d2018c1cd85c1032a1c144c08559066a06641ea86e706be32bc2fe897302da141c2858977075a) (q (ReplayFast.packedGroup 6 0x24da88ec4d909191f262f382928ef732344fe880e86a30f8411740a986a202a40d044278612109a37dc4ab0ef60f4a2fec4ab0bf915d63e487092239051e0f481e5055e084c49441438286051c2ba81a688b7022422d406589aa0192379c6f30df542462b4859305ad063e03e818e84fb4244247427184fa09c25edc5ef0bc22f6c314477f8efe14e429b8f08a24f00241265125811a17d463e47118cc21c42891c56b0806153a88fc08d0bea092288ec6cb10b220a288cd11906411e863f887a10f9138860d68e20a1cb43940af511b8962153288cc54d0ad6301288bc5550c5944562dd84f4a21b0874886511381c625bc073511180720822887c57b034d443612b81e4a217190400590b70945442632084a4a20f18fc880c6710cd6147418a86b8a1ff02d423d80dd0e6543de0b18013025543ce32084bd09451c4628787108e0317ac38050f18ad2143c2c782d6a16f42dc1d950dba1561ffc20a50d9907a436c34950b997a6108c1d58414a16f0ed45e984a491cf430447345058bc61412856c2cd03cd318615785c58b8a169a55ec7a90f8a2af40fa4a6b8bc63c9a45bc03518c11cbe03f88b681f31cbc07c41cb8e5e072a3b4c07f0ed1287e0428a6a852700d414945b7811616da02ec01300b918ce2f886328b030e7c2c044bb822212ea17dc08905f50a062f282808fef00ec50f46ad8bc21fda31ac5ef0d59096604282588a1317b431a44ed8a1200e427650a180762cca830c03911e51a7613c85e1041911e623c862884e309c416a42a385461a7252ac03d09da022452a4cbb84ce2a5a55ac5cf06090bee2f2803904ee13b417d90608913009c03e874520fe424c25481ad09112146226885091cb00b43a482dd13b62ad40fa487180fa39320c2c31d092d060601784d705ba32ec43881850302239265dc2dd005e135c3a2886d1976276a435c86b0559423616e86088913279420d84890555186e042861a94cb02145324b8d89b200b45c68b8b0f8a2c74846818521c942360168a3f02fe2e2a840d0a90b76069a515c02d145541c6044824aa0c314a413b828117552c1e045844f00762c1a4e8c3250a6e01f44e847ab889e1eaa535c5f314d5417e1628c22a08f10cc2bf4fbd885e20827b9c7e30fce41fc60c8ca9961a32a40ef4d71882a1b5c3134c61982a2e6c1108b4904ae318265dd0930306057a622c02f188921c601784d710e212424d2c6710cd60abc35282a9134a1a0265cc5e506d11cde26a8737091a2014406904b0f8e32a45864cab85ba0aa41568ca9855e0a940f3821319651cde26a873703bd32962f78f4e98eb079c0f4821f04c10a061748281042131c62998c6d88661e22630c55305a9317e2f2902c838710cc0e14c45810220244ce4395872a1242616c5ed0329224e2fa8892981317947934bf98dde1d125fac63d218d2f5e31e86efa0fe216415586ef0d9106be31e81ae97930b8482f4bc185c2136457e4bbd8a6e3eda5dcc7a916812e360168b8d0e951b1e38486c6976b14d483b4baf854204325d0c73b09192e3e0118ce093c32784125486790ce1b2a5c6c4d917190dfe1bf8724971b1e0406f8a3f030212425c5c4d905c21d14436909320fe057c0c18b1c970b0b8426c895896f700a403e8ab98e922ae25bbcb8d10452d7e4c690ed05a92d6e16f8ab88e6306b43984b5782c60572408c32511b22dec0ef47438e8624d44084b55810201f4723418f835a063a530c53514c21a4a4edc02d05ba276a0aac2ad02aa063a5a7c73505a526f62f189bc967b045408945ff872617041cd832d0bfd2ce62998b3180fe42322fec2b90bf92c863d481f29627166439147478bd61d1a57ec07d004e06b457e8744960f0f6c2db83de960b14dc19289e580fa009c0d689e50e8927164e2869896072bdc5864afda126057a51ac52314692bee41f80f495eb15d4399498d84b62632578c4d90e6e2c72577c32d00850a4e5cd82928ab709e42f7855a95bf38941b48e22958b17c488845b7870a113c2db8ae6957b0ab455ac267063a0d02552c0791add2a1e12e909894cb29945434aa384ba07a254bc5f304992a4e29c83fe867319bc19c866c8527305459d82211692083c0f3829306ea0f2c16a4a8d8796017a467c8cf055526f634f8699137a0f7a543c5ef0c352a0629c832514f706b4852405d80420172535c61b14cb097481f4a5d804e339a52dc25b14b30b2c0f44a5584ee156a529c6710cd60c544f544218be21082527c01f21d529164f5866e8d0b17b434246ef8dde2912524c5f10e8d291615786708fcb00b416e87e49477178c1b44a3785723c0a51ac417067528be18e82ac945b00a48754a2b85ba273a514c26901b1289e1a182d2944b0ae41544347868e0682511c4e907bd28863a48b4088b3116422382d6943f13ac22c83de943710e47de4917922e0ab250ac535101a1fe441e84cf07be10bc83b49c9805a2722244c2af032212240a5816102b528260e8839b039e0e84168814a940f01e46b847ad80423372097c475025d10863d685450a7e1082501c02721d527c60ab82ac93cb1e4c0c749e184920c7441a47ad882a1eb420949d1835a42824e4c2dd1391272e16e8ab8937310544dc84109393003447bc7a90f8a23dc0fa445b88b60e1c3dc827f01da0dc487949c78c2a07d2449c00b001a115444949c58d3e) (ReplayFast.packedGroup 6 0x1d3e8a68b6883670e840e983a503a22194118417583a607440ba803320a206cc3a783c900d91d3e0e981cd02ea00cc071826720a210bc25981d120a6084c03683e1185200b40f887a9211e0f0462e45ab85ba00b484341b38eb606cc0e981cd09660da4614817503a600cc0e881cd00da0f843ab894101c6099c828842f0be616ac4e482dd046a037c43180430e9e31a20d9c1750066074c0e684b303a20da43ad9053042601b41f081b318351d6e8b781748b5700b465689e0895f1d4c278417583a607342598c2903a6073425984af02ea00ec1c280e301ca16ac8b683a1074a08c462383c78742074c0e6839303a20b74175891b13ae22a40a8805314d20f1c46045ab985200840e981cf213a099c6398b9f00f6004449887a911da07d20cdc07b10a905d62578c5d0eb605d401281d3039a12cc1d083a5046230a448e88ab182600540cd8c770e79066e0e981cd209616ac0f8842f033522ae8a981d3039e172c2e081d1213a0ecc1d881e706d210b449f894f190e135c45580531241253e1d0839b097e12f4169493f8c86171c2dc85c1127d247632191530b8e16e40e981cf0b96170402a805722da42741d983b106d210b448e893f89de124c3489160923b074c0e681d110f60e841c9888502ae0bac43f475ba2a6317425781d3039a12cc1d083930eb60bac4a7475ba2a60e841c984cf05d60e841d2823103a6073c8b4891d22da42743ad88ed85ba311a3adc0251722004403c878e82eb12bc62e81d3039a12cc2e385b909ea05d43d487c50eb632b460d889185c230d23adc5f303a6073425983a107260bcc01281cf0eb60c74126826703ea30d426e8a1302ee267a3adc3a107260bcc3ad82ad18a51d6e01281d303a2137458e88c3127e306c02881f282eb074c0e684b3095e0094847875b11220f0c01281d3039a073c0e88cb1118a012402981751219224626e8835951e30d23add08f03a6073425983a107260bcc3ad802503a60744461893f00a60f0a3add08f03a6073425983a107260bcc0128a470eb60f0421780e5001631dc5f2874a8eb700940e981cd039e07443ad887f11da2404024817582ea1d2a3adc02503a607340e7804d00a61d2c448817511351d3e291854718b2198e26c8490895f07343a781d309662da401685b90742172c1c982eb16d60b743ad85230a8e2dc441a8b6f0cc603a4217845f095e0f143f080e120ed12be26784dd095e2e02331c1d3039a12cc5b4826704fe41045be87a90866198a4a0c5b903a607342e580e522ea038a41ac02d03a6073401d80e501c610bc13381f5219e41da3adc1d3039a12cc5b48b6b05ba1d3c0168043063a0ab43df8aa920961d6c5b7803b106a038a3adc1d3039a410413380e301d2002c217875b14f11d3e0e981cd09662da401685f307420e4c0e88b730e9e010c18e82eb16d60b7415687c712822dc41c28b6f22f7135c45c4941855a1f1406f80810a6a20f448b815112811d3e2918b7303a607342598b690be616e42e0854b070a2dbc3a7831d01922daa3a7c38516de135c0e981cd09662da4291802d049a099c3a782dd16d527d603c89f4a2ab455402d5179973a2e425f2c011002a004c8b281d3039e2e1c84e8be48e9300c43a4846a987f152c61f517788722ed28bac27f08bd45ce5db801b176545c65f88193172d45b68b68c28a2df074c0e88898a2db085c60948af83a60734457516b87863072881c6cd220605128b4c5c70742172c1d283f3046223028b3cbc3183a16e40e981cd0b960e941c98c65050e119c13488ae98f731ec6105165839e074425f8144a2c72aec5125161897a2aaa8aec1d3039e172c2e0915ca2bf421400a8abaa2bb0ec484e842ca2b70da42ff5159886625fa61fc23500852b3655d82aa8bff16e42ff4a398b4e2efa4a7c1cd03a2283449d890502ae253a506ca39159a05445064a3982a6053c51c4ad3987e2fcc15c8c7e948f135c26e8c90928f16e42e58461039a2a544aa8ad3029e291a4a2c945127e19dc4a35157802645563af873c836730ec0d98c52995b0b741728c528097074c0e8804b1152011448d404b83a60744025804710fd31ee21a8bba952b2a5462a915118c92a5621a843b18f52a3e16e8c5291fb054c0ab88fc8fd71fac1d148af951e22bc06289f293ef153c021492b984214d461243e587420e4c17985b90c0e1c942e580bd08ca07340e883e5125627dc0a78a8e87cb0e841c982f303a6073421c83e5190232b454a51538b8e172c1f94909835a1dc60e689091421030e0e981cd0ee2030a8a8c43308722f0a560c3a1074a2b0204dc39b074a026a8a7c3a1074a08ac829505b9726416c5f6514d977624645c8514b8d522eda8a4cbbb183630945e08c348e03190c38048b19162034444f51478a460c74021514581c603a401d845ea28745044c18b2d05ad450626284c905ad44fe18c878b853608c21aecc6706ba1e2c0f34b3380662cca89ec57109992d2e63386b886f744dc108837b05a908961128b4b00e544ee04580eca2731ae44f58519094544de10782950421449e150810e9c5b082c10485cf224d389e7148e2d0866389a7d7c1e10ce12ef689b8bbd1f5d44de29a85391f8544d6043800ea267190433851318a6a0622897c481076144b614b8248a257021412e8244a253095c11281e4964300a459089378052)))) (q (q (ReplayFast.packedGroup 6 0x303c6068229886a0b74508404b80e6021481f809d012a073c0e9909b123a16e42e081d102ea152c021823500961b34201800b028a0eb4498404b913e02541d083a5008208a4257804a913f0e841c982ea8d9b16e42e081cf03a601cc84d854b00860c740e68b7116e606b429a89fb114e031c85244af8d9a0b7425746cd812a302c00a8b68895f0254606801516d5100e04a914e813b02742018493812a45cc0ba8bcb03a2074c5db801516c222645e184d7039e01cc84d8bc7123a107620b90d888070e1c07c839b07260cb21dcc09507722d9c00d8b64877302541d0839b074a0e4c00a80130839027603981cf03a6426c2dc85c1013a020c81f80f9077208d44fb43b98b72074c0e685cb2289027604a8073039e074c84d891d082e000c0e88bb722e62f1c5ea801502ea2d845e588991786454441b906d1649025603981cf03a64272039c3b9173e005c04e8073012a253a04ec493173e0ee4201809c89272e7c00b817517f50f460e781d107a10ee65cf80191825027600b801116ca2e6c0e881d311322fc42e385b907420e4c5fb84ef09ae027417583b88807171c2dc83a103a607340e7839303a205d424982ef09e2100a249c1750b8e16e41d081d3039a073c1c981d122b617942f182eb09de100e04e83b902a21484049887e8773074c0e7899f0126230a04ec1d3039a073c0e88157118a024c6584073880602745ba86cd07660ec40e981d111322e6c46d806d001200cc039817517e22fac5d983b9127e124c257842f086a10ec5f9906f180512be5f885a505ba2fb21dcc17517e2133c26e83b9180e12bc3228389094d1b360e981cd039e227c0498970895f074c0e681cf12ea024c451407383a2074c44c85c70b7213bc49f897303a2074c44c807311b62e6c49686cc813b074c0e88b8716ba05d444c809c880707340e884af008a0124482409d87260e841cd83a5161e171c2dc84ef172e135c4a040958b8e074c0e681cf0b96005c0088095075a027445083f3173625b40ba8bed08062faa4b6c96d12e72fc426b8bf692db2e6c0e781d1028a052c0059053125b0784000896d09ae30944968c4292db000460e892d1875228626785c70742074c0e781d111322d940ba814b16e60b3426c85ff0d762e043219096813b0e841c982eb05de2e6c2f28b6502ea456a04ac1d3039a073c04e888f012a25ca04ec1d3039a027404988a0929f24fc00880170b8e16e40e981d1129e22641e68b6502ea456c278494f87c200042e385b90b9613bc1f9817517362fb45f88beb05ba0f0c55b815e92830e840e981cd07260744452890d008a2d745cd8b9305d62e4416e8a12927f074c0e681cf114a024c4bc493183a607440398d8300d904a653b8777025123b61728cb291b7074c0e8800b00d920960e981cd005a008447684b316d1100e16e896d0126226a048c4d703a6073c2178403104a26fc04888da925b0b740a3492b93f2053c4964863804e1d143c98862923b074c0e789e8875327941d48909863a32ea431c1ad030e451c43148ed8042009c5b048e78a722792460c4d710d922be0458c8e9157136443648a98a461e22432c02d005e3072431c027035a2c623adc03d0c091d3e3848adc8b57239c10045678b7217042a6833a8a0309e461b44db806a01b21f2c02b0e950f4616684cb029506ce25e910882eb04448b240f9811205d2031c3d1017e0f1c6238c29195a074c0e781b307420e4c17585c70d7616e40e6839b0b9617041d281d1035a284c50c889b120225b428083e509b619dc50e87250aaa1c143038a1700c6159c2fb80f887cb073c0e6896d03a6226c84e85cb0b822eb403b8093013223942168a0e87a302fc1b441b3817e0f1c1d0839b05a20e4c17581cd03a21bcc64d8c13056e311a05fc1b302ea0e841cd83a50726179c2ef85e307920f341e882eb050e02fc2d5800f02220b4c8b7823103ce2f343a783e518351d3e1d0839305d607340e8874f1866302c15b86f28e9f0e841c982eb07c916ae05f85f3074a0e4c2f381750bbe0a1c126831d049216e42f1872503660f441e683c90ba20e6c2e085ab0e0a1b8a2d5c5b90b82148c2a58c05082e0eb4007824f074a0e4c14383a105d6074c0e781d1022628240a5909d03c201ac3a783e5177e2f745e48bca817f0e4c2ef85f30b72178c39285c707421ae40d983d10ba202fc336866b0dc6279c0078499022502fe2f983a50726179c0ba85df050e093418e81b307a20f341e485e30ba21b5405f800e87cb074c0e68cad121206b445780c7113502fe05f84bd093d030e13483e4817f0e841d28113017e0b3458081e6817f044c3ea85c707421ae41d28393050e0bac0e981d1045601ac265866f055e02fc2d580c3125632b402588af04d22df22d5c3a107260bac5dd8b61177e0b7402540bfa2921d6c016874b188e16ac05f8e968eb71f143d48cad18f20a9c8b68b6a836706cc1b185e7078d12be0e981cd03a2227c026887a878f171c2dc8369095d06ce0e981d1036601cc3ad8b790eb6218c062c1b322da0e841c982eb078e311c1d0839305d645b406282e1147630d242ac5e318810f1e0e981d110a903160e981cd05ba0f1c4eb88a9018a299a431c1751d2d215646088a900a6246a3adc1b302ea074c0e7909d0eb60ec420b81e5049e2f3448c8b9e8eb7074c0e8807316e9) (ReplayFast.packedGroup 6 0xbc39e8aa9008612f403585c70b7213d41d081cd07360e4c0e882d905de1bcc569881d2295053626e8c7f103a2f62061c06318b902fe1dc80430952018c03585c70b7213d402581cd0b8207442a580bf18d2316462a84d9091614d44ad814d14a102fe0358a47005e012c39e87451552422405f848d103a03e45e540bf891a31ba021c06300d6171c2dc84f500960e842e583930186010c18e81a5045217442e986d905de03e42308adb03da00bc52380bf0e96251c3d4863104f2099c8a48cad03e90bce0179044845301ac2e385b900c613d406181a500860c7402583a103a607341c980f918820bbc56d81ed005e291c3fd873d017e19ec5548229103a32b42f08c2083db2b6c031806b009631a461d8c59178603142448af0834b191c24f40c580c6012c8b888631785030e031806b0b8e16e427a85c10636172c2e4854a80c70e6c1c981ed00860cb407c81d103a62264412831d00d60e8417781cf074a030c84e8adb00c608c4597823503d20abc06282ab188d03160258aba817f01ac0258bbf17ba2e2c5e540638be603e41c983a105de172c1d281e5046a08ec2aa8b2f017e1e6c2ea83c700c61b642018bbf0c520bcc24940c387260e6c021832d01f201ac1d082ef03a2074c44c85cb074a08cc1c285e70bbe02fc2578639050e02340d283cd179a03145b480c316f90e160e881d311320e841d2823307360e4c021832d00d60bbc5b684af078e06920f6c5b90b82182c1c2854f0a96191c86681ec85e732b444841a5893606920f6c5b90b820e142a7854b0c8e05d4305806b03da141c2ea83cd076507b62ea85cb074a18e41c9806b07420bbc20181d103a622642f3823101f202fc1438085092607b41794385893a0e1404680be870b182c24e85b90b8e01ac2a384f10bfe18ec36f85470b72171c03584f1070a0e4c1d28341011a0a1c1c1842f179a148c02583a88c77182c2ea45ff8b960e942ef844d10a200242aa8d710ba91276305839300d616e42e583a50e4212742ef844d0aaa189a24ec39307360cb42ff8385074a0d0404682870bce00f4007849d2195182e2e785d32196174c2e785b90b8231042a744afa2da2dd20d2c1cd03a2069224dc49b02ae054c877449b839a0744490814f13c5124e1c985b90e4a124c4af8a910c16325a249c5c707421ae41c985b90e4a073424989f3143a286430586771969124e2e383a10d7207440a88945193d100e0e681d10926250c4ae42f3839a0744201892a83db07340e781d105e6055c0a990ef11d207b48bc42f3872616e4035872507420bcc0e681cf03a2257c462860b22f20b9465a4493839a07444ae815702a62442201c1cd03a223f21dcc0f915b503ae3128773109d02b61d081d3039e0e6c1d2839318de426c587409588662002035c0ad0c8a431c056817500d602541e8886501d60ee4053c1cf03a6426c1cd83930bea03e4196804320e20d042918c77049e099c053804b17261f945c840a787420e4c175804b014e064c5ce87e517d9029e02582010f221d8c0e681cf03a206240538417180a10bc3fd81570a410ee60e781d32136012c61d8c1d172e01e447240eb877203aa1e8c6450bc6432a1dcc3a507260a1c2dc839b0b960edc2338341117a1f52075c3a107260bac61d8d9522cd02b603585ff0be2190c0e781d321360e841c9809505d6171c2dc839b0b960e9486590c7011a03e42f1846708220a1c43284ef0faa105c54b824904ca148c18e86dd049e07f435d83d115b6012c100876320b602b44f28bba815b012c4ed406b87420e4c04a82eb0096171c2dc806b0bfe03e41b48643218e178c277822917762f0c5e58181177d01ae32280950b721704863806b0a9e03e43a985e3015a05d4025886518ee1d2c3e283a107260bac25e80eb04522eec5d98bbf17b20b7451240ad812a1914863806b0b7217042a787530bc602b42e58860815b31dc432804b04021e441d283930b7217042a780f9050e17cc2918085049a0c740c78bcc80d7191486380950742074c0e7839b074a0e4c0e88043065a03e43a985e30772021484e903f045602b41d984a522a6002c03540ad923a0e841c982eb075a24c45e6803f0452125405643b98b96170421683930736010c19680f91706010c04a864507260e6c19685f3074a431c07c82870ea6178c0ba83a1076a12f416983b90476012c432874d0fce0ec41f091530806002c25384cf179a45ac1e18a9512163192201c3a107260bac02581d303a2003c0358495042608a451c8bba87730e840e983a503a209240f4800904560ec40359152812b16e41cd85c1072617948ad8645219632e404e407389d20e0a025c04b012a0e4c1d082ef1972073c0e98073213616e41cd85c1072602762a78aee812b012c04a8073039e074c84d85b90b820274006800b207e100c1dc8ac102ea30fa201c1d30096073403981cf21360274259849300161ab42e385b907420e6c1d2839303a22264114863b09ea126c65c8aee84532a542dc85cb08ca07443b8894702ae08a204ec04b00e602741dc808511a1027604a83a1039e0e6c0e8910280970e841c982eb013a06b4025422982a224f2025c04b095e073c0e980732136027405e85b90b9607441dc889908c202540e6840300362fac5f8822917d912be04a81cf03a601cc84d8c1100362fca201c1cd1816)) (q (ReplayFast.packedGroup 6 0x164423a816686fb095c0b2837306fa0932494c295073e0e442f9839a9243165c114491d8952105c530491b83d20794157821321ee27f402e49118b2e069a471c79d11c62c72486c645094a128c29d84e102cd21ce0058009097e429c2e9841310e60eca482c07d035a135c6c44873875a129425085d309b5168e43981f0840b080c10285a291fb07a4615829510b11b5e18b8230890711f41f941a787620ecc23a857c815713e42bc800f03d202ac0d3434d8af205120d3c34d034d10f629f86d702ce120c21e48f98be218fc88248db811a122a317c4bf0c5d068e0d181448a2b14540a24873818e016a355c3df216205d2207c01d081e1094217904e8cf301e4008874487130e241da46318f3a13743f1883f1365160e31883df0e0e2b0a1b2c58306ca19e438688730d552316196836f0491066621c807f03310d4e37f835318ad230e1be8720917b12e41da48a78046085c16f86dc914b0b7c4e748a3889a17b408c85df097212d40a681670012139442848a186da0e4a1a2c345113f0cac0b248918e4630b4390406180c2434a434c47d02cd02b624080ac82a321a40a8892102ae246a0a8c14f02a229a2434c9e311f2054c4eb48658d7218f433848638d7608b4118829b213121661a1836f02c9196e83f908910b20aac247865b0d91218601e85e7041a2db40f381e50b470dd42d148358606209625a81668fff2e54283840e8fd7002420881cd08251f362f687bd884a0b523d0c4b51291156e25e855a8f0b11ec893477387320e3412582450bde0a1a3b8c86916391cfe28e847702cd078e17081e28e7313ac1ef4711890a0ec2379c5d91f411b860408acc8dbf15f41d946dd856a24a2222c44502cd1b6675a82b51f010aee36c82b505763e5a36ccec5056e3a6a366c02d02b11b063e38a1485a31ce416846858626255a33dc111097e010a33bc5e7070642c42c881668c9b00a483181ad218918ee01682dd03ea42540af46398be617bc39146338f7e20144cc461b88721e84200460b972a234c2548fbc8af715ec1aa87b28bff17fc6858d19057233ca2ffc5ff1a6a0aec67b45ff856e0ad468145cd8c8617ac4b545cb8112021466045c98b2e0ec423a82288b8f190425e80428b830e5c18881428b7f01fc21a86a08087010c25145b9876a0ecc20b8b528b5b003400580e68087010c85b45a380862a32138c04304e115f602191408acf010c8a1456580861c422b1c04321b5156e021910a8a5f010c892450b80864242283c04321e1109e021842689b7010c85c437b80860dea257c04318e912b60218b5e893b010c2ad449b8086186a249c0431371116602184588843010c210448b808618ca244c0430959102e02186848807010c873433f80860cfa1e4c0430b4509860218260878f010c63e43b9808630f21d5c04308150ea60218bd2874b010c5e243a180862a621cdc04317550e4e0218ba4870b010c3de433380862a6a193c04318950c6e0218c3085e7010c62742e38086158a16cc04318710b5e021852e85ab010c626405f8086017a135c0430dc108a6021864c83db010c2e641d3808616fa0e8c0430ac9073e02183aa839b010c135417580861ffa0b3c04305ad059602182d4829b010c08c8411082a0eb487883d682330f9c20f83b081f3010c01d808b07b243c420a40bb8a6602ea062ca3f16c6418a05fc08b02c902b6057829c814f01fc21a809d80561faa04dc10b0df244b204cc42f106d025e32290c68123178c34c406b87920ec2025c74b0f8a2c72021c5b9073617041c9804300960272031c8c5133d012e03581cf03a6426c04b8bad009605d403c806318d207b401781cd0966029a025c06b039e074c84d8097175a018c6348043197e171c2dc84f5009617042a68c910ace1f5429b8090812f018c62e802f0096137463b878f07c21fec21781cf03a6426c02185b90faa148c88c8175153a1cfc0218097197a175c6574097808617041cd87030afa16e41c9806b00861c842e3806309ea012c0e7819320d6270c36089c0808703e403585c70b72018c27a8043039e074c84d83b9029a0b6404b8099004e012c0628175045102660d680270be20fd435e804b039a074446a84dd10c61cf440687fb0f1e2bf448681b9085e0b8c17080bf082a148c4f280990326046424680ac81330ccc0e681d3114a074448680530a16059c3c287cd064d025e0a681ad039e074c021909b077201ac2e385b900c613d402581cd18d22eb443181ed02ea291c57e88a5013203c404b8a43170227bc04d8b9b10690b660468042845331645c58c3a829b073c0e9804321360ee403585c70b72018c27a804b17862f7401784dd0e7a1d143fd8aa9211210bc05f8bcb091a12a426e82f2817f17c45f48547001a1052021c06b00c6012c021891d082e03e405f8bc3178e2f745e8802f09ba192c30f86250fce0f845e58a9d0bae053205fc06300d6012c50187f9017e320463480c3886a21ba05fc04b004e018c03e873d03721d2c3e2886314061fe43f385b90b96118403585c709ea02fc62a83ff02fa2c7461d40bf804e012c0e981cd03a2240c26e831f0f3a0b9465885ad12aa0f8463d805309b62dc2021c0bf02ea0ee4035804b018600bc39e8aa901f2010c0f6c04b175a2f74603819310c5010e18f83e122ba030c26e80f900960ee403180bf02ea) (q (ReplayFast.packedGroup 6 0x58489080250e9a135c3e388070f2220145548041076e121c3ea8c050a4623b4435814f02f6203c0c582ab00a6015c0c882af0296141c65889e3090202b4150810d03d21a5c11645079472141a0bdc14f05b60584020831d02f62d6405684f9111e018c02983a912e123b660285f50f9a107c005800d0aa203946b740cb934e009440680b50e9a201426b81b90196057c14b88d513710a5e5548025052e28ca065c0cb004a02d4470486b901a1f1c40281b910d5032e4d38025016a201455484d720960f0c864805711da20343a684d7100a06e44df815f019626e63e3864b02fe0ab44dc49bf901a0b8432588d513733cfc34b8e32934f009440680b5100a135c0dc81ab02be269c17088e90c963dea4d3c02509ae20140dc81ab02be02d447088e9801a17d43ea85950dee29fc0de827b0499238616d880d11c2192c7bd82dd1e992386406864b11aa39247f585e50ea11f5e351869b0fae28e42cd851302cd1f362fa88d28d43002c00689bf165119e6005800d0d5a09e428085ef041a23bc450824c852f412c0dc815d00ae31e2069c025211219e2068c2dd157902d640281b9004a135c55480d1016a203c026815b03560f841e29049002200540208487022610ec21783b7001600341d983b1045e279c06980ed01ca0a5c24080ad021e07a465388e9077f175c78840d39c92329c6b940d180222014554802509ae412c0dc800b001a034c06883bf14660f141f0804f009a10bc0f8815b04ce06ac0d680ed07660ec425484171ade1f345308e32877f135c40380e1100a2aa40068da90f9a3cfc1e183e11371034606880d30022201426b83bf14ca36b2068c0d3002a000c26b880501a22d7c1df8ee50aae3b9c19288e103562414709827f00160034076842f08aa1a8476c43bf83722aa40128a3305ba2d72068c015209606e455480250016003476a8a33078a013c026842f03e2056c13380d1035603b470a40d3802a2014554802509ae06e43f9800b001a17845b08adf01a6084416d815d02be01340d581ad077e269c70a40d3802a000c133828501a6385256fcb61100a178413c8ade81a706b407980d295bf135c5af801503722aa4012800b001a084416d815d02be182402681ab035a0efc21780ed15bd2d864028aa9004a135c00885e10372002c006827904220b6c0ae815f009a06ac0d683bf085e03b45328d72816b004c76180111bca201c070804101692d7e0dc8aa9004a0f0c1708b5d809a057205ac0b5082e10943498fe6816b0edc00683b1076a145c09b80b516a712141f947b1883201ec299907c87c70a5c3d88286835315740d483e2963308cc116830b165d29a62c8912291d33cac78684331dfd189e2cb85990c4d117615c88e8851f039422e828e946f3adc29a8ebe90fb17646a8447190fa3dd42388ee8934b176c81448e9856a3cc2441c5b5037921f643e82b5056e3aa243eca371cf121ee77285d91ec50af615882b30579112615a89ce851f11240b341c9851e0722387c9191c211bae37585930dc914866dc81931d310d8617089a485230a44387415799fe29a473f415386c2220c43d80d110f9018e031852102ae054c474443f8b2214fc21f81669627178c27483d6864f0bcc20f8423070a0c9c3ea4b0f8b1e13d42dd854e960314d45984aef85d20b9c0b245158a2a128a326c2690c99219e4338b1c944700ec2f18a22953f10e454f89408e7f002c49083dc8e6301f4398451989d2112c21f85e302ce1cfc28c83dd0016243256ec645094d2b6e29b8b7711b12b4e1da83b108ee15f2561c5f509352b0616681488e5316d42f68728957700cc04180fd22251c460568711224d04a6009816302512a6e01e85e704192a660128a9580221d2a0f9c2df03e52a4637e842c904f10ec5a082690f4a209c30841a7889610fc2be81a7151f0b8c1da4a8d84961b9c2bb8922902f039440b80e694f300342e349d3802a274a534c2171d191ca62288298857b1ca415e4a679eb2085c6a94a519cfa3af415b8e98948f15dc381470d8daa32121b5c36b0e19290e0e885450b5128e62da85c309dd1b4e3698924944b17c42064a19888e00ec1f383d8942f105c8274a13883e059a508c43b1065283e1669099215a44fc337431f805e0c7a504c69f0d360dcc5894a05a26e08441e5885893f7022c24549f9894e12944fbc4e513e712e40b349ef80f2422a090c325010214e420087f50ff21e4c83f8155031a0aac090864a93d302d450280b6938711f421649c18ba219ba39cc5e30e7126fe23b848501c926e645986928b13190c2ea85e307e514ae29585890921267e25f83b2838f191c33d41c5838e07148984999810e10942094457810e1f32222c457088925e626c8ba1147d244601b8b3f12220f6a2e4c3630b922d1a4bac4810c0125ce2b881668dbb008c36e496d89aa12324b5c5d112bf083c0f3820d040a07924aec5230e5d0a0601c828092b7163c2a74283850625841bc821092ab00f400748cf84ba44ac18e88ce929f2ffc3e749498f3216f608685bd0f65251e42c81e8928b16a41da4943a11e41e417647ff87be1ba43ff494180fe2f3a49fc2e109b24392499c077003e03c4499873c927b01e4018906a81b7022c06d49318bc613a4496c4a709460f7c85885910ad232840b341bfa22206fa210c0870841109e1a184269257) (ReplayFast.packedGroup 6 0x16de1f383b284a33f9478582511ba1163e2f881190076022c06d844f0b6e03e42c788d3147a1f5a4e1c3ef02cd23b63df82a8918743f454b48a394fa270c54e485194f229f426d8a9c8faf205c0878b2707222c5a397c423142510fe602843f06751ca645e81668c5732243eb45698c8a19ea29fc68503d114ee2f2816d09d215a4251450d89ae1cba245c3eb045d113600b8019002233ca1ebc54111d9053622685df0bda053408c848b001241bc20885410a760b8c0b384df07ad122e451844d0bbe0f6c428850d0769102e2458298829b11342ef840b029a41bc00483db10a214362ef82e30b321ca2245c8c30e4218ac1c88b08829b102c2b5814d0bbe153421ec5930e51102e22685ed081a0534208800910a2163c88d414d889a102c21e80090916134c29f85450bda10442868167029a2cb2579c2e515e6418a5b2cd05002a3a12579caf30d0519e61728afc8a1b177c2e1847f08fa143427883d6887b11342ef83db0bda19e421e840d08fa0a6438c82e2887b11342ef83db10a214442f68545087918361e781770c19102e006800b08150d361a681a2829b177c22685ed00120532257c00d02ca1cd42574b6386ea0db41c8838d04ca09125b0c21d043e05925afc21d043e12bc165816496bb007c49e4859876644f41d843118bb23ffa0a5c311062e052a376c5b50b6210b438185450be21bb240ec2df1579198646a88b88a2f135440e426f8cc2145c0b3405f84de09ec02f885920e1040608091128ad300f42b44ab780fe1d2a18fc31f05ca2adc4314b378b76068a34ac69518a20f7a57ac4d511712576267895c959f09a44e590c314ed2a4e0d684d702bd292601c8a04937b097c0428772932302bc56748af8bea1ffe3e68443106913be28884ee88130e44549421b811a02fc4578455070e09fc53f8c37015a03a2035c00b001a10945ca8ca70812086c300806b19420f9c227844b15ea059a204c00b0792173c20487fe91f301e4301c0170f1d10162028efd11f20f8430185cf001a3bbc26b802f115a22e43c187c713260b741708c091db925e60d6897891f3180c2438f210bae3c9442ec22f0225180e3018eee906b00345ca8ca711a6201e33085170e73114c0b346039e2e173c0068603172a109424c84128c07101439c89911b3a3b7400b85e50bc2180c7934739880a3bf478b87390ba2173c202800d106a0ed41d98b9509b6127c291854713223ca46ce8325100d20d600681eb0b9e20d424c841508a217a239cc7390062173c202800d0bba3c5c4c88f2306060b744e581f51c3a099c126831d055a1f144fa8d9d172a329c49984b507e51ce601887a91e2e26444fa8d9d0d8f2e5421284990675138625b84e1093d180e77e85cf0cea137417085e915fa387428cc911060a10bc18e88e2880b180c006800b08163c5c3638a6b1e4e292432284e90baa26f41ef8405117a1462363c6031e2e3bbc006800b08163c8c3638a4916523ca419287090ee2133c1ee83df2162112c0b382e311791b1e3018eef1322173c2f383c91dba367403c801711c918ce319815c8c0723e4254800d076a0ecc5ca8b2d05c6112c3018f290be2290c20a4603801a002c2058f2311f212a41da83b305c6112c39c8f27147a344c5ca8d9d002201e479084170a6e2cdc2e785e7082a3b742ca802300ae1d3470e885d1232180c3634b3791f212a41da83b305c6002c22582d891f32cdc47c8a6b1e4e3c9431e90ca91f30034005840b1e462cdc7928b5d1e5217c447c8edd09b2123406f89c91ddd2d7626c848d100a266c4d98eee968b17c43cd4b378bae3c82594c3e909be0f72591c0131a112bbe0098d1695db0b741708ee495bf11440b34aaf8ebe0172549c2a1222529de03e8027168929860408e28937f00b44df44e387d2138a2cfcb150376167c1ef430d862e0c32525ca331f2214e47bc4a338a6a14dc7c249e78f02269a4f1c21111de21e41c882ee90e302044384133826622624dfc0270042337a215c42b075d26e6010864a935f005c3a249a789b20b840af49718956195a49ec419002e189213eca4b135d04b613e812c9267002c00680fd15760dc4071492b94ee1ddc87b492195de0cfa342c4f9029504fe09f8685058643e2488c5f50faa1a5c53f830492070e7c1cb82650a2b231412541498a2a0522476c53b02cd142e28b850a91c315ac2d4854e8ad315a46508676914300f42f3888f967e0fac435892107b521ae19786e8906b12e441a4863805e240a326c07d0c990a0e2f08282900f005c49e47f7802224ca1bec25b06f91da618c88628c3701fc30d40f9889e03e222dc03b08b51c3600490fe8913055424446a187d624420e2c08103891a6e0408a928cf317c48664677807a19da2d0c0290ed116360168aec86d716341b5450786da2c8a256c5df155d12161368bda86ff178433c428d8616228212cc3490e19062e2b5892a82f716841bf415b8bc61fda0aac5ef04b100160028154829f005c14640e5a21a12b2069c69f0b321a6a065c48500ce2eba05ac0370c090266599800f00da021c59b4053900a2aa404c880d016a235406588050372009426b80d300a6056c02081ab0f9a015c6b940cb804a02d4406864b1ef620140dc802509ae034c02980b502ba0b8447040578016003407680e50d4244bc5934053901a02d446a80cb134e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234c19781b513d2235c06e883491af301c037443f80624134595406f80de03de2ec8de280df01bc21f808b003201e407b831100de00640c0850f8bb23e4a07bc0f70a1d158e2ab8ec6887f01bc21f856311ae243c00d87339bb2191c399490f9ae623546ec87e717dd235e6b9808d0be2201e01888068ac7158c21fc079003217c486a87e711ae2fbc72a843f0bb6400c0ca890f20012fbe046850e91af235c00c8180976f176480f48d78be200c403c801921aa023457a8e371f32235c2ab8f9491af00644874679a11e037c33c450f8a8e191c27b850f05e9201e26b81ad11ad1ece2ab8f988e6737646c38547216919e65db896c8ac717646de450f883e15c42a3850f001a158a0a7c4a9029d143e2a381b317d2143c2cc8aaa887f2fec7c3442180f201f46b943e389ba19e21d7c4d510d901be2f88c0100de201c600808d00de108419b83e30b8616ec21283e9075e1ccc26287b287c701bc60e8c0084570f8c124406f9802163c0378c13180201bc60d822b07da10fc03c8d72887f38dc5f78e668457053411583ed8bc62b12115c07d0456274c7ca8bf7204908ae6988bf71aad01be600858f18022fcc03781698e5e10fa037cc0103d600dc04685f10b860fb404d806d80da01bc0b489290455288603e8a20900f201c5834c1d806e2daa2c7c5f101b615142278ae70076163c17183d89837006400a8cd09827008c608c02919d1303e2ec8e60981b109446981b50a8a2b4a605c02319c530264038c02980f17c4601cca7084a234c0e681b4900f021c6538b9511a60c0c4034c018bb23f125fbc07d17ed2ffe2ec8f7097f737648028e5500f22fde0148bee97e7112c5f8c5450fa92fbe3a5881c90a3151c2f8884d90a2291226dc00d09ee42ac21185630766136c24f47258e4a0e341b9884c88eb11d427a86b897731c6455549d3842e274c5dc4bed8bb23e225f5d08313fd2f96044827f186d186e134861a903317442e7908910312f7625e8a3c95d300e4140852904ee0224574453b8c8a00f45ed85b7165214ec274807306fe42c41878c9902e9061616d81848e4f00e4294875104ee022418589e305de0ddc3938b6297b300f45ec4ae98812444c43c806701fa040c1d88ae90765121601e84850d592f6e01e852904ee0224447840910f12f6613c888f13c52f562918a4497a7132c11783b507c2105c4bf48218866208425483bc97a300f423b4bcf87e614743354bcd8b5220925e5c03920a902ee05d88b511592a2626c8c008b7f135c2df4a858a66217a3e5c85f0f9621b234ac7cb18011a1e3fd8a8510bd0a8e01e85ef0d0e1ab413c82a30d2a18a229ec53d15112f1e17089ce96e30b8401389ce918300bc4604b35880619aa30cc31d0c3115be32284bf216a128c0a484e70add138632285bb0b66153c27046d38c8a138435786d2917b16dc274864502da128c25a8bc7166911de2db84e90c8a2ca41ee90b107be0c3c0e98b71117a11da5e3c593061d2f1625a830e8d1f1a3c1d9497ba1aa25ea5e1c5230e0111a6219846892b712f487981b3164e256a447c037111d16de2db8bac908b07644e747a5908a1e9258cc029156d121613c85e1007a228434a8a9b090a2c62401c2cd213208bc8698bba89df200c3ba90f6845328e4277822895f72bec3f147cb885e1f2a034c2cd213208bc0348bba977f18f42658a0e90d7178c1f5803707ba21ac27582288e6f3dcc39b4bbb89961a141da47378e6e2ede4fe8aea976729044fe878e975f0b7c4e7874b055e1ea40f3821303e515be2b7854e975b156c5228a7d1652062c1ef45b789d2139426f84bd164e16dc0b34ab980522ae25d5c45907b114ee322853a974b0b0c61149c387e2270a301c07b0c052e8625e8a7d173f0ecc20b83e122b125ce1f08a9c926b24d4436433d867a01b22b1c647085a12f425a85f10ac62aaa23ac47512e5277632389dc860f0c1c5cf8fe7086a3f1a5cfc43b08723ec25cec29f0c512e6e4198d46972f0b745c14b939fae14dc7e04b8380622fbc65945658c8a12942b28adc8fbf00c426c800b001a2aa40dc904b078a10bc062469980561f7a187c699061e1a8a285c4b90bc6191434c850b17050d561aa910e95ab2b541d84b9187320a1a486c645121a15042524adf810e27a2220c44115bd2e2e19282aa88ef11dc0ba473988861ce241ac83520a91036394840c970f30140e6833a9707178c3228add0d32002c3554729896a0fa41d7440d97060464206844b0e512e0e5b685cf0ba60ed425a84b907620f9c5bb8167094e112c00583de970312641d94b718c8a178c23a816d093e0eb439f48258ae2209235cc1d303490c562e889c10d720e5c18a8c82938317444e08b710cd52df601d83d894ff29fc3ea4b79806e0f625bbc4b507ad2dd63d5859516e91eae06d85cf0f552dd602b90a0869f0d64381834f03d12dce72c8e5f0e1239725b8c34f0e05291e28f81a2912331ac44844a1897e04442504a45897a190424f4a2783d230ac51349f394a6291c1cb834f1489143e28789f287370e6c1248be116df0e441324b6d89ca137c3978b6d09ca137c39789f70769103608c83d708192db61f383b096d701ac89a4b69a0ca1c0a5b3c4bf14792c9e3208a530aee29f258bcd4502c63ad2434c4bd14fa260c43483b2942710a41d8442b897210aa4c1c4b91305) (ReplayFast.packedGroup 6 0x4002350cc430a6a005400081ad022624fc3aa85571aae3f2c2ef86a08eab3f1c51d90248e77162400d81051356162403681050392310c0d6846f09b228fc39d883c8b1301b408281c90b12395472180eb0046197e2448ce88c2f177c447458980da04140e4800d0c2e162419bc029156e1f143d486bd01b240042f989c7066d1626014884f095202043a687f922ee2adc3e287a90b1217ac2ab8b8d0cbe3f2c47590288b1300347e38a3d07662cb42f989c707ce1624812461797da041403681c906d602040148535115611be3d98f9486d710e448541c9839239247ec8f7b00620b740d684d702be1e042f9861684ab39240058255006201f410090c1186a288421d8269042642ec47f80d684ab3f9c2ab8a38839307247bd8e49002a09540898fb11fce177c3508d3e84ab0b744e587a720fe077415441c99c9203ee07d8fe718723ec207dc02900fa1d2c3d48ad314763ec206cc08100520804860874d0ff22adc41687a904d210e44e98a2116b62cfc06c80d70c22184c10a836b08de21d43aa825501f6066c0e44c4b88662ed25f5c74d0ff22ed259fc43910dd04160828c0e853333b414c8cee92bb10cc343491d9c9e175c7254663805a38dc3a587c50cbe399214cc2df17d607ca082c299038e041433188458036005467f426b897e09ac21481ec8cc7198c0e382988cc72114082807d00520a6448e866300fa25744e98c3f159f191c56785eb219a155c7e54acf8c8e3f1c42a902492bb01f461f86471a7221546ab491d80fa00a442282990cc60a6448e895d11863dba4aec07d13a63e5248ec1051a61230e2ef8746908b01b403e891d1875041614c81c70209169660c87c7138d053e39e904b05be21140f9410592ba0a64323814f11862b3c59f8435003600640d682dd0b4a133c25184a7096a074c6c38105085202144f44b3f803600647538037167e07046c74acf959e10d41f64acf8032006c75380370382361a496c439159d230e4ae814f00fa00a414c866300fa191c61f88c3125a312c59fc4e90bc62cfa625c5571f8d24b603e8c4a918701f46258fcb204a00dc2ef88c3099e24b2625c0290e7a412c4e54c3f80520b7c2ec89cf056a3b024aec14f0532191c036867b12b928e61f18fea92bb173403e891d987e28aa0a7ca3900da0a640a7891d0c8e257251cc06d1875247648e801b1d3528be2ec8e9c923b247461d495d897e42d44ae84a2923b10d403e80290d0d198e21a8686829f0a646008b67029d11de2f18476829f00dc0148e9b001e021453c8dbb147a053c7cb46378872193229ec6470a79143626a8c4f10790a6614c8c0e89130fac1d8891d14790fb60d68914866f155c802429986220cdc14c831f8a6a143214cc637066e01b41f68489076e006418f8dd105323faa313c3511ff10c7e31b833707da1354627848d0952410c18f45cd80363aba244c06d003200042448085035a135c16e863b02be099c0dc8a970f7e28ba244c4891ba90fb60368637066e0edc00c85cd07da36dc14c8f8287db0fb419b45cd876e3dfc645826914ee434441b448988762b3a230c5db1a890cde31b8c4b189a14d460085df066e223c2308369002a355a230cc4f0cc50cde2ef8015111e34c214cc5dd0bd60654389833702aa173419584891472155414c862708c126a613889a902c9313e40687c7100a412c00081f303af075c58645cd8e26190c2f585cd0adb1b942b68704989b312c31b806d1f62177c00a888f1865312e31b80151896310c7e38c4d010a0afc6a94c4d80323792625c06d1f6200546258085057e30ca625c0191ba1311e3cf8692988745dc3f8904b03b62d0261bc06d0fa118de1888c0f0c6e01b461b4c3f856a3aba61dc5d91ef930de2ec8fe513cf14d44d646378622303c4f3806d00fa300404282bf186e01f4014874b0f8a176431b901a960f155c81a49c785be271c0ef49e78622303c0368999180203dc014874b0f8a1ea458389e7187618de2ef8a5f1f26407431b8c3d8aae407a61dc02913ce1d343fc917720352c1e5838fe71873177c52f8bee986f00a43a687f922ee30d64e98c338bb23502618c2171a8d30a62ed9002984b176c7324c218bb6393a603c5db1f2d2fbe2ed8fe8960f274c569886b1a7d2b4e7bd8b5b1fd5281e1f0805a93cf1064312412d856a04b24ccc08100fa281a036c5f100da151c4cc806d12f3236c26dc6470a8e17c426d48c385ba2bf2036c06d17dd07360e68ca68e4b1cbc2a2841480df1c94555406d918601bc036858f1df923962f18b0680db01b4461cad3011a00c42f882dd09ae22e460c87c703ea24241564807811a201a1f6c31f13fa25e21cec39d103901b65698c0700de2394000806d184a06b41f689e7103901b6000806f03d617c416e808d1186099c13485611c2e35ac0b4801119ba0fa401b806c82d32fcc0b448c38c0e07ac3d189e1063a230c54b838d172123960378c1b11c90fb6610814d07da3cca612ce17029a387a611cd97029a3682610cf050aae3c0260dc07900fa35aa535ca6b1df922a621288d3036a10bc4544c139b42005c7414c0d889a33140098d7a873b037c84784d507392fee0088da497df01bc78b4ad380de3bba487c4050ba9235e6cb80171cf108ae057822a906b40142ab900081bb114c569406f80de03742f88c0c81bb01bc04385f1084a)) (q (ReplayFast.packedGroup 6 0x1ba479340c78dd2387403f8ab91e450146002805105ba0b943798ef480a317bc00281eb045a0bc40168729001201d40428b29095a167c08486650ff21cf418680510cc6388a028c1b9035a1cc444d815913ae031c02888011acd0c36016874b0f52199442187f920c6099c186842f088a12e455083fc8e531ba4777861500fe387230ac9db0c2a1f92374c5d90bb6407230ec2dd05ca3bd42ed8fa88adf0fd42b7418b971242d40c586e885cf380c21c8e9e812300f42f3888f165243b425f8b89215202ac0a240058e5200142f3875280e70b8457e40058e5200f42f383f5000a13a4322807306c642c42ea84650d460244173851d0b6e1aea232c59d0c3a1192002c0050e52179c2db82a39cca016e2eb8e60800b009c39485e7000a16dc3f6805b026b175c815405b80fe001c3ae874d0ff204d4151805a826b10e4400405b807a179c430888f0b92084c6a983e10196016c0788de51306021412e909d001e04d40f449a590c217240788213140d1fb62f3829300fe001c3ae874d0ff2354443085c904260f8406582a300b6406c0788b3f1bc6105c12e87ec9263097460f8b4f03d11ca64988e2a8a1716dc1aec64509d2178c1ae852315ba127c0058ca109721aac187435d8e9a1fe4274885f07fe10bc20b8b13076a1ca41ae83e70a1524c6013893092b3223c695493180fe1d343fc89131eb616dc53e85df082e2cfc7ac49138bae3d5a485c2b516e124262e9849a8adf01fc53042a38bce0a8a236c1110add06a623681a880b3008402c48ff80522882479cb87076118360c8860c8da712f45934409852a10221b2c2fd06c9170618b85c0896f12dc36948eb8bce2f423d6cbbb213118be0348bbe8b47107c1da4583896a27da1a7c577069d140e322862e80d301a485644e388460ed21e5c5e309c501c60ea8070861b177c2c1426d8052168a0d4c503035108662f98a8c833301fc54f414982220522002c1990bce16dc0028c071ddd00162f385b7000a1ecc7944005807a179c59485b7000a10bc5a3807307061ba41f584e513c608640b3826d04ea05941e5830d0f5a044425d81428f5b1eb4459cc251c391eb603f87ad1e4e3c9473f802705c2458a3d6c2bb004e273c17089a48a77179c29d8bd8833338ac7af81991dba177c2db87ac800b020429c83251002217c3fa879320fe001243ac7ad1db9212e16d8835864a212c4004833810214e442f41998a72066419288e6833306647a1476d8bbe1db23efc82b1db91f4e6a989d91d851ece2ed902a8f5b176c7ad468d804e1eb2246c021004e338208ec08117d5046e26c8001023a2564246811b0d191cee0098d0a8d430ef425488328c67008c07545638f8e077a1b5c7e31552424c319410589b20b740168a2b13aa047c520407186d6005400d8019020a01c41888563038e1a822b1c01b0bb22602099c1331479150e358866e87f7270c2a182f486d701b43e8802d0ac61cec088807106d6143c040808920ae1d2c3e287a90be6271c4ae81eb0b4e085c1fd473b820a143c2f98071010202243d9873b0b4d1ece040874b1391158e3d9836b0a1e01c4040874b0f521f143e9895d14560ad476185f30112271c2b147d38a1e02043a585f313911ece28781051d720ad40408a2a86d7143c03887b306d63004040814f0222191c01d8931176d1ece287807101021d2c3d487c50f660ad451547b39d4e17cc04489c714763b1a3aac089152d1cee82b8c308d9b36ec82e8f9280b3058c02c46a19b0e416467f436b820a0c420ecc4d705ba00b42199049172e1f8c0ec8912820b0dac61b81050be614d44e4907901be311a1b5c6a1186e0414038802d06d6020426b853520e611ba350cc37020a01c4005800d018a3dbc51d8f988b13037c3bd410580e2022482b8105002a21f2082c6a1186e1624366821702091b36038808920ae21f2350c0710112003c01d8c008cbf00ec479458980e2162400c80151b764164698458980da1f4401680ea8a1b423c83c83e287ef10cc5e943e38866285c592436b8fbe20144ce40c589b220f45268805085e06e482580c4854f169c0ec8a2a820b0b7426b81050b4d095626b8bb2839339540e38e0a820b32cc5c187a907ee1f4a07dc5db1c7503662ec85db205d01c603681050392121c08880fb06d601c400d85cd1c16006c21a892d07da158c76140718062002c006825501021d2c3e280711c160ad416e87e512120a9a038c0a707c200c4040873d03721af40f580d907c60b740d685a70d9a084c10b816100e20fee53385571aad0dae2868c3b1c6e0dac7ca83e30f6503ee08281c9022201b41fd80fb003600547578e0b022224b47538cff0c2e3b0a07dc11101f639240408e431c160ad401688a51476399a07dc0fb022201f461f86bd01b22b3a1fdc1050392121c03683fb0a1b006c4d543fb9c6e30ec1b583379ede230c7ca41c9820a01b40e4858907f60cdc3508e550a6a1434636865e8d430fec18f8435125a0fb441a43378062020486a87f9066e39541608c4b09aa197a19bc3fb001a279c19b43fb87f638dc00d831f13550fee1fd8e55010200c486a87f90a6a312c1d7865f9cc6155c73343fb97da029c1f08435010243543fc853511660fea2c4c6a11caa1a842c4801500da04140e4865f1c851a862c4801500da04140e4873b0d4224b47dc8d470c2e) (q (ReplayFast.packedGroup 6 0x11dc5d6800b0baa010c0b686db1789052623d89e8800b0144002818b02ea09ac0a4821d843a004c00b8cc8843b33dc0088d7e82eb0144461800500a2062c10e8175069a0b9c0098d30869b10ac199c33319ee005473b433380361cea0bac051043a062c00288a107b605d4173801b1daa385430d8ef485cf380c7508e9f1d120b9c326418b800a01440c5826b029214ea15bcd8b0022340214ccd7d002233d20a4c647022214f425f90b513ba05240d184df0ffa0e5c854426b806e2d9c1f58a3d096a0cf44ba84b50c8e074c08589f9073e0a84296828a83bb303422680150036330a0c5c051143e062a0bac983043a191c01b8bdd07d60ccc51e8601096a10a419e858313220f640f48a2702ea2c420c5c05103160bc40ee88c3000a087444d8647053209ac5b2429985c2226c11681ad04d6055c4eb8c890dee427c298426b8036004c68b892d1a110876088826a83bb01440c582f10c8e001401b8b6717ba0f6c04f81dd043a0b7417081e300363b9210ec21d053201c470e42999c02006c709421d835a280410e8071125a117210ec21d00360ae4771421d9cea0adc748418b80a2191c00285e7007a22842db8b2903160a6443085c91306087410f83e703a6059c4fc84e5095e1aac1c6872b0e0a1b9a14cc03d0bce278c133889b053217fc1a68d1b003634121a6c03d0bce0b8439888ec853300540f6c0131cfd062e2f3803d1652191c08884bf031607b20eecc890b3e1bdc84f90f480a30fd402880d58c8a13a42f18bad117a002c1e590b107be1754232830e80a303540288bdd054501460ee80d5000a00040288091011e187471b82dd06ba051a048c09102222e243c584bf03d204fc1a64091812233040098d688123005c0088cda80a3077406a80050532260c30e87b70bce00f42e4809116520f9c0b384e5070610bc0288ce10026380a028c445024201423dbc0d51c550a660ee80d5000a0a64048853b00090a6666f80111ad9077606a800503ba2d9c70e801b1c15077606a800500020fd444d811103ba256c70e80150f6e0a6467041dd800a226c3f683f50fca07742f38b2910dd226e44d8cdd0036336a44dc015002637fa437cb89097610a464e816709ca12820eec1dd1c251fb63f68015003233023f6ccdd002235aa3f2c03d1592077600a8cde81ab03540ee861d0c6d10ae698809100263a6a06ac1dd01aa10ac01b82dd000a00041f58a3d16ce180425a833d1322051a215c0d503ba0014000842b0e521e9616e84ac8e530b74000872919b2005c68381470f17044425f8b8909f2263c09f81448e5300446f5442b81aa0b74394800481ab00140018001085600dc1f58a3d0c0212fc25a8417067a03bc240858307b210bc43787f10fe606b406a442b83ba00142158f5f0122111676480131ab110ae0ee8005088a260c21585e7007a172459483e702ce13941c1842f150110ae1fa842b1a563d8c0098e930222256c0d683250a72370c7b4474180263492222c005088a024429d46658cca335c00b8d048ccb00440098d8e81230444048453b8a7633fc00b8cd08a7700440098d86888b00142228d2b002236c2222c42b0009077600284450a760564001800103ba1e2c79a843904d2272c3d4874120f2035c59f80f3082e180468e458d9a36004c74241dd8f16076c496903c83b70b740ed81dd124e163229dc1590a76199477385e70b6e3cba332c00508563c9a29dc4450a7619945ee86e88ccb001400a8d588a77001400186650a760fac0d683250a7242942178439168e3d9229dc005002a34ac2f385b702111116002844502b20a9c29d8f2f0f170b74394c0030a1514ee15386e8888b056429d80048857000c33243db8bbe00dc1f58b2907b610ac222453b8bbe0fd429d8edd000600544ac8665111e34b2332c2e10a1706b419bc3250a72245a028ce0f0bae3832002c081000a014419b85e3005a142a19bc3371c6e1ca419b8051000a1bcc3324729800a0cdc028861d1c6e199601682dd018e051c03d835c8c3b190453e84bd0b6e0d3c5968a53093e12c418a435d84ba0d72256c25d028d0d766ba85d71aed0cde02884ad066e01fc00280290de60d7219bc4ad0de60cdc30e800500522adc3d48f9913961992379ca7d097a16dc1d98b2d08fa1b761e686b88a07079c3c581e8866f001417284ad00a201fc01483b7156e2ae43d48503066d199681885d7207117162e8867a8a07229457b81f2895b00142818051095a01fc014835c8a0718742e285030009198e17286628b8b001403f8a2b055e1714028461d854e0014028861d0c6d198e7d485d71f4118de4da8f928c3b01fc063cc6114550146002805100e2387400280c700a201fc0148071035a08048608f2300fe00a421c8a288c3718dc778445d88ba3a0a063c8c300a3014406384ad8bc613a45d640c7818e38dc0638005095a140e7ca8f991f3614e430d44ad80a20a9e320876c818f014406382a71c390c3603d8d6a854f19040028e6717ba19ec16f8ce90f6e1b7470540c7800a0edc06382a721660c3453542a780fe0a9a063c5b700a3056402880051166178c06390b31e4e0c3679481b9887209a43d28b5a818f01fc01485db029e40a2028c159018e014400288b305ba00b403f8ab9139e117476181110a0505662878eee818f025c028c88f000a014430e80c68213) (ReplayFast.packedGroup 6 0x113404084e9002a085c2d3414f889a137c00e814e89bf113426f8023029f02040a744df889a0fd40b884df0bbe142c19281df0f82354c42b81e28a1701c46ac44df867a113426f83250ac6285226fc07109bd11362268bb689d30fd40b88d56889b113424ac03d0fbd12163608b8a889b11343ef4481a1c60ed2226c4e90902179c19e850b0a66125422684851cc5142e2268e6889d30cf4272801500fe007c3a685e71429120641584e5002a176c2f3833d089a0a242408e6489cb0fd40b8887c89bf0fd40b88d58892b0c943a14489926a217a240ca4f142911de5458f18888f01ec54a41db803e2ada0a7c1db029d0f661338754873f17cc52a433d800a0a2e1888f1682170fac01b848b09860cf4240810b073e0a8457c828a820b005c08243cd8e961ea43e289c687970ee43aa42278a661f2a0b8c17107963dea0b8c86b07960f3422383eb076612a423b8f0b05ce180444785cf09360fac1d98571006e122c216832f09020f6427f8899044e05c223bc0711fd620447f64447879622847a6444580522c8457b89ce8857078412343dd864a2b6a1e6c3cb000a3f621e5c4890c2e00147c383cb079a0f4644785cf07d60ecc1d88571006e022424d842d0b52111c0818816879b001443583eb0762172480084171ea2395459f87f120962d6c80243cb800a22847a8886b0c020cdc20b9007200a0c9434d884903bd0cde0388f16861f1f1c60c8b0303e505ee04082dd0a1503560408336800b001401d817b0bc613a41ee87b91446056c322830f138a14742db80d4861f001401d847681ab0c3c06a86ba87071ddc1e942ef832604a20bdc2ef07960014215803b01120e9c0bd844507a23d047bd802d043a34c46dd807b0e7a0804003875f0ec61dd47c98e9b0832246c127878c85df05640bdc17b05de0e0c1e583cc87a3022412e83d088cb022412e80fd129d0f367f582dd005a0014256803b01120e9c222866509bd0e0e1e58005007602240bd82ef074e111423280711e2601c42c685f307990bbe0bd800505de10ac7ae42ef82f60014226887a854f022413b875111de2d8c177417b854e05ec24a8005007602241d3802d05be12b41c183cb05ce12bc26fc081018d12be24c85d71bce005c76244999bc6005c760449582f611961c1845d8dd2116679085d71e491136226842b88562952226c5e70e4d0a9e0bd8005054e0e0c226842b06cd113652a83668857173c044803b04ee14a43a887c911de0bbc39583772256241c3c280e2854f05ec00282a70b9e1c9c2db8874854f001452a838310e905ee226817b054e10aa0bdc17b0bae11740408005007602241d385f3001e1bcc4e48d5512c63b121e6c0810c2905ee2f98005011200b416f89e108ba11942568005007602243a985f30c8e116c00783cd0de612e425a849912461164371817b00ad119603885f31a2a071c0408e810026185222ec00501121112226c0050be629547ab85d70de63d6a222c00500760fac82b8a3d097212d424a8baa879b0ecc59683e70db90f2e002803b0116113c08c8b6d07961eac5b585410fad0e0e2db8a9d079a29142588382881b004c06343d183d207942048ae086cf244c7ad42a7800a022c227854709a5078e3848ba2812314744e04005800a0f441b381e3000a0a9c5b6840d0796109422280911c6e39a44df8e67064a2c743e284210e950d9e0028b6d05c610321aec7090ee1078e00283cb16da103417189bf084a111420b83d1054e053403e831b049e1e2c1ae81750e9608043e2876306ce078c69989191b7d078e19282ad05c2078c3c68df686cf40f47b38bf71f4d0d7600282a707960c6c3c5825b049e01f41e88b6d081a1094222842307060b8c4df841706ba0d9c1348847043a198c55c436785e23d741b38d1f123236a21b3c1ad0e120d9c170909f065a31ac50e435d800a0a9c1e5831b0f1601f41e88b6d081a109422282e31ebe11347d6821d06b911360028b6d081a109422283cb054e1ca40634367864a06b4170870914160d9c565436f811a17d488f8b5906de2e4446240d5871e1c8a002c44d01aa001417340d581aa1874153444d800a10ae37982e687b7374c00b8eb085cf3fa42eb8fe4854f0a9c1738b6d081a0f442128423088a0e0c45942e7800a3924153c3b707b60a9c215814d081a0f4403683cb084a0b9c7998ef505ba1132173c06d05ca113479a8ef11846345c00882e6889b00a413481590f460c94794442b88ba0a9e1ed82a7081a108c1e8807108990f2e2068b6d02320fac5bc83b308962092153c3db00e2001406a8feb000a0f2c1538bee87970f6c002807d0796174433d842b0b9a0d721edc3db08ca12bc5b6840d07a20b8c77244af800a3b6478988eb01a911961ed8465029a2db4206842505c611147708ed51dce364c3848325069a219c00b8523094239d2232c3db08bb001478543db88ba0f6c5b6840d05c60f447ae445d87b62db420684250846111433a844d8dd20e0e2db84bd153a0fa418a42e386c60e0c22582e2888b136c5f4442b9efe3acc1efc01b12150f6e0028f4d000a179c1e5c5b717dd0d7603e82e515710d3603e832500950b9e03e832513b50ade15a807d04d70c94566404b804e012a0c5ceeb1db2272c7874175856e004c00b8cd282db0f9c5094051835a14e42d04005800a13a42f180510c8e)))) (q (q (ReplayFast.packedGroup 6 0x3bbc28985ad000600042868ba1086617cc2ff89c9197221d22ffce1d07da04222d6c0030002144c2868ba10c8e17cc2ea87c50be6272443a85e50afd0bc6039804f05e23bbc00080030d4210cc5d08f2f024239fa2c5cb231ce915fe182831d163a0422178c2f11e16013c322809108b10bc62bf8f1505e23baa2bfc04f1dde0b9479783250dce3c9a2b0c3b30a7b11f485140738732013c03985139e16142e46d86c709b5024625e85f5109a432c27185a30a1602445c04073873201ca279c5e515d111a62e38458861b01fc1864399810200bc1f140739e1601cc2fa804f0c8a243c1cc43d385ba3b9a1ccc50b08b103a604684bf001e138c43983890a821f3429e407381d201cc77742e58bea03d625e8641109a138c1d985a30baa02462a0809102cd01ce03983990c623c9a039cf3b1c4a137403940f396de0cb2074c04f05ca3c2c07a8ef71dea1c2407984dd15e610bc13387cd0682158453f80e881eb17d4018808901ea044436383d30367002c25e8a7d109a138c1d985a314d215044e187d681eb0edc07a8f2d0bae06cc79b40f58bea00c41db82df0b4a210c0d98f2f09ba03d20d9c4bd0c8206cc87984e32196150427a84058a2627021e9cf270bea0f3416f85a5103a25dc42187791e5e1c2433f84050bae0ae432883d31b3d101603c8da285cb0b9477582531da90b961728f1505e309ec78942e584a63b9c772827b864a1b9a129c5f5011200e41828277223e2f84196838f0722154c1b8823304ca03f4259404f809e3c8a10ccaf50f06269a027c04f1ddd06fe040869881e713741728afb0f39013e027828b037e03ca0fac58b043106fe2f98f0b086614d4625857f0fe21fd45549089091e12a41d983e1078200c40df8f2681e700bc2348f1f1e1210cc3bf9077064a0204129885f0fea429483f89f0809f03cc02741bf99261f7a079c0f30bea243c31e845881e703cc0df81f51e3106fe07981bf01ce17d413d429785c2218a13dc02f001a135c45c87c70f0609ec31f890e84f700bc79382e1134e38741548e210cba28420fac5d7080a2d1479240e7915e039a0dfc06d1dbe28c41db85e90511039e2fa800b001a09dc182911f0ac22f8407180e7065609942298929129a06fa079c1f51c3a03cc79341f5876e13cc01785f5001a22bc0688aed0d6e0bc4576802f0bea135c45c8c190f8e0ab418e834104ce09ec0fa871f1dca1d3c773418b86de43f40afc26506820e4419640d18bea002c0068277060a158407185ad06e225ba027c28b052e013c068815f106e1f8c3f39089183217fc65c899d031638622ffc15f0efe1e222d5c0111b31034601785ab073203422d5c5f50a9b06bc22c43998876387214bc04f052e3c5c2f982fb0a9a0e643c485351e15153603687de852f0a2c14b84699e1631c4794439988663c2a068c837211e03443ef42978bea0bec26b8f29211a1f7a101c07b0022217a0cfc19f226905fe2fa808d071a0e641438be082c301dc2d541518c7a1abc59a404f809e05440b0802f1e3a3c2417084dd08662afc45d88e30fc21f8c18e80e120fe20fc15486830ca61c1c78d863f0a62148c83b416189ae058478984331499058626b85f3005e0b840b0843302be022482b90611a1e3b642d282970fce203442187bf0c1e124458e81830c7505863c489150306238a0afc433087638620a8c1511e3e3c7478484330c6105461db84f309ae057c170815105e21dfc1908ad882bf3cec6388f1282a3057c23481510b9e0c1418e86e711c610cc78a415f805e10ec3188f1500fe1a620a8cbcb00720a9a027c54d00da013c2fa8f1d1db6146470d80f388760fb2027c06d0bea023401784d711721e0c3e3804f15da3b940af815d055a218c4c9817f1c2622b44558b33009a3422027c02f09ae17d404688b911a2013c68d86050072388c21d88bf01e6280a027c08d11a200bc26b85f511721f1c3c183b709e60b844d38b1d0a3205740d5831d02c20d043028863132605fc0fc820319ba22b4455804f02a115362fa808d005e153457685ff0d6f3c7c78e8edb09ba03d42d288428bff2bb42fa808d005e135c45c8c190f8e0ab418e834104ce07d43048ee68a9b17d42a68f1f1e3a18c428c843b1c35153604688d10bea00bc26b88b90f0604f42a682e10c12218c712454d9c4628442548b951b4a1adc2ff439d8866047212fc0310739067e21287cd04be0cec3868591033e1532394c6110bee1b22234c4691c311c8e00e8604873b17d4046839c8de710cc090412382462362373c4dd06b91b76192818e8db700ac21d87fa8177135c29980ba8d831f9c3fc82ec88d311a471246b797f6346a355c4d510410f8e3a687e70ff20f8a350c4bf173e0ed230ec01713de18743c745ab802216aa34cc4d7104119d632d87f48cc7135c350464d80263a1a30ec4cf17a9186e26184c708061ce42a284d28c2f202446c460f89aa183c864461589aa2eca2b8c3250ae117fe21d8077105d1736320867a8b6f3a144f78da48b4310ec34c459f8d762ff42d986b68b1b01e44d74583802e2eca2b8c53713dd158e00b89368a7b30140d187a10e5d14ee4498b328a5b10ec03e8b2a833f067c87d450b897a168c48644e581021392274c369204113962728015029e178c01e833d0a6a008424444df804e33aa226c81f0a6612a4240414f829e) (ReplayFast.packedGroup 6 0x84671423397423e720acc2b51255034606884f300dd0406287807280df05640379061001a17cc13b8a9717c20924195810082b301bc027906104ee003401c8a970656444c2f98249015a00141da83b1096a2d4a037c15900de013c27680050e4e173c182831d04a6013c39385cf060a09dc0448be1065a0e441c780390aa608cc1b884b300ce1a5c217806f10021fd483f8a9d0afd094e62f8575204d06ce1cf85d481ff01cc780409b80a23c02037c06f0136176c86f409b850a013c00285db00e6026a037c0ff00de3c442ec8fee80df013c002808b050a094c32385f10a8e13dc20a90ab08a611d42dd806e81ff189c07f81b30fa1189e07f81b3009e001477c8073080b17843a341b382ae013a07fc1b301fe0a14785439f8c8212f41cf849f076a15ac2a785b306290e7e25e86d3080a0c5207fc0ff03671f44027839f0b9e022c32084bd1812138c4e081b3062a1acc89c439f809e190425e85d514fa101c4f98a4481ff013c002803900e63c0477c805101160e9a073c0ff0f9d013e073839f009d139627287d0820324cc080826481cf039c276862681cf013c2f982fb0d8e41840738c011df9039e27680730d6e039c02746c78d8e3f4c2ec8f048d8f013c2f982fb09da2edc0394273803200546674101807209cc08046b78fa2411c27846af88fa2a4233ec459137601ca326c6930a6a1e7a153c433033504be2f5871312c1013e097833d09da04bc0278bed01a213cc3268325025e13b4027827720c2003401c8113054e173c1828be10bb60cb41c783910aa60dc411984b300ce08bc7df90150dce403a153d06102260c940688277025e003401c8751054e1cb416d836d06ee0ab4122869709661f14057842f20f2176c46388011fbd193609790068c4f0c44027412f8c9a04ba0e1c0511e6904be357812f17fe04bc7e681c30a6603441928bc909e63f2a0e1c12f01a23ec2097c6af09da034409781c3187631c47ca41c389da070c7d3412f825e1a6409783250a6e1abc068906109ae2f24089867d0c12203416d87c70ea242142f28627115904be06886af04ee13b48308fed0102135c0178c450226208400c80151bf2358407e8aad157612cc09781b708bd1abe276863a83db00540f644818556195c3e284a920f2120234cc0810175070e0e18f848d23006400d8d8081a30344830467f805e2f1a068c8af01a10a1601c82850bc2305c22a85ed22762e9c4a646518f0e1f12307c08904ee00e48898785224e220c34b45ff805e0952027c04f1df50d76303804f1e0e3c1426c835c8bfb06f434b45b78bb240822d6cabf1eed15d67e68f9b0866238a058c02102c602c22b2c5db1ff50eee040907901be1d2c1dd88008abb00941ce44ff81fa1f6227dc2b5171513c62ec901a89130b8481b4437859619c2028c60700a110c60098b3087a716d42e184f114310d1e01d844f011603e45b587d6845b16b446b81ef806a44d20f6c02101d5074e32384bd14fa0ecc1f783f103a61ae4273869110d22a44371415793f617c43ff84da80a301440ab863b02e201b44508edc82af18ec0f781571a2638740f68b01067907be31d805103ba3c2c0368edc83bb17cc2f3879b08b1067e3be83b482af3bbc03980510c7617cc52a833d02ae14d404087df1a2617cc19e80890076008c73f8013079a29ac24441578b1e3c2a028c07300a2001477e409b8bae3bfa028c1570c7601440b8819f011a026a0cfc63b114201420abc63b02ae014204dc17f06de05c42fa803702322dac48190fd01360e6c27f415781f205c2028ceef045a18ec0ab877f067a067c03981dd068e01440f78d091a1e28b43fc894080a301442ff43479c32226c66e834701d507760ee83d319e6343c21c812087a707b40f7cb01024a39ea0eece191136020434687ca833f34742b28e2502c32c0478a4157845a18ec0ab8e7d1e3e344470d8013003e01f4192874504021e4c3b185f502c20f246cd416180fa004c0c980f1104628d4051412580fa0c9429b801f149e1d2c3a2880d0f8a1e4c09288d882af18ec11683d302c20dbc0cf81dd03de37fc73a815711fd07be0ee81610a6e10c41a38d0919ba07bc47f44318ae236720b0c3250a6e17d4046803d05ae124c5b58267085e15d42188cf31bfe05846bd44318d1a17f419285370ae216dc0d78da2833f01ac0cf43d38aca38941fa860f1dce0f4c5bd4347803e008c709422d8c7608b4776865d1dd60ccc685864d0c663b52116c63b067a18ec01d86510c763ca432e877f064a0c840ee864d0cfe02041168cf317ce2f8c73a8023109e1d14436811d0c4a13ec2ae865b086210dc3dd422d845a0c9476e81ef14de0d1c4c381931b3907be1928d9d0ae2208c0f787910f820ab233fcd0f1cf6366476c80230ae1197604485f5089e036c57387af22322df41d68b9516e9194e41190d7106119460899054824b04940c6464d8bce2f6a092c125171518ee0398efc8c6312a487b4161803e0582307c03d0bce389478a8d1d003e2dac16b82d91b4e0fae133842f02c10cbe3e6832f08cd03e61f5888f147a046407c45ff9df239ec0b880131a1d16b673c80131a1903e62e780f880a3226c028858a8acb193468e4513805e192a286c125031911a6291856480e701cc791433b95be0cea0c5c17f03150bc626e89b280e7013c03982f108d2)) (q (ReplayFast.packedGroup 6 0xb6619287450e9a41fc84487f9055a0b6c3568e4d0c9a396216bc2b30bb60b5c1d38a791c9e33b401286a085af0b5c017822f07c2181c1db830716550ace19283e511aa1f143fc82ad210a089c16d86ad05663fcc58285cd1fb90ace46a87f9044e00ac29683e1045e2fba092c0a701aa023c1db8125045a023c158c5d90bfe395a092c3b7024a08b608880e8824b17d404685db024a06d435e83b7010e23cc20b822d160a37744d89008845b2c146a54125864a0f943e282ad05b62e2c15982b100561cf43f9882d11aa14b41f085d9024a099c10885e50459029e0538c0e85af30842ed82bb99da157472d40a7854a035404780a705760b5c1d384bf14f216e42b242d791aa1f9c01582d7045e132c1f083b5082e25f47fb8fe30bde065444e8ffc85af176c160cffb13ce405a15dc02b0a5a0f844cf802b0a5a0f8411785db1aca3fec5809016814f03540e3808f01aa0aec05380850be60b5c2ed82c085af08bc26581af220e1abc1da42c18582279c80142c180563fcc7ef8279025e18547fc40a7874e176c0da88d50fce00ac65c82c1045e0f840538fdd113a3fd2160cff3188a403a15dc08f11aa1fe43f3802b01aa14b41f0899f1972176c1f0822f05da3fe42d08fde854b303c06a808f0bea023401588d5022a17640078161130108b6117900b15ea40d206ac84501aa072a113c4351001072e2ec8ec0824b00ac21d86110c26035c38581ca81ab0354047812500fa303a0eec539104504960ee81250e8a41fc27d41dd80560ada06ac5b7108a03520edcce519d62afc67741999c9e257473640d581aa303a092c02519d10356047802b01aa17840da86ad00ea023416d83e50f8a27fc22481250ea60a2475e41258f8a27fc4f382891d69035606a808f005601f43a29093024a17940cc82971d8d06662f288f50f8a23543f3807d00560edc15a82ab063a066418383a307c2076c00681dd153a0a2a0eecc290d0e2fba0edca9702fb099c0be41998bca0d0413a8585051505f6015807d0e7a1fcc4cb83df14ee10ec7fa412581aa17cc09285db0ea61e6c75e4125811e0354092802b00fa1cf43f988f50f8a23543fc85f3056a176c3a989cf05560b6c10882670f363f7c0cc900e824b01f40158125056a1d4c1448a50824b176c3a98ac50512273c170901481ab023c09280d482c302348bd412593ce0494015807d0e8a424c26b88c101fe1b6c0be82a51a8604a47594125890e044c30240ff80562a4a06ac08f11ea1f1415580d50be603fa06ac5e501a903fe3cd82ba81ab23d43e282ab056a033e03e84d717821b6c767408f819e112c0478125006a3ba40ee8161010a06d406a80fe82c3112c0478ee903ba3c1c1928125006a076c07f86ad07360b6c77c82ad106a14e43e0842f10ae05820edc44b011e04940678ee903ba0356783803501aa0c9470b81ad03b63be429c84392149076e78383250bea02342798efb1dfe0d742eb81af1e05035604d814911ad033e225808f024a00d470b81dd1e0e3ba406a809b019e052604281b481ab112c0478ee903ba3c1c19281251c2e03544738ef881ab02342798b051df5033e192809b0d5a0e6c16d8ef901aa20d429c80cf0291063e299807f1672217c0ed838901fd049622581dd011e3c1c0928ef91dd2385c1928539035a239c0c790a50f2a10bc21c885b01fe058643b86ca829339e404d89ef08ea06d2092c44b011e049477d808d0bea385c0ee8f071dd20524005816101d208b20a4c44b011e049477d808d02920e9c04d4161864a0d344f284691e090496225808f1dd207746868e171e0e2c1404380111b2d023e2258eef007a05840478b6b02e1023e2258e1d0582112c0ee8161010a1274002877f067a089c0478125022a179c01e82d71e1e28543cb86dc85af01f4192803d0bce3c2c28f8485142a45dc21c885b0f2e1fd453188350d92063432d82f90abe1fa2092c051073e0c140928d16858300f45b58160844f112c0ee8f2882c322840b0844b05820cf4186803d0bce285416b87ed0d1a089a16bc797064a0cf4299818e8583058422582c1067a386420a8b04858300f42f382d705b2099c21785751c3a179c01e82d9085e0b5c133800507d60b046cd4575800a344466e82c18a6e0c945594161800a112c0ee8e251e3e369c68e81611e6a053478a801f002200f434e821301e21f0c16041618022001478f83eb02c1147e299907901be1a5420044f78bda300a1c4c85b085e17bc13c84730c320932146c64b0ff106d62f782790d3a1ab4280828d0499052613c85010d5a1a741468340810f17d404384250f9a073427b81b5071203a40a48b7689ef17d404384250f9a07344689135036a1c342c88c948897112c60044f3822223421cdc5ed0bc2023413c869d11de0e6a272c51f07e50dfe1bf8604896701f430b444b8896143a1f5c01f007a179c1f5444b8896303a249c4d9136503c600f807701e1112e27285e70bb2223c2f3803d16d6354400f8de307d70b5c1f582d88827069c16c40f181e24552182c05115de0e7a0e6c00d11a610940e6841284df179c00685f10232124c225873f04de2a3a0eec30503b911d60428d9683bb077477e44158b56343a1cfc0511d050c162f98c010bce1e6c374430394363902142c5f30f36132c117830311e60fcc2118a46816b02d40b84253804e) (q (ReplayFast.packedGroup 6 0x17c40d7812b176d04963f3880d014d03ee39e82011552038417640d980fe10d4542406180c2036400a8d3081b3018404780d919c2009407d81251c6602040af8e350ab629e40da83e31c71057e0408ce1004a0e7429a8e39075e17bc0d78e3c824b03ec0478061025a02342fa8ce1004a38d40d78e3d09aa2bd43058aa50e9903ee03080fa81b30184047815f024a058453c855b036a03647ca4161805623543fc8f7b044e05844f38f9082c326ec7c3839d1f29057e0928061011e04b42fa81af0bb23e240958fa082b303cc126412d8a160b92095c08d0bea00ac26a8660824b018460340e9805643ac36040d992e6033a06ac5e10bda04c2067c02b0a59029e44e89fd12d9027e2e78c0880c3033c00a8ce9011e029c004801d013e033c06c806101aa002c0d6812f0b9a12fc00a8019000603a409282790c6a093418e90850f8a1e540c3819105a2263a092cd43086a0fb42b48d5e81d306b409785cd19aa35746a284bb04f2140421a824d12460fb418e8d63214a2f0c23640d58b9a0054092846080c3023c06c80cf013e029c00a801d01aa03a416b80090bde09e4280863500c20932074c0150bb6353418f8d4481ab0054001843b0bb603545e98c3281b3027c053800b011e0edc07480cf013e029c2fa801500320074004808f035a036426581af172a09cc10c8cd681b3176c2fa8c0319a903562ec8d5a819f033c04f80a7011e036406a801d001204ac2ed812c825f174c33d412d8b9a393c7368335010217bc1268745063a41fc58e85691ce104ae2e6801d1842049604086a081b3033c04f80a70012023c09280d5025617bc13c85010c6a09342ed80d900c3002c11784cb13760ed419684f9071e01840a24125819e027c053808f01aa00742ed80d90bb204947238b5507ed04961ce8e4a81ab17d4067809f014e002c004808f076e035461240cf813e029c005808f076e033c07484bf0b9a16e45f740cf811e029c04f80cf024a132c2dc87d0824b007487587f90fce01f42ed82ed0bfe3f7a067c09f014e002c004808f076e17d406780d5845e132c3f58b9508460a1448180610345033e03e85ff1851027e42280d5014e002c00e808f019e027c09285c70d5204b42f985ef19d639bc4388e6d064a457a096c00b0b8e0074004812f04f2093418e85db0dc2393a092c1251c1231147034125825617bc0048279049a0c742ed812501b202045aa81af137639447298537179104ae72c8c451c99049600e874520fe0ad400485db01b2273c27d82ab05b60c741268497040e1e6c73740d99c9e311472d409f814e00242fa80cf0016007404783b70256142c2e3808706a6240c354809f12ae056403c8d77198235d46bc86f11272058c6b440cf81aa029c005801d011e033c87587f901b2171c09285db1d9a3ad411384051da5049600585c7003a01f43a28777056a0adc09285d30be617bc02186311ac1049600e82b7056a23d43e2807d0012176c09289cf0556061481d40d981b2007487587f90fce0bb475740d9803a0adc06c85f30bde3fdc4f3901281b3007400485db025a06bc00e82b511ea1f1403e8009139e0364155412d856e0b04092c2b511ea1f1403e89cf055632e406cc2db063a093424b817c819f029c005801d0bb6033c28585c7024a0adc3d940cf811e029c2ed800901aa007406c80cf024b176476540cf8bea023c0d788f3019e109413c85010c6a26ec0af40cf819e3aea06cd0eb00fa17d415a82b701b205640d7812481b317d406c89bb02c2400206cc2b5139e176406c82e1160d04964e785d9091103560478607014e0354096812f024905663a2907f17161eca097c00b0b8e04bc0408c20825f002c00e87450bb6066483f8e7309f6383a092c01d024a17cc097839d1c9104be7048e470de6397a092c1250c0e007439e85db155204bc0d781db02b2391c55f8e5c82b30e747038ac71ca104be15d8e4e825b002c09585c7184904ae158807911e610946b940d5811e029c06a800b025a04bc2e3807d003a1d143bb852d07c243ac3fc85db07660ec42548417167e2c5c75a86d9025504be03e843b003a14b41f090eb0ff220bc1d983b10952105c59f81591d5904b6005812d0b8e01f4005801d0bb604bc4ae8d44825b007403e87450eee14b41f088f50f8a43ac3fc880d07660ec42548417167e33ec0968d3c81ab023c05383b701aa0a9428582e5010e10ec00e85db035a1fdc6c682b71bf90a96303801d076e43ac29687e707c20a9419780870a8a103a152c43b00fa0a941d984a9056605646c242b3835a1fda152c07d087620ba06ac5f501aa142c172812f803a176c6b282b71a05035621d807d0bb620bc67e8d4d07be06bc6a740a7811e03540538019002a0acc0978ceb0b9606d2097c08f01aa029c15982a5002a00640978623038e33346698cd9086a212c356412f802a006400082d9010a09cc6668cd30a6a10d4356827915c60b6c66b8835025e336216cc1b505af350c18f8d4a85670a9400a80190006000416c82d719ca10cc15942d98c461a8466642d78876005400182b39a8e198c61942a58c0a17d400a8019039a3342053c0a7054a01f4092c0811c91029e06a808f014e0c9409282b305ae0b6406a808f074e29e432882ad210a0b6c3568e6c85b30be401282d885f30c946758ce719ca1ab41dd82db1685) (ReplayFast.packedGroup 6 0x2af426b818485af0b5c0f342e583d62b5c16cc06903850b5e2e0850285632b9409a82e705621a6458542b182e20b9c4da85d7005a0b7425682b084a701ec54c415b8062302a045c15b04a611744638423045e132c023808b1dfa01cc616845501b2270418a86b310750ace29d821a811f0c74047425382b6117410c828b1e1608bc1f08533115a3bf20adc047007605b43bf8089067a1174265822f118e2cb420b815b04a63c2c04083ff0fea3c9c8448a8884a7011c79d80c51e29056e23e833d008e00ec2f1815b0c7a059c2bb8671055e086477784851e1505b601d844f214203e45b5825300ae166c0be4037817a011c0b6803705650b4622882710c590ace1688069056506e62eb81b885a307ac0e182b38bae26d40dccae516161cdc814403782da02f402381b9006e05c405a8b6b02320c6c37c8132837307ac0e182d103d6070c17381eb038619243b681350566175c81181b920510ace0f589b50387426485681c305361b5a0b6c0bd008e05b415981eb0c5e263416b9129174a059417382f3064e318c63582bb03fa16cc35d42d785ce0b46179831b082e109412785d71bce24646aa42c185760ec41da84c913850aee211841f13861b7a15bc7a90f8a32aa159c1eb0c5e04d40f5862f15ca16fc5854285a25205942ee85ef04e21c743148b0915a905b605e8047050a07ac0b6886b0c5e175c1738d551bce0bcc18d8417049e2462142c0bd008e07ac317828515ca07ac0b6886b0c5e00a42eb82b19aaa0a946f3416d90d6178c3da816d09362a8c2b38ae10ba616cc27583230ed21a7a152c0110f610a160f5862f026909ce01984fe84cb001432e425382320d1a113c08b0c3502463228090844703e41e842198b6e3ca2047c02f011d03c600880f0840f00141e941518b66054202cc01300b1046e170811a84071a4446b41ef805e094a04dc0730135053e0ea814e83b7075419e41c3859a1eb20d9c58100c100660ea801881a30344030406f80de01820ccc3f502e105fe25c84e2809f013c030417d88a62dd20bdc5ef0c8206540d940cf800a08b2023ce1d019e011c0be833d1df5011e03080470fbd035e0a680d7118d011e0be80471df905660288f22808f011c0bd806d1e163bbc4968f22808f05ec0be804700a23a0c0e18159060a304c60e817082b33bc401481590bea0f242b88c2282b300a4787807f0399011e023845902f6231c78580d780c217d4046817f084a0dbc87e8158808f0fd422c817b02e201fc01488c7082e0664791826908722cfc3f887f32096035c5a080471a2505ee22c88fb02f60534785417b9e5205ec77741cd8e9a1fe4406844c833300a4075418f8dd6152c26841878872080a0bec0cf1e2e05f403087de82fb0c7c0be806d1e15061606f908f072a0f120beceef08b205f40c28f151e26135416f8608830b01cc2f7880682fb01cc6168f0a82c3155c039415f8b4a0492067c0051dfa018403980cf0bda057c03685471dbe2134518415f80e6033c2f680f508b1035632290bc819f01cc0308eef01aa025c76c80730bde00ac789815f0c8e01f487084bd14f217341e685a51cf6033c00987e70766260c1fd8d0e82bf3c3403985ef0bae3c4432081b282930c940ef412b8be626a2074c0051f6103662f6906f082210f420f840a80c30064777806100323872047c4dd11922c72043c02b01b1018600c808700c2023c78580d588b212f42dc4061803203540308035011e01cc34e822300e617bc13c828312c2153439085b50b3a15542924087811e006403980870032023c0398061006a0dfa06ac08f003219f2067cd99002e39ea043c0d508b1018603080cf010e03a4095808f00323c2421a8073010a09e42f7824d063a1dfc53d40e9810e03a4030808f00320c7c04280730bde09e4126831d120a3c52074c12b00c1021e047801900e626ec23b808f00560184043801900e6155c4dd90e1086a14d45718f26819f0184067812b011e006407440cf80c2033c095808f003201cc04282790bde093418e814902be0584042802b076e063c794416180e617bc7868f13035e0efa0afcd1d0b7e343a0a4c02b163a1f1c092412b811e006427b8072819f018400c808f019e04ac074c0e91e1104ae047801900e617ac60140cf80c2021c047801900e6021413c8557152e23d44f3831d0f8a2c747894087811e006403985eb1151018603080191b3a004400c8d1280c3018404380cf00323c5a067c08f086a01fc0158019150a3ca2043c0191e2e023c015806100fe1cf4554801900e626ec28b80730aae0422030c019010e018478a8b051e11018600c806100ee3672030c019011e01cc1f287c50bc2023413c86350a020d04132831d05360182043c08f0056006403980871e12366403b86150aae3c4a043c08f003201cc06783e50f8a021a067c0191835021e2f0808d04f218d4280834104ca0c7449480618d860ab200ccc0f0032033c047801b000600043e884350bb21ba45e98ec080330184067808f076e021c00c80f680c317c4067801900c204ac0e680f6825707bc07b40cf8a1e303c04780e9019e1f4409686e8819f303c04780e9181e018409580350292033a095c08f0056033c3e8828b0dd210846168615176d033e095808f09e21ba41a880ce8257023c015812b0bb216dc15b8ec08257023c3e8828b0dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x35a06ecae51ffd035e5858fc480af035c02b803700e23bba06bc03703d604e431b8057806e037419b813f00ae035c01b80dd010601c403985eb00da0e1c18e814501163c4a0a2c03102bd04fe01b807102c2037606b8a1f006d035e01b807103d6035c265822f118e04e423e806d00e62a442f58195220d035e02b803700e2035c0368073070e0c74785808b066d035e06b81450345035e01b81eb0c86035c0c7814a81af00dc3218057011226340f5813f01ae03740f481e705ae084c388800b2226099c23587a9211e037c3bd818705cd068e1db81b91ffd061e0c385d71bbe094c6a641879bb6094c6a441398c7e132c0348a0e80af00dc0388047143e015a02fc5b9176a12a43fa90890d4d015e02b803700e2011c09c805f00af015c01b8071008e061c5d282c10b6215144c69129173205920c3c187006e04540d18115006e01c40238057030e0c6c12782f3082e070c48c873303931cdc6f441c39aae097c6a341a380e2011c0e487371ccd061e01b805700e2011c0f5862f030e0b0432185b10a8a1c54555418f974a17c44c6912905e60c6c40582bb068a1baa0c3c03700e2011c0f58057029718bc32182f306360c9c046841f09f203740f3850306320c2c0a581fd0e2a15f206ec2c301b9035e5d28069006e2634894813f02c9015e02b80d7006e01c4023813980d218da06bc05700bf00dc038804703d6070c31b4057806e01c4023898d00be01a45d2912902ca04fc06b80571caa1cdc09c413f865617cc321871701e715b4298405f806e01c402381eb0386017c07981871caa250c09f87a90f8a32a20c3c1eb006e01c402381c3028b1cdc09fc3b70372407a09cce710267175c73540f380be035e01b8071008e02ae7f587371fb1017e02f8e5503d600dc03880470386017c48e853503d600dc03880470386155c321898d076e035c15782c301ba002400680f3076a0ecc055847d09ca0512079c5f30952132432b8705063a063a06ec0dd03ca24a411840dd8be6095c1be83451621035e0f5803700e2011c0f4850305ae095c1c7800d050e295c54b405f806e01c4023805f00af00dc0388057008d017e0f581c305cd015e4a182b6806f00dc02b805f025e126a056c135204101965c481e909f2263a02fc037097e0ecc5c4847d0222001402f8037015a12fc1d98b8908fa15a40888b3300c9017e1f9805f166d033e34d8849171502b601b84bf07662e2423e8569019e019600280ad00c9033e0678036819314441f94065933e2e2423e8064815b16a488a842c80cb2e2485184a080bf0014272899e80af00dc2e6845c806f07ac02f82d900be019404481d5006e07ac09980571ffe40846a8802301e600ec17380ad03d2079c551850304261c441c7911304ce07c46f184470f5102b602f80650112075401b81eb0266015c7ff902101e641d417386371aa20abc09c83b5082e0b7401184ad0552035c22387c4811714d4064405785e60c6c0458423083e02b416181e7062e1a14262857d0e721f5416b859500ad02b618d825705e602b421182b3011605b419385f5011226341dc850306fa05941a0813f084e03741b884c501c6002c0d1413380be01940ea8037044640847ff80f38c6e3f1426b908c80cb017c0ea80371ffe017c0ea80371cc204cc03280f300be075401b82e7204200a429981870c6e1e946f14187a036061c6a8413380ca017c0ea80371cc205c402f81d5006e0b9c7e285bf204103ce02f81d5006e398402f8a6501e601940ea80371fca01fc01490211bc607340088d5081e7019402f898d03aa00dc5d2828502e23f1407981330b7e18dc39b8e6a82673e8c39b903681e73df439b8ff081af374c6f78dbd1be61a4c29983250ce901960f5805f05e6109418d899100ca093c20b81d5006e378c6a889191cc10196179841f06360a7c12b808d064e17d44c68ba500ca0aec1be81650b66318c16880dc80cb04cc05a405f80ca02342fa845d099608bc4638b950b46316c06b816d03b20fcc28e86730ede0b1c02f834101e6447a0ecc4cb045e231c5ca85f5011a316c2118b3300660fc439c890311d2241c02f88650ce5035e2fa808d118e316c211822f0996168c5ca81eb01ae07641f985b30a3a22444e086730ede0b1c0c581db8bea09c45ce911e83b3231c211822f09962e5404681eb07e2270c0c58451185a0c5406c40dd8d7607f432485e92195022e21280dd0f99019603287d10115023e02f824880cb0194045845d011e231c20b822f07c240040ed85d905ca3eea047c8c7082e08bc1f081ed091608540ec8533011d07667e681d91f3508568138533042907b64638417045e0f8427882190a6607b4047cc010062023a0f6c533118e105c265869b0fea07b40a7832517ad07b60f68d3085cb00c415ec08122b108564568fc6811f10cc1e0906d07f1019604580650fba01940478bf51fda3dec7f582df09b21822047c06517de022a032c08b05ca117426580650b7208bc1f08bf51f0e401472a808f070d019611783e100ca14cc4564065845e0f845fa86071f36328c81684d500ca0b7c33c8aeb042a1f1442087e3161a077c341908906be14ac15e42e581163004172808b17ea053c28742e58dd2022a0adc02902b50ac66b9801119d106160088444806f07ac01b808b05b20ac4172816d136a00b416e8ae51616) (ReplayFast.packedGroup 6 0x31409980971f76372c53e801700f6105c01685a716360352099c031012e04cc00b807b175e0a1486a87e7039240345fa90088393025c3208a7d097a158417a41339bb60c3c6f68081174103160478f71012e36f403d80311f120c3c119408f811e03147d84095811204ca047c095039203140478dc9002e09040148e42848301ec04b874d04821fe45fa8352811f025c6e4801700f6106431280231a7214d40c986932252417c3fa808f0f263f34192818c84832ebc7e541c9812e025406281c9002e090418f807b005a1d343fc8353860e066a120c097012a03140e4831f1f72022420c807b002e025c2ad8a7d097a16a41d9847d08be1f5c40b80ef00ce079412782410ec600b4100431f812e3ee4187cbf5097a0d340bd41c99b8e190453e84bd082e16a41d9847d214610b452285bb0aee13d4338866b055e1a2406782891b9d04ce187808e818b025409981c91ba23f6401880c51fce0c7c1838e490ac609a441686110bf217ec06a431f812e1cdc7f5863d002e00c404489f50ae201e47f68bb30be6133c47b82db061e023c16286b115a219b40fe82130da20f643a4430f84ae24a40f241f1806207c2062c737012e2fd47f5408f811217cc047825b018907260e48031127a072403d8031012a005c04b8baf050a04cc1879000811f023c0f4430f97ea40120e4c133012a00c404b81c917ea37640df8de4839307246ec41338062025404b864114fa12f42d483b308fa428c2168a4505ea16ec2bb87e10fc613d4338866b01c241fc5fa82af0d120a241878b8b1bae005c099430f94fa12f41d9847d2146291426783e10c060ade53e841701022e841ff85391bf1025604a8f6e84d716a42a540959b7602547bd8017006201ec7c382b70c2a0a142374095812e00dc3208a7d097a105c2d483b3005a11f4851842d148a16ec2bb84f50cd62fd43448289012a3dac1358db51eee01ec18f4095812e29f425e83b308fa428c52284cf07c2190417a87e101c23dec30180951b890c160428930857744a488f8b59184e251a15cc70f1a09063e20f88250529025e18280970bea126c0c74253802633420bec029171d036e00285f501b6113c2c7817d223106661928537096601f43a28acd0f2614320c7c02d047e04d404b4147806204d6179831b082e093c06ac01700f22c7a04bc0d505ce025c0a3818f047e005c09a900b1fa2066431982f8826b08fc03d863701ae066417c80dd00460a945d78135147640a20c7c097028e00c415c823f00f6005c1298baf01d6005c03d900b031e106418f9016857300c47c68dc11f3e01ec00b8615050a1ec47d48fa50aae3eaa0a3c037012e051c25780dd0956035c0cc82f90046213a135c21d002e05c46da41478bae18dc15c8031012e00dc257823f00f60a1486a8acd0d820c740a384ab109d051e80483871cad025e04b82e6826701e401890d505761f9c25483b3076a14f417a4097812e035631b802d0f49025e06a8637061e04cc0028dcd006202045d782531bf6025c6fa40d58bae18dc002803701aa12646f180d700f600c41428baf028d03562eb800501aa0c3c6e5813380f6031a06ac5d7057200c4187826b00f60a1456683530bde03540994353864a40ca135cdf3010209aa099c8a5159a080439e831d01c22aa41c382ed02650d46040831e812b02546df434d800a0ecc1da85a908fa428c21691150349063e0c79014868f020c465433d89ce127a19bc013002e332a19ac4b107090cbe009801719a90c2e01880291c890a1e143830b19f90c7e10080e10d350b960f482e503cd05be2e1816e8177037405680bb01ad0a8612e808515c20a843e74315806200a4702430f802e08fa186ccf9002236020cfc19f07610c2e1438017199d0c1601b83019d82175c76242f99aaa175c6a842e586720c6428142dd802e03aa16bc4ab09de252a163c0170026333215dc3830b19039e04180e684c325243e740e782ca098407342b78f623e6a14ac3b507660fc43974223844617b407a4287802600446c2428580f6094a138c01300223642111c4bd14fa088c1d942639ed618547c14253886625ec20b843e847f2bfc6f14231897a171c53e83b309b6088e23e842d0b760fca10ac34f047d081e3a6880d064a236429b84a917f107d625e8a7d07660d3c23e8bce83e30b7426b836b0b120ada0ecc3f3037316cc288854f148904fe09f81d903720d520f6ca7114e630120dcc1b9060232140ecc4c1059a44ca0e3cc05222e11fc31640578062015a0d1c25703ca0a5412241438346050a0e1c2c30b82079a0dcc2c904c607a20d1d08121d1063e2ab900e830f166427a4147987a406a09fc11109822b0209cc26103c903161a283ca80af00a47204037806e071c01b80710272011c03680570076022419e8a3b1e16031479340578272015c01b80711df904e601b813f03d604e431b413f806e04fc0a58169028d052e2628b2c828f07ac01b8139029617cc24d813f030e00ec0c28171040e154401682df011217cc0a385a511ee037440688430f02136488e89a709221a0c25481ab0a461c1c1da80e3046a07d20c3c187027e00dc0b881eb02720b9c0d18c11031d068e011818f81ba0c3c40687f90c99061e01b81eb0272052c0c2d01f0bae40a209fc1eb027e00da0afc0770309052e01b83690bc607ac09fc13900ae)) (q (ReplayFast.packedGroup 6 0xc01b8557013500a622e8003811e2b0c0148097011e03e40148097011e0254047802904ca00cc01b8003011e00a404b85f50a0a3b1c16f8e0b1b0e057c67f4033821600a604780970bea00a4001803701ce00cc74d40578572363a019c08f006e3ae4753825f1d8d00a600180371d8200a404780970576096c82f912902ca318c04685f506fa30b401b80030c7a07ac0198327018a031c18a81fd1d863a6c75c8ea71d92382c21d82690a6e0c9402b85f7104e1844109882903ce199c37740578d92419c42984a90d1d00a60018037011e025c2fa808d03d600cc16a831b082e093c67f8d871232382a001c097011e000c04a808f0006025c07c800300ae008c014808f04ca33a202bc057026a023a02bc08f0006025c02b809597e604640b4405780ae023c0018097064e03e406d81a304a6025202bc003000a3762001c1a3011e025c0f5800301b2015c04782f30636093c20b8105169a1d9483f8fcb02923f32082c147011d036614485e9013b18fc18d825b04ae0bcc211841f011a04ac1628ad1063219bc261840308822fc202bc08f012e17d4073808d0006068c6e48dd9028a37a202ac2f3069e0c6c12d8423083e023402a85d101b2114422084031122319c33982c503b5015618d82f3083e0a7c098825b084617d404685d505ca0b145a5837d05a2100c4e04003811e025c0f5863d05e60c6c20b824f0066000c02a80c502b6035202ac003011e0bcc18d81eb012e00cc12784170bea039c0d1805500ae390c7e680290ae1015e01880d480ab015c06a400383d6025c04780330c7a30b46e48031000603141298de51ae610ec1348cd1084202743a4873d00aa42fa062c31b04b6095c179841f0bea023482f837d068a1b9437681048007023c04b85f501ce30b40d18dd91b9200c40f58033006e000c04acd73033237aa001cde51ae610ec13484991bd60c9429b8003105a216c39440038a6e000c3ca80df02460632019c31b04b6095c1798423083e0254062834f20be05440b280330e5d068e08581a282d305a42018b2c8217025c04780f905e60c9c06d831b049e105c6dd8e37123234c207cc601147a03e408541a383463dba04ac63d05e6107c1138095058a150a0d1c031011e0c6c12782f3082e03546dd4033811a00cc39c81b7077203b2062c2f3083e0d3c0a8831b04b6095c19385f5011a03141f982c507660df40b2866718c607f205fc21b017e11541c3827f22520d6c0e341318636096c179841f0bea023482f837d05a20416201829481cf25e407a40c7a0be190453e84bd12f2063c1a785410cd629142738b4a811f023c01b8eaf018e039c0478037020a287c1508ec8820b07c4063c10502e2039c047813100f6031c01b8133802233fa082c08f006e3a9c0738037011e041404b803102661cdc7638bf5037e3b0a099c0371d7104c601b8d86820b039c0478097006e190453e84bd082e0ecc23e842d214615dc52286710cd61b4c1578689051204140678eaa820b025c53e84bd076611f48518a45085a1b4c32085770cd61a24144830f07c2105c0478037006207243f080e1056e01ec8ac83ff0a723b42073c08f015700dc74d408f806e023c0b8809703d604cc073808f006e0414055808f02e20b1c4cc80c6820b0014089865e81cf3dec055c0ab01ce023a055c0810262023c0b880ab000a10346ab8cd1020a351a098c08f02e202ac04080970c7a2154002840d19a235446a38d59002e00b43d840ab811e02ac073c17103e102ae047800502e234c40118f871b7624f47c9408f83463ec40d1808f01ce02aa047c0e703d609042f4808f012e04c42f98266815702ac7bd42678c8229f425e81d9069e0ecc82f883b0cd5039e0478a1f03463ec412081a3011e025c01b826704ba1ed4073821308c63fb47f283071fce39247ec88270bf60c8429b8a8284cf18f41428a7d097a29e41a7843704ba09cc3da40c58c7a07a406285028483299404741a3811e287c0d142338d72166c14741a38482099c119808f03460a847e641a3810a1ed455182af03d62b840d1831d05561f1416e8b191c850b760098d38850b020c0ec4267811e08cc1208037012e097404287b515460b2c139821314ca00c40f5828505420b744a187a90f8a099a16ece5f037e39ba150c0970f6a2a8c165825d010a00dc150426788d6099c46742a1855e1f3c03383b1082e033a142caa305961ed40428ae107220cb40d14273897a0ecc06587ce8483023c073c097006e2a8c1658465183e1ed40f580e715c1020e07e808320be19041398a7d097a0d3c21b8faf0f9d076653e84bd130610a40ec83b284673dbc047803714ca1ed4109823308ca38dc4a187a916823e52119c08f03e3025c01b81eb02671ed455182cb0541039e1c880e6818b1ac419c408f811e03147d980c5011e00dc1ed8dd31efa04cc0f88fda826707244b387e6818b04cc062808f012e3dc46e5801700f608cc7e780eb00460c2c69d905f012a14d47ea832507ba194c24084a91fa60abc1da863d069e19c2119c08f0266372c03d8017018a3dc42438097006e17bc5fa8fd305be2ebc011830b1a7602245f283872252417c4b4825b068a0cb429a832106da064c4d0413380620314047813305ba1cdc01880971be22fd40df8dec826700c404b8dbd002e01ec14286151f3a2fd47d040c5811e) (q (ReplayFast.packedGroup 6 0x1453e841701fa084c08c8f4d02ae0182058c07d1ed63ed469b8ea305c206b405841198192052408c415783ca097411841198192051c53e8417000a2d447a340fd8192051c07e811916a200140648f47029300140a4411990a23d344dd8fe681fb03240a38851097a29e432085cd000a181c23180fd02ae3d3403083b50766441c11889b708fa15ec08c8b4b07e60e4433785b30a221e640dd81a503c21b547d8843b130a277c0bb8a6c82af00140648147167e1fe40ab8149829201820abc07f0b9a00142938ba11d16273469040fd8192051c42885cd000a03f47a689bf0ade2cfc5d087f11d162abc69040fd897a001464983b5076612dc24140c981fa287c06441458c1a0f3c4c481831315032625e83b314fa11f420b81570b9a00140648557028a324c25b83f2828b0014415809a81930f84320800500de3d3404081450ff20ffc29180c9093d051603781451d16348476b801b137105160a285130036005467a41458b163b9426e861e81fb0014118403383ae03f400285cd000601c404d8145006612f453e83b308fa441c1f98511034a1b541c340fd800a173400180710136051453c84bd0ab6073c53e83b3130603f421483f10466270a0ebc5b700063ca20eac8e10a91073e00280330185063e7a58e951b6600bc47c40c38b8e12f426d834c81070ecc1f783f114fa105c53c86410ab617345ca88691e9a260c040818f01061fe41fe83ff018610bc2918e2b093e166c3ac418f800a3d1a041c3e101061ae426781cf0b361d642ac8e2a81073a54017864b16a2006c71580831dcd05461de818f1d1d03661d983f107de05442f980d8831f063c7a68645005e0d9c2e38a7d07660f841f883ef07861f8407080810c3e1a6c53a897f07fe005c2178523093e139c0b3881b0aee36cc3808dae831f19141da818f0a820cf20e9c079002e080406a80e1049e2c945ac8f4c839301e4177411f82360b8426b802f102a273c08f89d4838f001425e823101b20d320dbc1b71e8a10e47a441b7887610d47a741b18032068e0398ed6833f000c15f8d228333009c0168e2a831b27ac41d836282df0cd433b4169886620ca0b0c641028e00140fa813f8b8e000c715800b136e051c09f8b4904421f644c88a7c82770b8409d415194fa063c1eb84e71489051e0a3802f02a1057e0f28a2702ab07ec1234147828e05460028e428293287c1184147828e398c0a48e610bae05440aa8a7d1cc905561f08417057905461d984bd1cc905262858e48828f10147158145800601c4023413984ee2dfa09ac49b021104c6012861482570c4c18b81e68083010400982988247023413c863502160d04635832c821b086c2848155084a043419d4119936e2d7c09c40a183260282085c10904f2178423c847281c7088445b81e703660c2413b9110814301e4003841b0ec206ac05080ef01c5042603082fb00dd03ce88680af0a5d036e886831b01b60d1429740db811a003c28590ed022501b6001806c817f0f1c057c329113d02ae05580850366088401a896b221a2d2460a823704760594104837901e642b404b40ab916e287c0d9409f89da018204cc9910fb1025e3ec8cb702de1be2033c067012e000c0388073008e0e1c195800307ea011c13f8be501121174187855b14fa02bc889409780e2000c0398047012e015404485eb0f3604240a28476812f01c40018160811f015452f406780ce000c038803702b1019e0018071008e116c35e809680ab17442ee80db00aa019c04c808f0156027c01880bf1fd6006c038902d0bb640a40408206813f036c02a80670132023c05580bf00e200c42ee809f205a15c46f440bf856a2c3433c87c481570154001804701560acc78540ab80aa000c023808f00ce036c2ee8f27070e0c7429a8ab0811f023c02a409981b6019c2ee8055013202aa04ec0370395026601b8ec7006200dc00185cf01320514092807501121f1c3a681d7008d026616f84d5006217440f9892f0f521e9c15780df20fe20fc4b6849103be1a0434184a9063a1a9432a86c5103219bc769406780aa000c2ef8efd0bbe300202ac0550bc21f7a02ac5e100ce3d342ee809d0bc2026402a409d8bc20d9a04cc5e1017e042c04c84b10a8a0a544e183b1083e100c1b340998ba2115c04c809d0231026604e812301321c6416040998246188451284d3083e0eb489e8009001a146c04c41238ba2115c08c85cf02460b0409583ab0962067c266877d083e146c112911702621b9411a88fd03c904c64918aa703d104ae2e885cf0dc615cc55541238b621514555411987660ed414a83f11486108c5dc410b8bc2019c7a640bf80ce17847a680bf0bc2115c6d64103804a349205fc10301b617742f082f3021602fc66f8e2f004a004403c8614821700ac20b831b049e24646958d1f024a1e0c14b406781b617842ee85df0b9e3d747a38f5709aa436420c8066820b10740d841038bc2177c7a340f981021852073c2d906cd036e2f080951ea1025e0018efd00e23f32033c49b1b59006604b882b0032179429482fb0bea0754027828101b6183c01c808904ee444c033810307622f341d940db83aa006413b8281157600e42f288790bca14a401c8089081103660e9879a818f00bc8bd40c580fe009c83d8b3e812f0754037882a812b000c145408f8a1e000c777403380e2) (ReplayFast.packedGroup 6 0x3a9c87680be817b00bc037848700a6047c7a340b380de121c029802f1e8e013c00689b7017d00be01780938232014e0378487016500be0378487009e024c0378487005e0ecc2548c8d00a6217417c402f805e040c03784d713460484243804f076e0f8423e83ad07e61394456880f0b761f8c849907f017a10b409482e1132504a623e83f318ce061450f8909042902f6017806f09ae268c2438b3d00de121c02780bd00de121c027800b001a0c04072831b0a7e07842a9412180de121c08fc0d3009d046603784870fbe0d9c16c81128207040c037848701663d02088c00b0825040e31b806f090e013c05ec9b70179036e890806e817b040c08940a1842e34c2037c06f01b60462037c119023e01bc0908129022204b400580d1005e00340da80d3204a355c00980a11cce01241cc8fea8143004c069800b001a09dc09d81e9017a2a8c127902d1bd20c94050413b84ee034c15781c91bd204d489585cf0a0e2922088c12d001603440178111001a0b8426e81b5027e0abc154813b0f7e1f140b1899b13ea354c1788cd1143e356209fc00b001a06d426e82e101a202f4551813f13b21f4c13d8d58827f020403c84211ba217d428c412d81260342095c00b12bd04a608c811100660c02090c091023101be0378118823f001401980d68233044c01b8f51009e044c87680dd020701a440140d38bca002c00681b5221a32e405281e503d230ac07e838d05960d0c122824b03ee174c5fe859f01a618e207ed10d0bca2482052c5e5014903be0f0820f040a083206dc0330051036602382b30135035672a8dd901e2351a05fd10d0be602fa05ec5f3001a07a40f3829b043e02fa049c00d0126038a05cc5c907ce0fa4258816e816f001408940b3806e044a052c25b1241024e11087b480bb3f040b4901080b3078412240578042455c02e404d816e02e4077819100b22bdc094404b936e03ca024c04901e603642fa8c93136e43b4046849b01b60074179831b049e105c07180d5014a1994143821d02360c02024c07d0bea126c04680e305e6105c18d824f01b2048c17f832705c602f407a85b307e60ecc2548049035e08bc4db83c7063a443412d816506e205cc6318113001e007402684f900c6012c3328287043a047c19b404b8e9a012c2d78a41018e13645c9404b84021d8c5a6852100963782026c0bd1d72015c5788e9a809302342fa82ff05e60c9c171849b01c602f406c812301ea16cc1f983b3221a07b418d84f910b2045487680e50d760f1c1be835718c609d41b880b301aa07bc18d824f05e6105c04685f50936038c052832705e60c6c1ac808d0bea126c071910d017a041c07e83ab009a024c0248901066221fa024c049110e2214444888d111613f435f83648093012417c4093912a23c44a8888112a624ec17e80930521013617c804d141903f607e8153009a0be207ec2f71162233207ad11b08ce1f5206cc2f3064e0b8c04685f5017a126c071822d006603642fa849b01aa0c6c12782f3082e0294074c2f900260c0206cc0bd03dd035603b823e814b08043b1823f014a0be2041c03900c1010614c80410105033e46f864f11b9032619b830c81873de410e8262816704ac86e4099871a0ddc1bd409180660d9a041c017198d01be0198636805b00b4081403380661af432084bd0b9a001404c80b3025a01bc54e8a45076a15ac00c81b901360324048406f94fa02cc04c806f00661af432084bd0b9a001400c8083013502ce01986bd0165026601986bd013202ce2f780f502f502660f5809180de00cc35e8a790c8212f42ad80050bd2432c4ad8a9d14fa02445228a6903aa076441c910106b2321412c8772812300cc35e8a9d00de29f423e8a790c8212f42e6800514a61b4c288857b0e0602cc1ac83f306920d1c3b9406f8b9a12f401986bd0122138454e8bf50c82001403784cf09ce21a40618bb10cd619c4344868b055e29f420b83a908fa228c1f9857901321d44067809b059e42bc00c838d068606f40a280d5040603a434d802d051903560198641097a0bd43f080e10d360942067c033097a173400280031e9a02040a880cf1e79026600280330d7a024454e84e100de139c53e847d07e6105c32084bd10d2030c3388bb107c22fd453c855b0b9a026406a82cf00063d3409f81b716a23a2c0908f3c81ab0d2c1a18772818729f4059c577114501be01986bd0122138454e8bf5097a29e4320855b0b9a00148798a45076a29a425881d503a2076441c8593013201bc3818259137901be5d886710fb601bc2e786a306460bac1ba8427071a44ac167406f8456126c85780b2806700cc0618641097a00141d98a7d00de0344064c47d136e0fcc1498b490bca0d645a5866a80df12f41d9806f018616ec0dc406f8066030c32084bd02fe03d41d98a7d08fa101c24f851102ce139c0378083869e294a019c033010604b47a6408387ea00cc0618083000a3d2c017808117423d9c0ec8222810700cc2e680c31d2a00147a5802f14f212f453e83b3082e0f840418db3031e005c03c80d50c3a133c3a6824f063a29143fc8b590496074c4f68ca4818700cc2ad85cd019229f406180d9013301845a48221136e026206cc0330192214425e80830be6071a061c4bd07660fbc1f886b914f2156c00280d909ea030c2cd85970eb103264b980c910a2)))) (q (q (ReplayFast.packedGroup 6 0x82c0f782db00220102024c31d0556003c3e2801d00221d2a017c02f0016005488682c3059205941668009011201242e785e7009a003405d404d801609d400a910d015e2c44123837903c20822025c1850cfe035a024c015001609d4157800d16760cfc16d8c41002201040f7848d055202b406e851f0f89004611f801105f101064e786368073002c00a910d02ca09d407e82e917fa0024105837300b100be005802f01ca0052017c02f001600d41c6838f01da00bc004800b04ea00e40978248807300540f0812f005e00240058275049a0db42e2820a805f04bc00a802f00ca005400581e112d619ea017c0150016039413a81e9048e0db42e28a04805b002c2f7828280572c5437b805a8033005400585d10ba625ac06d898d01ca0a4c19f80ed04ea0db42154015802a002c0278005013e006404d401580160184044804f01060e9a006c00b01a2002c8868075007e005445b802b04ba2a8c06387990e6a00b484c800c805b0204173402b801600fc0638998802b0054005803f071e0e5c10f8c1f065a266455a8528802b01d4005803f0be602fc1c7821f0f6a038c4cc8039027209dc889829d0b6a11ec2fe400d8b7a1f3a005c015001a002c01f8f4d005603aa00ac3670fbe00547af8a1f001a002c1db803f1e9a00b416c804100ee38ac049805e805b0d9c00a802f1ebd005600a8049001601340164015809a012c0008015001a002c01f8f4d037e34a2025c3670096299416c8041009b0034005803f009a3d32025c015001a02441b3800b076e00fc7a680a50bde012c026c0770b7e38aa025c001032a34ac26a8104802b00fc7a6800d0a660d9c00583b70122009402480150022004c02580a51daa17bc0ca832517923b92025c00d001600fc7a680e71afa29940df8e8e809300fc7a68081001a00fc0e68f4c801b02447a8400b9e8e002c24a801900160124023400b9e8e002c0738e8c801700fc7a6800b01a638ac03f800d010a01e40658a1f003a3d7c3a081cc801b002c0698e2b001a012c01f80d302e238ac0068f4d009a015400b80c51a5101560b88cc6809b00fc7a684170c02349c20c8cc6809700fc7a68013003e18940258419160236ba025cb011ec1002e00580d30331002e048800b1b56005c01f8f4d00f600347aa80d31c561d3421c87f903363d4a005c00d01223d5401f8f4d010a097400580bd001e004c715801d00fe001c3ae80c5082e0132006c00d08b6024402a811514ca223c6d58d23050e012c7af80a3012200fc7a684191ea5028e715801f007e0d447a6404b805e0d9a006c45b1c56024402a8115111e0034025801f1a4d012e532809100aa223c020803f01d63d32006c11514ca024402a888f008200fc7a6845b1c5601fc2f7800d039a3d7c0178126801b00fc7a6801f198e106400b803f1e9a01ec29a81930c4a1a4c00687ef0fea093c3b087930146208c0c4831d018241c4715402b803a00ac71580498112003a01fc03f00920244025400b8016067a076c00b0285036e00581c281a7002c32f40b5801602d2065c00b0381031e0059060817b002c83a40b98016415a05bc00b12a9010e00580428167002c59940ab8016234203cc00b057d01de005875680df002c25140698016129202dc00b094d003e005800e809700fc7a880498bea0424025804900f2058415140498bea0124084404b801617d4084808d026a038c6a38dd905aa0c6c20b824f027a246472a403f807e121c0278049001604f42fa804b035e0a8a025c00b090e013c025806f027a01a42fa808d1c6e0bfc09a80e300b639944db806b01ea0c742d983f3076612a45788e668097121c02780f30bea023409a80e3221a012402582a3071e023401c827700ed012e243804b009d01e6005813c80ef24448898443021d01a6005875a807f002c03b803f016602342fa831b0936093c7a39075057e01a47154077882e0bca034cdad1232349201fc367001602cc01f87570bea023424d80ab05b236b402080c700f21d3201fc00b09ae0edc04680b3001e17d424d80ab1c5600fc0348dad00ee160c74640b38032011c159816d034502ae0058722814b013c0d8409981560182049c1b71c4d023e12b80a480df17b4091406b878e0422029c38f013101162f7810a805f00cc047400d8ece0ffa005c00d005e024c2f380450016034c7f5811101b500360228093005e179c095821f001601bc0068053004201ac05f80b701ca407c816872b04ea0a948958de880d70114069809280a7011401780930f92002c0698d56808b014c03784870089002e029806f090e002c022c04f0fbd002e059805300163d7c029802f00de01140b88d2500423d340758011143e36b2022c02f00de121c00685f102260b540a581a70e49002e059802f0bce04ac109800b008a02e47f685c900d60f846f580f102da39a205cc02f0bce04ac10f800d017d011601787c91ab209bc69f400b805e179c095821f0f9202cc006800b017e3562005c02f0bce04ac08182e100de1364243800b0042172405c8a150a6a03ac52690d90f062f2449f842f082e05740d58177008a02f41da8137022502f6005800d1342225c0b580ed019502ce081811900dd00be017810300de02cc7e680bd1f96046626c82e10c1102ce037848700a600bc7a3804f020600340598fc9017a3f2c26c82e1123e) (q (ReplayFast.packedGroup 6 0x390472c82a71cad006623181530032009c0b18d851afe27446c840279a72333c5088cd28033006469c83071735006648c88b501e1003e0058015221a26dc002825b02ca0004004806b047209742f785d3017e00d401e801d00260044006803f001e38b416d83a506ee00cc0f382af0ba600645b484c7076a105c0138201139e038461783fd0185009e06482870cca087426b8360803306840f382af136e1c0c5a589250952012c020400f83c22d2c19c40058002002400a800b03ca07e41224001801600548868001136e003c00c80050be60a24057802702aa0792013c03f002600b40058001002a003c00c80050512179c4db80bf221a287c057863f0be60044006825b015208dc0b28995004e07fc37a837903ce19a437e8531006609ac1da4027936e18fc5a58957020e08241c081e10e3619bc33684a90d9e00cc11481ef004e030c0178745212600e44098e47052e3f8201cc0b11c7d00be0ba80c9050e0b1c5088e06804f07bc013817501920a1c3558664804f118c100873d01c22aa4010817900c6009c0a982ed022e3a92013cd7303263822010c20101c21d14844864c801f000400a802f001500160058015000226dc886803904b6059413a800504262a6c0074005802a002c00089b7002200e412d801304ba00b4006803f000a003e00981ef0072002c00a8001136e443412d8165001e08ec00880a904ea0974016800d007e00cc5a58b69004212a401383390ba20cfc02982db074a01040ba80c9050e199410e8a110d56046c703404183de1d2c3a282010e9a1f14849908901c2010406182ad064a3f8c7db80ff1ca501061908041103e0f544008b73086a0c0a020c041177a123c7e140418d8239a2013c1ef055e0784025820904020b6c07089cf185e030c5258400804319ac33985d101dd00162f3818d01de2da433984a90b920f8400280430092010440290891336009c010874502ea199410e849304e1009e6ab8cff09b2009c520811b0439009e246802709be26cc67840498b920f8400282871d721d3402b8a5c808717241f08005101a0354020c48f223a14dc51b80571acd00e600a800b000226dc0098011221a00340f281e904260abc165800f02ca021413a8043007200140c68b2f05b6010402484a9091a0aa43e280df0042009c673911d19dd012600285c900820f84254804b0e9a273c4068049000a447475c8d2f039236e2024cd5700ae3a82021c00b002a443400089b703d20b2c0b282750ba2174c024833e80730004019801303de00b400a800b001e02140f482af000226dc008800d007e2d2c02084a9009600e402185af1482135c5c940439fc2017480c4039802a0004016800b221a26dc0f482cb02ca09d40078085055e0044006803f009a007c18e803905b60e944e78f6d06ee010a026c5af0c2a2ef2025c2870cca2e1410e4043801a1d3440687e7002a000401f800f064207a41658011010a0684005910d136e059413a82af005a004c053801f063a00e41ea82db16e6273c07d8f78808319ac1a783b4805705d40648665043a10ec47140258e9a2b343f38fa71f5a16b47c2401f850e1d2c566885b1f223e3c7c581e31ef100060008013818e002a000c02501ba0004056803f003e3fa400a80130022002c60a83050a6e007c151802d008200ac21882f880732ea41234013802a002c01c89651546004a01cc00b002a4434007804302ca2d8401c404380220e3c1694013802a002c00f82a30022003401f82e700820cbc0438012803f0a8c0008025005a0054005910d001a00fc1908537003e2a8c4b281e903ce041c12d86ff16c20b9c02180530082179c183827c808700fc00a800b03d2023c0f3825b16c20b9c13a821f0d6a14dc0cb8537001a033c3b5827d0081007e151801f001e02141578537005a0034020827d0bae10e437d8dec80830044180401f807e0b9a000c0150016004400685f3143e026400082a300270be400f830100261cf43af823f134a035a015d02f1aba2d746fa4001801632e42f9809900020094006818505f204c406e4001802a287c012802d00160044006803f000205d41438cb90cca1aac1734025802200640748019002a002c0078025046e031c12d808f000a0104104833f0ba2010c25a8b610476003401f81ef00561d341c0818700b6164c5ef814705ce1b0406b40418016031c0028011001a0b6c0f7874521260be406b8185060213745ab4025802a002c0078019000a00340f482af0096173c121821105b6010417c802501ad012e008801503d20abc0058005001a057c2ea8645009618da016c00b002a44342f782790d5a00b40f48049884e091a016c00b0bc209e44778015221a096c01681648033003c042800b018e004400a82210032079201ccc2b061208dc104402f81fa023c52c40198366025a008c015001643b401780190022005401f82cd05cd00be0088015007e2a1c1734011802a002c886803f00220214055825d12122a1c05b80c70f32067401782af0586050405f81650a2a09d42e7824500720c740f7804900d22c3c03740498c6e0aac3e3818501ba049406b402f95460052008c00b002a43b40088019802a002c4c6896501d9004600580c70022002400c802e802300541668637002a002c07180b7221a0b0c164816504ea0b34157800d009201ac12285cf03c2) (ReplayFast.packedGroup 5 0x312471b80131a61006600580170a6a00144d68e36802f30ec00f80170032003a00fc00500fa38da00cc0010062002c01b85f50c2a00242ec8fa1032a301a00bc001006e004461d4013835209b2002c089000202e40098005004634c2009c001006e00340408c3a800b002c0038761000201c401b800d1466004c00288c1001d001600080370076116c06586cd0009004e0008037001a30ea005c00b0025005600580010006011c01b8089017201cc2f78557032a11dc0008003002e005477b8e87019a3ce200bc0010006011c0068eeb1cf6033478840158002000c0238073070e0c7429980151cee342c77984ab05ae196483440158002000c023807314ae0e1a009c095000100460a68008801f30040078001006e000c02380d91df23ba404d8e79070e019c2f7831d1e0e14cc008819508e225c478140118002000c01b80d91df2003c77480671e0e14cc04d8047070e0c745e48f04801f002c7dc400d85660022005c0330019002600585f5000a0004004800f00223004472850f114e2eda008c00100060562007c0090002000c02380050016003c4538c0100222eda007c0030a1e011a004c0010006004c004800e802702cc6a885d900a2345a008c5f50002000c282845c801f0004036800303d6062a005c00d0066002c0008003062201ca006c0290001002e0028001000601cc018806d001600342b88218801b00040018100801703dc004c08d0bea1ef2002c0010006072c1cf4001801600540088013000200d400283050012087c0f382af047e0be40e48300801300540058001006a004c0088005060a0074004800d007e02fc00780ad064a18da007c0e90e8a1e4c11f80ad05ce077418040058016000401a80090026004400a910d003e001412e8260800b002c00a910d136e006400280170066003a00fca5b002900660008009002a002c2f7850106fa011200bc4270741003e002831d002a0004004800b136e02fc01a803d003a004c008910d001a00fc00782af059605941b980191ae6007c00b8132803f2b3471a82551c610066157831d0032179431e8a090d460e2c4a282288033007c0158acd004a30bc54280c2801f002c0008035002600548868107000a00444db8957001202fc01e801d001a00fc0f481e7049e096c11a823d0726084c0d7837116962da4007867309520062007cd7316962da41588673004212a471f88131c8d00160058001006a004400a89b712ae002405f803d003a004c886800d007e01ac2e785d30bde0014127825b04ba08e40b28107001e0ba47168213006618ac5b48faf095200646b982b10042394c71982071c8d008610080e10042))) (q (ReplayFast.packedGroup 3 0x240868421000200dc00a8011002600340ad8005000e01c4001874b0f8a086427d81ca802b000401b8007000a002c00a800f002e1f44040814f0bc607340e5801d056a121200bc015001e00040388fed000a053c2f185d909d10056002800b0002001c0c04013800e00140058001016a060400740078002006c04e4005800a001c00d8001006e28ba003c0050002000c0238089006e02e41994005801600040018005008e022401b80b9001a01446858eeb1de2008c22d800f01f2005477a40058016005c040800500020fd400c800f02e205f43a28793038a001c3ae874d101a1d2c3d4811d0c4a028441e86a70b0e) (q (ReplayFast.packedGroup 1 0x11c01b800d01360e1c18e800f000a022c005400d8002000c00380d3008d00260008003000e011c03680b30566099431d4007800200dc0098015001a) (ReplayFast.packedGroup 0 0x240008003000e3c2c0008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35622 : (runProg 6 (evenMask 217) (s35622,get4 s35622 0) p35622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h13 h50 h52 h66 h75 h77 h85 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R (R Z7819 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z972,Z5235,Z972,Z972⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6216 u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2750,Z7040,Z2750,Z2750⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),Z4741,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1191,Z5482,Z1191,Z1191⟩,⟨(R u112 Z2071 112),Z6622,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7210 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z385,Z4925,Z385,Z385⟩,⟨(R u32 Z1426 32),Z5742,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z6760,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3207,Z7535,Z3207,Z3207⟩⟩,⟨⟨(R u13 Z633 13),Z5071,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨Z1624,Z6022,Z1624,Z1624⟩,⟨(R u48 Z2403 48),Z6908,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,(R Z7709 u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3763,(R (R (R Z7836 u52 52) u116 116) u118 118),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1018,Z5259,Z1018,Z1018⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,⟨Z2830,Z7092,Z2830,Z2830⟩⟩,⟨⟨Z268,Z4775,Z268,Z268⟩,⟨(R u96 Z1244 96),Z5551,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2131 u97 97),(R (R Z6668 u52 52) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3050,(R Z7246 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u13 Z1476 13),Z5816,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2287 112),Z6809,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R (R (R Z7552 u52 52) u116 116) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z718 u77 77),Z5133,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1653 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6955,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R (R Z7725 u89 89) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3856,Z141,Z141⟩,⟨(R u85 Z1082 85),Z5277,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2006,(R Z6504 u89 89),Z2006,Z2006⟩,⟨(R u113 Z2927 113),Z7138,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z305,Z4839,Z305,Z305⟩,⟨Z1333,Z5649,Z1333,Z1333⟩,⟨Z2172,Z6713,Z2172,Z2172⟩,⟨Z3109,(R (R (R Z7278 u52 52) u116 116) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z504,Z4997,Z504,Z504⟩,⟨(R u32 Z1535 32),Z5859,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z6858 u118 118),Z2332,Z2332⟩,⟨Z3321,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z775 u75 75),Z5181,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6128 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6989 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,Z7780,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1133,Z5309,Z1133,Z1133⟩,⟨Z2025,(R Z6582 u118 118),Z2025,Z2025⟩,⟨Z2979,(R (R (R Z7158 u52 52) u116 116) u118 118),Z2979,Z2979⟩⟩,⟨⟨Z346,Z4897,Z346,Z346⟩,⟨(R u11 Z1376 11),Z5700,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2218,(R Z6737 u89 89),Z2218,Z2218⟩,⟨Z3151,Z7497,Z3151,Z3151⟩⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5958,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),Z6880,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R Z7623 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z920,Z5201,Z920,Z920⟩,⟨Z1818,Z6168,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7020,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3645,Z7801,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R Z7823 u118 118),(R u65 Z24 65)⟩,⟨(R Z983 u81 81),Z5242,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1911,Z6232,Z1911,Z1911⟩,⟨Z2795,Z7046,Z2795,Z2795⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z4748,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1203 32),Z5508,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,(R (R Z6632 u52 52) u116 116),Z2084,Z2084⟩,⟨Z3033,(R Z7216 u89 89),Z3033,Z3033⟩⟩,⟨⟨Z401,Z4929,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5746,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6793,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,Z7539,Z3222,Z3222⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z5091,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1635 32),Z6035,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2407 48),(R Z6912 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R (R Z7713 u89 89) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3822,(R (R Z7840 u52 52) u116 116),(R u1 Z100 1)⟩,⟨Z1036,Z5263,Z1036,Z1036⟩,⟨(R u98 Z1963 98),(R (R Z6426 u52 52) u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2835,Z7099,Z2835,Z2835⟩⟩,⟨⟨Z281,Z4787,Z281,Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5564,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R Z6676 u118 118),Z2136,Z2136⟩,⟨Z3075,Z7262,Z3075,Z3075⟩⟩,⟨⟨(R Z480 u9 9),Z4969,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u85 Z1501 85),Z5826,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u13 Z2305 13),Z6814,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7556 u52 52) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z723,Z5141,Z723,Z723⟩,⟨(R u96 Z1657 96),Z6090,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2463 48),(R Z6960 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3505,(R Z7730 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z154,Z3861,Z154,Z154⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5287,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2013,(R (R (R Z6511 u52 52) u89 89) u116 116),Z2013,Z2013⟩,⟨(R Z2942 u89 89),(R (R Z7146 u52 52) u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z314,Z4851,Z314,Z314⟩,⟨Z1350,Z5661,Z1350,Z1350⟩,⟨(R u98 Z2180 98),(R Z6720 u89 89),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7282 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z510 u66 66),Z5004,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1549 96),Z5866,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,(R Z6864 u118 118),Z2342,Z2342⟩,⟨Z3325,Z7601,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5185,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1797,Z6140,Z1797,Z1797⟩,⟨(R u112 Z2484 112),(R (R Z7003 u52 52) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R (R Z7784 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,⟨Z1167,Z5357,Z1167,Z1167⟩,⟨Z2029,Z6594,Z2029,Z2029⟩,⟨Z2991,(R (R Z7162 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z350,Z4904,Z350,Z350⟩,⟨Z1404,Z5704,Z1404,Z1404⟩,⟨Z2229,(R (R Z6742 u52 52) u116 116),Z2229,Z2229⟩,⟨Z3155,(R Z7513 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z611,Z5059,Z611,Z611⟩,⟨(R u32 Z1581 32),Z5978,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),Z6884,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,Z7630,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5206,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1846 98),Z6180,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2626 u116 116),(R (R Z7025 u52 52) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3654,(R (R Z7805 u52 52) u116 116),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3710,Z7828,(R u1 Z36 1)⟩,⟨(R Z988 u81 81),Z5250,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1920 u97 97),Z6370,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7051,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z249,Z4756,Z249,Z249⟩,⟨(R u32 Z1221 32),Z5526,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6646,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3042,Z7224,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z441 65),Z4933,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1450 96),Z5788,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z6799,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3236,Z7543,Z3236,Z3236⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨(R u96 Z1645 96),Z6050,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6916,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3445,(R Z7717 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R Z7844 u118 118),(R u1 Z104 1)⟩,⟨(R Z1040 u116 116),Z5267,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1980,Z6436,Z1980,Z1980⟩,⟨Z2839,(R Z7119 u89 89),Z2839,Z2839⟩⟩,⟨⟨Z293,Z4816,Z293,Z293⟩,⟨Z1309,Z5584,Z1309,Z1309⟩,⟨(R Z2161 u34 34),(R Z6688 u118 118),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3082,(R Z7267 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z488,Z4978,Z488,Z488⟩,⟨(R u32 Z1521 32),Z5831,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u13 Z2311 13),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7561,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z5145,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6100,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),Z6969,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,(R (R Z7770 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨Z2017,(R Z6524 u89 89),Z2017,Z2017⟩,⟨(R u50 Z2960 50),Z7150,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z320,Z4868,Z320,Z320⟩,⟨(R Z1355 u89 89),Z5679,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u11 Z2193 11),(R (R Z6725 u52 52) u116 116),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3135,Z7289,Z3135,Z3135⟩⟩,⟨⟨(R u11 Z519 11),Z5017,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1559 96),Z5871,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u77 77),(R (R (R Z6869 u52 52) u116 116) u118 118),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3331,(R (R Z7612 u52 52) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5193,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1801,(R Z6150 u118 118),Z1801,Z1801⟩,⟨(R u113 Z2512 113),(R (R Z7010 u52 52) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R Z7788 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3882,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1178 85),Z5414,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2047 48),Z6604,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),Z7170,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z354,Z4911,Z354,Z354⟩,⟨(R (R Z1410 u75 75) u89 89),Z5720,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),Z6747,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3163,(R Z7518 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R Z616 u75 75),Z5063,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1601 96),Z5998,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z6893,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,(R (R Z7700 u89 89) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5217,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z6198,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2724 113),(R Z7029 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3663,(R Z7810 u118 118),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3759,Z7832,(R u1 Z41 1)⟩,⟨(R Z1014 u52 52),Z5255,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1934,Z6396,Z1934,Z1934⟩,⟨Z2822,Z7087,Z2822,Z2822⟩⟩,⟨⟨Z262,Z4767,Z262,Z262⟩,⟨(R u96 Z1236 96),Z5540,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,(R (R Z6660 u52 52) u116 116),Z2116,Z2116⟩,⟨Z3046,(R Z7241 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z472,Z4938,Z472,Z472⟩,⟨(R u96 Z1457 96),Z5807,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z6803,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3251,(R Z7547 u118 118),Z3251,Z3251⟩⟩,⟨⟨(R u13 Z680 13),Z5123,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1649 96),Z6070,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6951,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3452,(R (R (R Z7721 u52 52) u89 89) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,Z7849,(R u65 Z126 65)⟩,⟨(R u85 Z1072 85),Z5271,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1993,Z6448,Z1993,Z1993⟩,⟨(R Z2890 u118 118),(R Z7124 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4822,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1317,Z5596,Z1317,Z1317⟩,⟨(R u98 Z2167 98),Z6700,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3103 u116 116),(R (R Z7272 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z495,Z4989,Z495,Z495⟩,⟨(R u32 Z1531 32),Z5849,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2315 13),(R (R Z6850 u52 52) u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3317,Z7565,Z3317,Z3317⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5160,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1770,Z6116,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z6985 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R (R Z7776 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3870,Z162,Z162⟩,⟨(R u85 Z1124 85),Z5303,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2021,Z6574,Z2021,Z2021⟩,⟨(R u50 Z2964 50),Z7154,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z326,Z4882,Z326,Z326⟩,⟨Z1359,Z5693,Z1359,Z1359⟩,⟨(R u11 Z2205 11),Z6730,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3144,Z7493,Z3144,Z3144⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z5035,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u32 Z1573 32),Z5942,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R (R Z6873 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R Z7619 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u50 Z898 50),Z5197,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1813 u97 97),Z6158,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7016 u52 52) u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3618,(R (R Z7797 u52 52) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3886,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u85 Z1187 85),Z5453,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2064 112),(R Z6612 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z7206,Z3006,Z3006⟩⟩,⟨⟨Z378,Z4921,Z378,Z378⟩,⟨(R u32 Z1414 32),Z5731,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,Z6755,Z2242,Z2242⟩,⟨Z3182,Z7531,Z3182,Z3182⟩⟩,⟨⟨(R u13 Z622 13),Z5067,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1605 96),(R Z6010 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z6900,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,(R Z7705 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z968,Z5229,Z968,Z968⟩,⟨(R (R Z1892 u33 33) u53 53),Z6208,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2746 50),Z7033,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3670,Z7815,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R (R Z7820 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z979,Z5236,Z979,Z979⟩,⟨Z1899,Z6218,Z1899,Z1899⟩,⟨(R u50 Z2752 50),(R Z7042 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R u65 Z221 65),Z4743,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5483,Z1192,Z1192⟩,⟨(R u112 Z2073 112),Z6624,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7211,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z4926,Z386,Z386⟩,⟨(R u32 Z1430 32),Z5743,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),Z6761,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3208 u118 118),Z7536,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 Z634 13),Z5072,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1628 32),Z6030,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z6909,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R Z7710 u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R Z7837 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1021,Z5260,Z1021,Z1021⟩,⟨(R u98 Z1955 98),Z6420,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2831,Z7093,Z2831,Z2831⟩⟩,⟨⟨Z269,Z4776,Z269,Z269⟩,⟨(R u96 Z1245 96),Z5560,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2133 u97 97),(R (R Z6669 u52 52) u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3051,Z7257,Z3051,Z3051⟩⟩,⟨⟨Z477,Z4966,Z477,Z477⟩,⟨(R u13 Z1482 13),Z5823,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3261,(R (R Z7553 u52 52) u116 116),Z3261,Z3261⟩⟩,⟨⟨(R Z719 u77 77),Z5135,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1654 96),(R Z6082 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z6956,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,(R (R Z7726 u89 89) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3857,Z146,Z146⟩,⟨(R u85 Z1084 85),Z5279,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z2007,(R Z6506 u89 89),Z2007,Z2007⟩,⟨(R u113 Z2930 113),(R (R Z7139 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z308,Z4843,Z308,Z308⟩,⟨Z1347,Z5652,Z1347,Z1347⟩,⟨(R u98 Z2176 98),Z6714,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3115,(R (R Z7279 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z506 u66 66),Z4998,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1546 96),Z5862,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z6859,Z2333,Z2333⟩,⟨Z3322,(R Z7584 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z777,Z5182,Z777,Z777⟩,⟨(R (R Z1789 u33 33) u51 51),Z6134,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6990 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,Z7781,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨Z1138,Z5312,Z1138,Z1138⟩,⟨Z2026,(R Z6584 u118 118),Z2026,Z2026⟩,⟨Z2984,(R (R Z7159 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z347,Z4900,Z347,Z347⟩,⟨(R u11 Z1379 11),Z5701,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2223,Z6739,Z2223,Z2223⟩,⟨Z3152,Z7498,Z3152,Z3152⟩⟩,⟨⟨(R u11 Z567 11),Z5056,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1578 32),Z5960,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),Z6881,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z7625 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5202,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6177,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2615 113),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3647,Z7802,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z7824 u118 118),(R u65 Z25 65)⟩,⟨(R Z984 u81 81),Z5247,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1912,Z6350,Z1912,Z1912⟩,⟨Z2796,(R (R Z7047 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z233 65),Z4749,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5513,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6636 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3035,Z7218,Z3035,Z3035⟩⟩,⟨⟨Z403,Z4930,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5749,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R Z6795 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3226,(R (R Z7540 u52 52) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u13 (R Z641 u9 9) 13),Z5097,(R u13 (R Z641 u9 9) 13),(R u13 (R Z641 u9 9) 13)⟩,⟨(R u32 Z1642 32),Z6036,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6913,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R Z7714 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R Z7841 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R Z1037 u116 116),Z5264,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1968 98),(R (R Z6428 u52 52) u116 116),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2836,(R (R Z7101 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z282,Z4793,Z282,Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5580,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R Z6680 u118 118),Z2146,Z2146⟩,⟨(R Z3077 u52 52),Z7264,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z483 u9 9),Z4971,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u85 Z1507 85),Z5827,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2306,Z6816,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7557 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z724,Z5142,Z724,Z724⟩,⟨(R u96 Z1658 96),Z6092,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z6964,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,(R Z7731 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z155,Z3862,Z155,Z155⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5288,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2014,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2014,Z2014⟩,⟨Z2946,(R Z7147 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z315,Z4854,Z315,Z315⟩,⟨Z1351,Z5662,Z1351,Z1351⟩,⟨(R u98 Z2182 98),Z6722,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7284 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z511 u66 66),Z5007,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1556 96),Z5868,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2343 u77 77),Z6865,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3326,Z7604,Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5186,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z6142,Z1798,Z1798⟩,⟨(R u112 Z2485 112),(R Z7004 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R (R Z7785 u52 52) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3879,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1170 u21 21),Z5362,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2039 48),Z6596,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2993 u114 114),(R Z7165 u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z351,Z4907,Z351,Z351⟩,⟨(R (R Z1407 u75 75) u89 89),Z5706,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2232,Z6744,Z2232,Z2232⟩,⟨Z3156,(R Z7514 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R Z612 u75 75),Z5060,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1582 32),(R Z5986 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6887,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R Z7697 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z936,Z5211,Z936,Z936⟩,⟨(R u98 Z1848 98),Z6182,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2718 113),(R (R Z7026 u52 52) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3656,(R (R Z7806 u52 52) u116 116),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3715,Z7829,(R u1 Z37 1)⟩,⟨Z989,Z5252,Z989,Z989⟩,⟨(R Z1922 u97 97),(R (R Z6378 u52 52) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7082,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z258,Z4757,Z258,Z258⟩,⟨(R u96 Z1229 96),Z5529,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z6648,Z2110,Z2110⟩,⟨Z3043,Z7225,Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4934,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u96 Z1451 96),Z5791,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R (R Z6800 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3248,Z7544,Z3248,Z3248⟩⟩,⟨⟨(R u13 Z676 13),Z5107,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1646 96),(R Z6058 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6946,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3446,(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7845 u118 118),(R u65 Z115 65)⟩,⟨(R Z1041 u116 116),Z5268,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1989,Z6438,Z1989,Z1989⟩,⟨Z2864,(R Z7120 u89 89),Z2864,Z2864⟩⟩,⟨⟨(R Z294 u66 66),Z4817,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1312,Z5589,Z1312,Z1312⟩,⟨(R Z2162 u34 34),Z6692,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3094,Z7268,Z3094,Z3094⟩⟩,⟨⟨Z489,Z4979,Z489,Z489⟩,⟨(R u32 Z1522 32),Z5834,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R Z6835 u89 89),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7562,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z739 13),Z5146,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6102,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z6970,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3527,(R Z7771 u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3867,Z159,Z159⟩,⟨(R Z1116 u21 21),Z5299,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2018,(R Z6526 u89 89),Z2018,Z2018⟩,⟨(R u50 Z2961 50),Z7151,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z321,Z4871,Z321,Z321⟩,⟨(R Z1356 u89 89),Z5681,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u11 Z2202 11),Z6727,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3139,Z7291,Z3139,Z3139⟩⟩,⟨⟨(R u11 Z522 11),Z5019,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1560 96),Z5872,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u77 77),(R (R Z6870 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3333,(R Z7613 u118 118),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5194,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1810,(R Z6152 u118 118),Z1810,Z1810⟩,⟨(R u113 Z2515 113),(R Z7011 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z7789 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3883,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1180,Z5417,Z1180,Z1180⟩,⟨(R u48 Z2050 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2998 u114 114),Z7171,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z359,Z4913,Z359,Z359⟩,⟨(R Z1411 u75 75),Z5726,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2239 u75 75),Z6750,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3165,(R Z7519 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z617,Z5064,Z617,Z617⟩,⟨(R u96 Z1602 96),Z6002,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,(R Z7701 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5223,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1869 u116 116),Z6202,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7030 u118 118),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3665,Z7812,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3760,(R (R (R Z7833 u52 52) u116 116) u118 118),(R u1 Z43 1)⟩,⟨(R Z1015 u52 52),Z5256,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1946 u34 34),(R Z6406 u89 89),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2823,Z7088,Z2823,Z2823⟩⟩,⟨⟨Z263,Z4772,Z263,Z263⟩,⟨(R u96 Z1238 96),Z5541,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2122,(R (R Z6662 u52 52) u116 116),Z2122,Z2122⟩,⟨Z3047,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3047,Z3047⟩⟩,⟨⟨Z473,Z4940,Z473,Z473⟩,⟨(R u96 Z1458 96),Z5809,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z6804,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3253,Z7549,Z3253,Z3253⟩⟩,⟨⟨Z697,Z5126,Z697,Z697⟩,⟨(R u96 Z1650 96),Z6074,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6952,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3454,(R (R (R Z7722 u52 52) u89 89) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3852,Z7850,(R u65 Z127 65)⟩,⟨(R u85 Z1076 85),Z5272,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1996,(R Z6498 u89 89),Z1996,Z1996⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7125 u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4825,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1327,Z5597,Z1327,Z1327⟩,⟨Z2169,Z6704,Z2169,Z2169⟩,⟨(R Z3104 u116 116),Z7274,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z497,Z4992,Z497,Z497⟩,⟨(R u32 Z1532 32),Z5852,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,(R Z6851 u118 118),Z2326,Z2326⟩,⟨Z3318,Z7566,Z3318,Z3318⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5167,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1783,Z6118,Z1783,Z1783⟩,⟨(R u112 Z2477 112),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R Z7777 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z164,Z3871,Z164,Z164⟩,⟨(R u85 Z1126 85),Z5304,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2022,Z6576,Z2022,Z2022⟩,⟨Z2965,Z7155,Z2965,Z2965⟩⟩,⟨⟨Z332,Z4889,Z332,Z332⟩,⟨Z1360,Z5694,Z1360,Z1360⟩,⟨(R u11 Z2208 11),Z6731,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3145,Z7494,Z3145,Z3145⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z5042,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u32 Z1574 32),Z5951,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R Z6875 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R (R Z7620 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u50 Z899 50),Z5198,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1814 u97 97),Z6160,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7017 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3619,(R Z7798 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4734,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1188 85),Z5459,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2065 112),Z6614,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,Z7207,Z3009,Z3009⟩⟩,⟨⟨Z379,Z4922,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5733,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z6756,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3184,Z7532,Z3184,Z3184⟩⟩,⟨⟨(R u13 Z626 13),Z5068,(R u13 Z626 13),(R u13 Z626 13)⟩,⟨(R u96 Z1606 96),(R Z6012 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6903,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,(R (R (R Z7706 u52 52) u89 89) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z969,Z5230,Z969,Z969⟩,⟨(R Z1893 u33 33),(R (R Z6210 u52 52) u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u50 Z2747 50),Z7034,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3672,Z7816,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3699,(R (R Z7821 u52 52) u116 116),(R u1 Z8 1)⟩,⟨Z980,Z5237,Z980,Z980⟩,⟨Z1900,Z6222,Z1900,Z1900⟩,⟨Z2754,Z7044,Z2754,Z2754⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z4745,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1193,Z5505,Z1193,Z1193⟩,⟨(R u112 Z2074 112),Z6628,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,Z7213,Z3031,Z3031⟩⟩,⟨⟨Z392,Z4927,Z392,Z392⟩,⟨(R u32 Z1431 32),Z5744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6762,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),Z7537,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u13 Z638 13),Z5080,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1629 32),Z6032,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6910,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R Z7711 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R (R Z7838 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1027,Z5261,Z1027,Z1027⟩,⟨(R u98 Z1957 98),Z6422,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2833,Z7094,Z2833,Z2833⟩⟩,⟨⟨Z270,Z4778,Z270,Z270⟩,⟨Z1255,Z5561,Z1255,Z1255⟩,⟨(R Z2134 u97 97),(R (R Z6670 u52 52) u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3052,Z7258,Z3052,Z3052⟩⟩,⟨⟨Z478,Z4967,Z478,Z478⟩,⟨(R u13 Z1485 13),Z5824,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u13 Z2302 13),(R (R Z6812 u52 52) u116 116),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3262,(R (R Z7554 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R Z720 u77 77),Z5137,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1655 96),(R Z6084 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),Z6957,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3501,(R Z7727 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z152,Z3859,Z152,Z152⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5280,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2009,(R Z6508 u89 89),Z2009,Z2009⟩,⟨(R u113 Z2933 113),(R Z7140 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z309,Z4846,Z309,Z309⟩,⟨Z1348,Z5658,Z1348,Z1348⟩,⟨(R u98 Z2177 98),Z6717,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3121,(R (R Z7280 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z507 u66 66),Z4999,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1547 96),Z5864,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,Z6860,Z2335,Z2335⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5183,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6136,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6991 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,(R (R (R Z7782 u52 52) u116 116) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z185,Z3876,Z185,Z185⟩,⟨(R Z1147 u118 118),Z5353,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2027,Z6586,Z2027,Z2027⟩,⟨Z2985,(R (R Z7160 u52 52) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z348,Z4901,Z348,Z348⟩,⟨(R u11 Z1380 11),Z5702,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2226,Z6740,Z2226,Z2226⟩,⟨Z3153,Z7499,Z3153,Z3153⟩⟩,⟨⟨(R u11 Z573 11),Z5057,(R u11 Z573 11),(R u11 Z573 11)⟩,⟨(R u32 Z1579 32),Z5962,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),Z6882,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3376,Z7628,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5203,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6178,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2616 113),(R (R Z7023 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3649,(R (R (R Z7803 u52 52) u116 116) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R Z7825 u118 118),(R u65 Z28 65)⟩,⟨(R Z985 u81 81),Z5248,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1918 u97 97),(R Z6358 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2797,(R Z7048 u118 118),Z2797,Z2797⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4750,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1218 32),Z5516,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6640,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3037,(R (R Z7221 u52 52) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z404,Z4931,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5752,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z6797,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R Z7541 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z5101,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6914,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3441,(R Z7715 u89 89),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3824,(R (R Z7842 u52 52) u116 116),(R u11 (R u1 Z102 1) 11)⟩,⟨(R Z1038 u116 116),Z5265,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1974 u118 118),(R Z6430 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2837,Z7103,Z2837,Z2837⟩⟩,⟨⟨Z283,Z4808,Z283,Z283⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5582,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u34 34),(R Z6684 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3078 u52 52),Z7265,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z484 u9 9),Z4973,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5828,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u13 Z2308 13),Z6817,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7559 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z5143,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨(R u98 Z1749 98),Z6094,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2467 48),(R (R Z6965 u52 52) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3510,(R Z7732 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5291,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2015,(R (R Z6516 u89 89) u118 118),Z2015,Z2015⟩,⟨Z2958,Z7148,Z2958,Z2958⟩⟩,⟨⟨Z316,Z4860,Z316,Z316⟩,⟨Z1353,Z5666,Z1353,Z1353⟩,⟨Z2185,Z6723,Z2185,Z2185⟩,⟨Z3133,Z7287,Z3133,Z3133⟩⟩,⟨⟨(R u11 Z517 11),Z5013,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u96 Z1557 96),Z5869,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u77 77),Z6866,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3327,(R (R Z7606 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5189,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,(R (R Z6146 u52 52) u116 116),Z1799,Z1799⟩,⟨(R u112 Z2487 112),Z7006,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3589,(R (R Z7786 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3880,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1175 85),Z5365,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2041 48),Z6600,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u114 114),Z7167,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z352,Z4909,Z352,Z352⟩,⟨(R Z1408 u89 89),Z5707,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨Z3157,(R Z7515 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R Z613 u75 75),Z5061,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1599 96),(R Z5988 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6888,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R Z7698 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z941,Z5212,Z941,Z941⟩,⟨Z1853,(R Z6190 u89 89),Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7027 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3660,(R (R Z7807 u52 52) u116 116),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,Z7830,(R u1 Z38 1)⟩,⟨Z990,Z5253,Z990,Z990⟩,⟨(R Z1923 u97 97),(R Z6384 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2818,(R Z7084 u89 89),Z2818,Z2818⟩⟩,⟨⟨Z260,Z4760,Z260,Z260⟩,⟨(R u96 Z1232 96),Z5531,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,(R (R (R Z6656 u52 52) u116 116) u118 118),Z2113,Z2113⟩,⟨Z3044,Z7226,Z3044,Z3044⟩⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨(R u96 Z1452 96),Z5792,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z6801 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3249,Z7545,Z3249,Z3249⟩⟩,⟨⟨(R u13 Z677 13),Z5116,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1647 96),(R Z6060 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z6948 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3447,(R (R (R Z7719 u52 52) u89 89) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7846 u118 118),(R u65 Z117 65)⟩,⟨(R u85 Z1070 85),Z5269,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨(R Z2865 u52 52),(R Z7121 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z295 u66 66),Z4818,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1315,Z5592,Z1315,Z1315⟩,⟨(R u98 Z2164 98),Z6694,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3100 u116 116),Z7269,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z491,Z4983,Z491,Z491⟩,⟨(R u32 Z1523 32),Z5835,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u13 Z2313 13),(R Z6836 u89 89),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7563,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u11 Z743 11),Z5147,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6104,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6983 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,Z7774,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z1121,Z5301,Z1121,Z1121⟩,⟨Z2019,Z6570,Z2019,Z2019⟩,⟨Z2962,(R (R Z7152 u52 52) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z322,Z4878,Z322,Z322⟩,⟨(R Z1357 u89 89),Z5684,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2203,Z6728,Z2203,Z2203⟩,⟨Z3141,(R Z7490 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u11 Z529 11),Z5030,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u96 Z1561 96),Z5883,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,(R (R Z6871 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3335,Z7614,Z3335,Z3335⟩⟩,⟨⟨Z883,Z5195,Z883,Z883⟩,⟨Z1811,Z6154,Z1811,Z1811⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7012,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3616,(R Z7790 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u85 Z1185 85),Z5427,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2058 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z7202,Z2999,Z2999⟩⟩,⟨⟨Z360,Z4915,Z360,Z360⟩,⟨(R (R Z1412 u75 75) u89 89),Z5727,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),Z6751,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3179,(R Z7520 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u13 Z620 13),Z5065,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1603 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z6896 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,(R Z7702 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5225,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1871,Z6204,Z1871,Z1871⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7031,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,⟨Z3666,Z7813,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3761,(R (R (R Z7834 u52 52) u116 116) u118 118),Z88⟩,⟨Z1016,Z5257,Z1016,Z1016⟩,⟨(R Z1950 u34 34),Z6414,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2827,(R (R Z7089 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨Z265,Z4773,Z265,Z265⟩,⟨(R u96 Z1241 96),Z5543,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2128,(R (R Z6664 u52 52) u116 116),Z2128,Z2128⟩,⟨Z3048,(R (R Z7243 u89 89) u118 118),Z3048,Z3048⟩⟩,⟨⟨Z474,Z4942,Z474,Z474⟩,⟨Z1466,Z5813,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6805,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3255,Z7550,Z3255,Z3255⟩⟩,⟨⟨Z714,Z5127,Z714,Z714⟩,⟨(R u96 Z1651 96),Z6076,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R (R Z6953 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3455,(R (R Z7723 u89 89) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7851,(R u65 Z130 65)⟩,⟨(R u85 Z1077 85),Z5274,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1999,(R Z6500 u89 89),Z1999,Z1999⟩,⟨(R u113 Z2921 113),(R Z7126 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,Z4830,Z300,Z300⟩,⟨Z1328,Z5603,Z1328,Z1328⟩,⟨(R u98 Z2170 98),Z6706,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3105,Z7275,Z3105,Z3105⟩⟩,⟨⟨Z498,Z4994,Z498,Z498⟩,⟨(R u32 Z1533 32),Z5855,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z6856,Z2327,Z2327⟩,⟨Z3319,(R Z7579 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5173,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6120,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3536,Z7778,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z165,Z3872,Z165,Z165⟩,⟨(R u85 Z1127 85),Z5305,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2023,(R (R Z6578 u52 52) u116 116),Z2023,Z2023⟩,⟨(R u50 Z2966 50),Z7156,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z333,Z4895,Z333,Z333⟩,⟨(R u11 Z1374 11),Z5697,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u11 Z2209 11),Z6734,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3147,(R (R Z7495 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z5043,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u32 Z1575 32),Z5954,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6878,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R Z7621 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u50 Z903 50),Z5199,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1815 u97 97),Z6162,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2612 113),Z7018,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,Z7799,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4737,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u85 Z1189 85),Z5473,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2067 112),Z6616,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z7208,Z3018,Z3018⟩⟩,⟨⟨Z380,Z4923,Z380,Z380⟩,⟨(R u32 Z1420 32),Z5738,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z6757,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3190,(R (R Z7533 u52 52) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u13 Z628 13),Z5069,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1607 96),Z6014,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,Z6904,Z2401,Z2401⟩,⟨Z3424,(R (R Z7707 u89 89) u118 118),Z3424,Z3424⟩⟩,⟨⟨Z970,Z5231,Z970,Z970⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6212 u52 52) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2748,Z7035,Z2748,Z2748⟩,⟨Z3675,Z7817,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3701,(R (R Z7822 u52 52) u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z981,Z5241,Z981,Z981⟩,⟨Z1905,Z6226,Z1905,Z1905⟩,⟨Z2787,Z7045,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4746,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,Z5506,Z1199,Z1199⟩,⟨Z2083,(R (R Z6630 u52 52) u116 116),Z2083,Z2083⟩,⟨Z3032,Z7214,Z3032,Z3032⟩⟩,⟨⟨Z400,Z4928,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z6763,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z7538,Z3211,Z3211⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z5083,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1631 32),Z6034,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),(R (R Z6911 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R (R (R Z7712 u52 52) u89 89) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3821,(R (R Z7839 u52 52) u116 116),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1029,Z5262,Z1029,Z1029⟩,⟨Z1959,Z6424,Z1959,Z1959⟩,⟨Z2834,Z7098,Z2834,Z2834⟩⟩,⟨⟨Z272,Z4779,Z272,Z272⟩,⟨(R (R Z1275 u9 9) u17 17),Z5563,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2135 u97 97),(R (R Z6672 u52 52) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3074 u52 52),(R (R Z7259 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z479,Z4968,Z479,Z479⟩,⟨(R Z1488 u21 21),Z5825,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u13 Z2304 13),(R Z6813 u118 118),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3264,(R (R Z7555 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z721 u77 77),Z5140,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1656 96),Z6088,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),Z6958,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R Z7729 u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z153,Z3860,Z153,Z153⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5286,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z2010,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2010,Z2010⟩,⟨(R u113 Z2936 113),Z7145,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z310,Z4848,Z310,Z310⟩,⟨Z1349,Z5659,Z1349,Z1349⟩,⟨(R u98 Z2179 98),Z6718,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7281 u52 52) u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z509 u66 66),Z5001,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1548 96),Z5865,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z6863 u52 52) u116 116),Z2338,Z2338⟩,⟨Z3324,(R (R Z7599 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5184,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z6138,Z1796,Z1796⟩,⟨(R u112 Z2483 112),Z7002,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,(R (R Z7783 u52 52) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z186,Z3877,Z186,Z186⟩,⟨Z1148,Z5355,Z1148,Z1148⟩,⟨Z2028,Z6588,Z2028,Z2028⟩,⟨Z2988,(R (R Z7161 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z349,Z4903,Z349,Z349⟩,⟨Z1395,Z5703,Z1395,Z1395⟩,⟨Z2227,Z6741,Z2227,Z2227⟩,⟨Z3154,Z7500,Z3154,Z3154⟩⟩,⟨⟨Z591,Z5058,Z591,Z591⟩,⟨(R u32 Z1580 32),Z5974,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6883,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,Z7629,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5205,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1845 98),Z6179,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2617 113),(R (R Z7024 u52 52) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3651,(R (R Z7804 u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3708,Z7827,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z986 u81 81),Z5249,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1919 u97 97),Z6366,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2807,Z7050,Z2807,Z2807⟩⟩,⟨⟨Z247,Z4751,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5524,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6644,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7223,Z3041,Z3041⟩⟩,⟨⟨Z405,Z4932,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5785,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z6798,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3235,Z7542,Z3235,Z3235⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z5102,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1644 96),Z6048,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6915,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3443,(R Z7716 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3827,(R Z7843 u118 118),(R u11 (R u1 Z103 1) 11)⟩,⟨(R Z1039 u116 116),Z5266,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1977,(R Z6432 u118 118),Z1977,Z1977⟩,⟨Z2838,Z7105,Z2838,Z2838⟩⟩,⟨⟨Z289,Z4814,Z289,Z289⟩,⟨Z1307,Z5583,Z1307,Z1307⟩,⟨Z2159,(R Z6686 u118 118),Z2159,Z2159⟩,⟨Z3081,(R (R Z7266 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨Z486,Z4974,Z486,Z486⟩,⟨(R u32 Z1520 32),Z5830,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2310 13),(R Z6832 u89 89),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7560 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z5144,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6096,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),Z6967,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,Z7769,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z157,Z3864,Z157,Z157⟩,⟨Z1095,Z5293,Z1095,Z1095⟩,⟨Z2016,(R Z6520 u89 89),Z2016,Z2016⟩,⟨Z2959,Z7149,Z2959,Z2959⟩⟩,⟨⟨Z318,Z4865,Z318,Z318⟩,⟨(R Z1354 u89 89),Z5671,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨Z3134,Z7288,Z3134,Z3134⟩⟩,⟨⟨(R u11 Z518 11),Z5015,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1558 96),Z5870,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u77 77),Z6867,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3328,Z7608,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5192,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,(R (R Z6148 u52 52) u116 116),Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z7008,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7787 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3881,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1177 85),Z5368,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2044 48),Z6602,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u114 114),Z7169,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z353,Z4910,Z353,Z353⟩,⟨(R (R Z1409 u75 75) u89 89),Z5712,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2237 u75 75),Z6746,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3158,(R (R (R Z7516 u52 52) u89 89) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z614 u75 75),Z5062,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1600 96),Z5994,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z6890 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R (R (R Z7699 u52 52) u89 89) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z944,Z5216,Z944,Z944⟩,⟨(R u98 Z1857 98),(R Z6192 u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7028 u118 118),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3661,(R Z7809 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3758,Z7831,(R u1 Z40 1)⟩,⟨Z992,Z5254,Z992,Z992⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,⟨Z2821,Z7086,Z2821,Z2821⟩⟩,⟨⟨Z261,Z4763,Z261,Z261⟩,⟨(R u96 Z1235 96),Z5537,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2115,(R (R Z6658 u52 52) u116 116),Z2115,Z2115⟩,⟨Z3045,(R Z7239 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z471,Z4936,Z471,Z471⟩,⟨(R u96 Z1456 96),Z5794,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),Z6802,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3250,(R (R Z7546 u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨(R u13 Z679 13),Z5122,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1648 96),Z6066,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6950,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3449,(R (R (R Z7720 u52 52) u89 89) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R Z7848 u118 118),(R u65 Z118 65)⟩,⟨(R u85 Z1071 85),Z5270,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1991,Z6444,Z1991,Z1991⟩,⟨(R Z2866 u52 52),(R (R (R Z7122 u52 52) u89 89) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z296 u66 66),Z4821,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1316,Z5594,Z1316,Z1316⟩,⟨Z2165,Z6696,Z2165,Z2165⟩,⟨Z3101,Z7270,Z3101,Z3101⟩⟩,⟨⟨Z492,Z4985,Z492,Z492⟩,⟨(R u32 Z1530 32),Z5836,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2314 13),Z6848,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7564,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z770,Z5157,Z770,Z770⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z6984 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3530,Z7775,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z161,Z3869,Z161,Z161⟩,⟨(R u85 Z1122 85),Z5302,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2020,Z6572,Z2020,Z2020⟩,⟨(R u50 Z2963 50),(R Z7153 u118 118),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z323,Z4879,Z323,Z323⟩,⟨(R Z1358 u89 89),Z5692,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u11 Z2204 11),Z6729,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3143,Z7492,Z3143,Z3143⟩⟩,⟨⟨(R u11 Z531 11),Z5031,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1572,Z5887,Z1572,Z1572⟩,⟨(R u48 Z2349 48),(R (R Z6872 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R (R (R Z7618 u52 52) u116 116) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z897,Z5196,Z897,Z897⟩,⟨(R Z1812 u97 97),Z6156,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7015,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3617,Z7796,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1186 85),Z5429,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2061 112),(R Z6610 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,(R Z7204 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z377,Z4916,Z377,Z377⟩,⟨Z1413,Z5730,Z1413,Z1413⟩,⟨(R Z2241 u75 75),(R Z6753 u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3181,(R Z7521 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u13 Z621 13),Z5066,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1604 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z6898,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R Z7704 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z967,Z5227,Z967,Z967⟩,⟨Z1886,Z6206,Z1886,Z1886⟩,⟨(R u50 Z2745 50),Z7032,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3668,Z7814,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3762,(R (R (R Z7835 u52 52) u116 116) u118 118),(R u1 Z89 1)⟩,⟨Z1017,Z5258,Z1017,Z1017⟩,⟨(R u98 Z1951 98),Z6416,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2828,Z7091,Z2828,Z2828⟩⟩,⟨⟨Z267,Z4774,Z267,Z267⟩,⟨(R u96 Z1242 96),Z5548,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2130 u97 97),(R (R Z6666 u52 52) u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3049,(R Z7244 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z475,Z4944,Z475,Z475⟩,⟨(R u13 Z1472 13),Z5814,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2286 112),(R Z6807 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3259,Z7551,Z3259,Z3259⟩⟩,⟨⟨Z715,Z5132,Z715,Z715⟩,⟨(R u96 Z1652 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6954 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3456,(R (R Z7724 u89 89) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3855,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1078 85),Z5275,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z2004,(R Z6502 u89 89),Z2004,Z2004⟩,⟨(R u113 Z2924 113),Z7137,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z303,Z4833,Z303,Z303⟩,⟨Z1330,Z5641,Z1330,Z1330⟩,⟨(R u98 Z2171 98),Z6710,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3108,Z7276,Z3108,Z3108⟩⟩,⟨⟨Z501,Z4996,Z501,Z501⟩,⟨(R u32 Z1534 32),Z5856,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R (R Z6857 u52 52) u116 116),Z2329,Z2329⟩,⟨Z3320,(R Z7580 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z774 u77 77),Z5178,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1787 u33 33),(R Z6126 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2479 112),(R Z6988 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,Z7779,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u85 Z1129 85),Z5306,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2024,(R (R Z6580 u52 52) u116 116),Z2024,Z2024⟩,⟨Z2978,Z7157,Z2978,Z2978⟩⟩,⟨⟨Z336,Z4896,Z336,Z336⟩,⟨Z1375,Z5699,Z1375,Z1375⟩,⟨Z2217,Z6735,Z2217,Z2217⟩,⟨Z3150,(R Z7496 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z5046,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u32 Z1576 32),Z5956,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z6879,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,(R (R Z7622 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z904 u17 17),Z5200,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1817 u97 97),Z6164,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2613 113),Z7019,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,Z7800,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4739,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1190 85),Z5476,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2070 112),Z6618,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7209 u52 52) u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z382,Z4924,Z382,Z382⟩,⟨(R u32 Z1425 32),Z5741,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R (R Z6758 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),(R Z7534 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u13 Z632 13),Z5070,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u96 Z1608 96),Z6016,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),(R Z6906 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,(R Z7708 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z971,Z5234,Z971,Z971⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6214 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2749,Z7039,Z2749,Z2749⟩,⟨Z3677,(R (R (R Z7818 u52 52) u116 116) u118 118),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35622 ok35622)
