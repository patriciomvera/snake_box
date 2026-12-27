import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s34501 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3506479) (lf 945863682075279428) (lf 2113540)) (node (lf 89464347826477860678565896) (lf 8855148809891132719132) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 40136939708425) (lf 88520619147284) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 7305649324896429572116) (lf 1925351) (lf 1925351))) (node (node (lf 918820095555354756) (lf 3424633) (lf 129750560309356) (lf 918820095555354756)) (node (lf 96218744414351) (lf 8043555122140730982430) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 93469293854762) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 8707610882799672016918) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488007) (lf 6420223621556246741008) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 7822257249148155150376) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1044919782924828680) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1044919783730774042) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882882575) (lf 6641611576436974796824) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325151) (lf 9150539933640156676168) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 8781316789903305113614) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 765703204037279782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1351813) (lf 3227973) (lf 909835984567877702) (lf 1351813)) (node (lf 163830319906859) (lf 6862963500321660567580) (lf 163830319906859) (lf 163830319906859)) (node (lf 1044953874296258756) (lf 1157532866709061658) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 747678910191550484) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288670225) (lf 7527109338470707314718) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 945866983227408458) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 8781541974282720559126) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972865490711134356) (lf 7600959357463881646096) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11585104751533025091610) (lf 7896107278036934131756) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 999917878962176198) (lf 91267652698120) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727731871803) (lf 747687706016137252) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 7822230218754297856024) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 108862456250376) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 7231871352502177021966) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 8781713119864653971494) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852209157) (lf 3391821) (lf 1044946172009840714) (lf 40133852209157)) (node (lf 11068316686594672508964) (lf 8855274910680699322396) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8043708269824413548682) (lf 882795695575695396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052579048063144) (lf 891794098267668500) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 936845490254913678) (lf 900827138461597726) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1523894) (lf 8043699237328807100446) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 130852689199214) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 1071939182874443798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120407060603019) (lf 6420178589958019465240) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107757) (lf 8043708253324154880046) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 107760058925064) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 882795694703280164) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1026915284316102788) (lf 7600959361861928157208) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857246212) (lf 1157532865903755278) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587351) (lf 8560199055398266290190) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 882798993372381226) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 115456909148242) (lf 13624270987)) (node (lf 26941189316623) (lf 6346436652957855711262) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980293) (lf 891803996489564198) (lf 13758980293) (lf 13758980293)) (node (lf 68726792233005) (lf 81371780251668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733705035423876) (lf 9371630615761105649680) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65425170161687) (lf 9150368779262130241576) (lf 65425170161687) (lf 65425170161687)) (node (lf 46734814781461) (lf 1044916484389896200) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007733) (lf 7305676349792728727578) (lf 1007733) (lf 1007733))) (node (node (lf 10537361557) (lf 6641584554839210524696) (lf 10537361557) (lf 10537361557)) (node (lf 8523341883) (lf 7822320309438543102010) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 1071984262045827080) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 945846089889234980) (lf 2105597) (lf 2105597))) (node (node (lf 127005338427527) (lf 8043744270026546003992) (lf 127005338427527) (lf 127005338427527)) (node (lf 118211393167559) (lf 747686058761961492) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 7231799298206673846292) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 1044928580226449450) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1044942873609175108) (lf 1138823)) (node (lf 128104984289447) (lf 6346436651858344083484) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 882794047717539862) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 8781388850795878055956) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453732484) (lf 3187075) (lf 130850071953518) (lf 918828892453732484)) (node (lf 131403384971407) (lf 7600842271570151194654) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 945863684692525124) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298226494919463764140) (lf 747680009703178262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963857191877664902) (lf 7600815242275805528080) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622761) (lf 7600959370658021179432) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 882795691481792520) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 1062934182374506522) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87421577519247) (lf 7527055291976643887128) (lf 87421577519247) (lf 87421577519247)) (node (lf 516145) (lf 88520216551438) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 6124994650483552600078) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 8560172046994641551398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 1044943973389238342) (lf 13221798021)) (node (lf 102815948431499) (lf 6862972507520915324956) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033081294923) (lf 1044923634571608090) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 8707628896098669903892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174406) (lf 878294296514854936) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 111061479899210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 909809595886157846) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 7896134284241535614992) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9371765740242601426990) (lf 12819325083) (lf 12819325083)) (node (lf 999917328870719638) (lf 1062942977795899400) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7453250307880231714852) (lf 8255135803) (lf 8255135803))) (node (node (lf 29140078370853) (lf 7527091320773662916632) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 129753177489416) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 747675611656667150) (lf 8523604059) (lf 8523604059)) (node (lf 3227927) (lf 1071947978564812838) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 1062960570519355466) (lf 40134926016521)) (node (lf 11879686315) (lf 7896107269240841109532) (lf 11879686315) (lf 11879686315)) (node (lf 1679437) (lf 909817293339967524) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 8781596016378737475604) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46731190542357) (lf 927851487487967304) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 9298086841542593069086) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 17247977590) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 7231862351899992031258) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 837756402579759242) (lf 7379409281792660979736) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685107357) (lf 9371873826633658515502) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1071965570347876360) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 7748524313849688014884) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30239724216359) (lf 9150485864056349065240) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 1044923633766301710) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 1044913186661007374) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 891806192492920874) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11611119755) (lf 3244399) (lf 1062977063327989864) (lf 11611119755)) (node (lf 61026049810447) (lf 6862945487022662680606) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432133) (lf 1071947981584711718) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873101) (lf 8781343815899115896854) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087519248516) (lf 6862891436130552741904) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292327) (lf 7600869298665473605672) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726246480931749908) (lf 81371779465224) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007699) (lf 765696607235948570) (lf 1007699) (lf 1007699))) (node (node (lf 12684861589) (lf 7527028270378879615000) (lf 12684861589) (lf 12684861589)) (node (lf 4228243487) (lf 9298059835337991585850) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1071986461069115400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 8781713118765142343716) (lf 3187075) (lf 3187075))) (node (node (lf 1035923583082487942) (lf 6198817663272125448220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118210990497927) (lf 882794047583322132) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 6272586620770541846548) (lf 1810649) (lf 1810649)) (node (lf 3195179) (lf 1071950177990721578) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1071964471239229508) (lf 1089541)) (node (lf 1044931881915957412) (lf 6862945485923151052828) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119310502125765) (lf 1071945232067444758) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 6272640663966070390804) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 9371729702649489375262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 909835987185123398) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574767) (lf 765694408212693014) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1253401) (lf 7379481334988652527632) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9150485872852442087464) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 90167738400776) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 1071941381897699354) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843104910) (lf 8043564126041450856472) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 88520215609352) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 8781343811501069385742) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 882796794349125670) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 1062958371898753094) (lf 11208417415)) (node (lf 1053944579064430763) (lf 6863008536317934354460) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 181425459019851) (lf 141297579884570) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789388489) (lf 7453367392674450538516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686381) (lf 9371783745845017919518) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 115459526393938) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 1044917584707518486) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738740763) (lf 6420169582758764707864) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 7600959373956556062766) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 93466675986440) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 765702104525652004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447600132) (lf 8043600154838469885976) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1630403) (lf 10805526536) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 765690010166181902) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 91267653337126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 1071967770176766026) (lf 9740205152083120300036)) (node (lf 15906218155) (lf 8043699236229295472668) (lf 15906218155) (lf 15906218155)) (node (lf 12249052440094493458500) (lf 1071946882073083940) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 1044916485330108436) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645284720644) (lf 6198790635077291409424) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058197) (lf 8855419026968287068190) (lf 12685058197) (lf 12685058197)) (node (lf 120410953392339) (lf 1071934784021839880) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074417) (lf 8781388854094412939290) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 981886983952621706) (lf 7895918115857467949080) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091061) (lf 8043681235024925491252) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 1044946171204288520) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708313116862) (lf 8781559996377811468324) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 161631833538599) (lf 7822347312344609701912) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412634141899923931268) (lf 88520216461326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056863) (lf 1062927585304739854) (lf 1056863) (lf 1056863)) (node (lf 3260709) (lf 909820591002435626) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11611021445) (lf 3375473) (lf 1071984262851182696) (lf 11611021445)) (node (lf 91277957943850287122137102) (lf 7822176178857304195102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 882798996258062378) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 7231862349700968775702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447000599) (lf 6198817656675055681552) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 9150395800859894513704) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 882787994900283400) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305913909) (lf 882790197145141274) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 8043537104443686584344) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8043708259921224646714) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 130849669234696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 1071946879455838244) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 6715326497336932417564) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 1157536164841340948) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105561) (lf 7748326146669990330388) (lf 2105561) (lf 2105561)) (node (lf 3326251) (lf 7748524331441874059332) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 2483200005) (lf 3522881) (lf 107760327753796) (lf 2483200005)) (node (lf 1400875) (lf 8043537106642709839900) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 738678859909857306) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 8560036929110215540756) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014783430656015) (lf 3359103) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 6863008537417445982238) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1071965573770756166) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 8781532967083465801750) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84628054252200188107210772) (lf 8855220860888101011472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638576050203) (lf 9372062974519473537064) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 882796790993436680) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058409375531192) (lf 6272640672762163413028) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270365) (lf 9371729699350954491928) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 90170758299656) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 8560027918612425900046) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 8560235097389424853030) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271621) (lf 3244363) (lf 108859570946118) (lf 13745036271621)) (node (lf 1417261) (lf 7379535384781250838556) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 747687708901818404) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803241) (lf 882786898744475668) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389090458612408328) (lf 878304192388087836) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12550856885) (lf 7896107270340352737310) (lf 12550856885) (lf 12550856885)) (node (lf 14027448521) (lf 127554154315880) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762365821102) (lf 1062931983351250966) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421711769739) (lf 7895909108658213191704) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094074925) (lf 8855337970971087274030) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 1044942872669356040) (lf 8120901657) (lf 8120901657)) (node (lf 140754468831420) (lf 7748515306650433257508) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 125906229469349) (lf 7379535382582227583000) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 738678859104550926) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 882783600075374606) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 7748515309948968140842) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1400971) (lf 3473761) (lf 8707908153360427843666) (lf 1400971)) (node (lf 15906218149) (lf 8855419025868775440412) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323595) (lf 141298251022372) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1062930884108058644) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 6641611585233067819048) (lf 1499191) (lf 1499191)) (node (lf 119860996235458) (lf 738671705165299720) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445818464107209818288) (lf 8781397861293667696666) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10478020867438799962132) (lf 9297870665461944008728) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 1044950569250865160) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 8560235096289913225252) (lf 1056893) (lf 1056893))) (node (node (lf 127005875314855) (lf 9150512885654113337368) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757857351) (lf 693635715132768276) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 78073245368334) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 8707809052178392956970) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13758603397) (lf 3506545) (lf 1071986461471785068) (lf 13758603397)) (node (lf 97318524477583) (lf 9297915704756752678942) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 945849391041364010) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057627309) (lf 738672810179985430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047979033067543) (lf 7600770206279531741200) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639541) (lf 7896026211044618059816) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573217476) (lf 765696601867108360) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511223) (lf 8781541976481743814682) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 9371702677753190219800) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 8188231688) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 7231889380094826070054) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 7600770212876601507868) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 1071945231933227028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445732885817342951584) (lf 693635714394570772) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457325) (lf 891820486546735172) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 8707908145663846449220) (lf 1106053)) (node (lf 97318121824421) (lf 9150296715071022415900) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 738678859641421846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 7453223277486374420500) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648376964) (lf 3449251) (lf 129750560325740) (lf 918828891648376964)) (node (lf 131403384971431) (lf 6862972508620426952734) (lf 131403384971431) (lf 131403384971431)) (node (lf 61029271330831) (lf 93469293887530) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298240007368016167084) (lf 8781397859094644441110) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782210711) (lf 6715371526736136437776) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 7896044225443127574568) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587159) (lf 1062934181702746120) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393833) (lf 1044919783864991770) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550798358) (lf 6715398552731947221016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9371806279240076607646) (lf 9150548940839411433544) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 666610817961197582) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 765703204305715238) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 3293509) (lf 8781695123058330501190) (lf 1613957)) (node (lf 163831125213227) (lf 7379472334386467536924) (lf 163831125213227) (lf 163831125213227)) (node (lf 1044953874766045382) (lf 891801247240732698) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 7231889370199221420052) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703057) (lf 7600896314765679738910) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1044946175029739594) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 891795197376643094) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7969822190145161576596) (lf 7822320286348798918672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107371) (lf 9150485875051465343020) (lf 12685107371) (lf 12685107371)) (node (lf 999917878962176150) (lf 882798990016725000) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523833435) (lf 747687706284572708) (lf 8523833435) (lf 8523833435))) (node (node (lf 1319065) (lf 7896017195049270280216) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 111061479538696) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 8707610878401625505806) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 1062940779310055462) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134925950981) (lf 3457357) (lf 1044946172144058442) (lf 40134925950981)) (node (lf 11068532865974057410602) (lf 9150422815860589019164) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8634004080183119200394) (lf 1157532867380150308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 909808496508747796) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 981891931754414110) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7896134291938117009438) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 130852689231982) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 82471291879446) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120409073885339) (lf 6641539518842936737816) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 8855364992568851546158) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 107760327360520) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 882795694837497892) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1026919682362613892) (lf 7822320290746845429784) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 891801246435426318) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 8560235084195285319694) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 882798993640816682) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476885643) (lf 3342697) (lf 115456909164626) (lf 11476885643)) (node (lf 25841409253391) (lf 6420223629252828135454) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629963) (lf 909818394999078950) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868428) (lf 81372048687124) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 954848893111279748) (lf 5829873768000938803216) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 65424633159703) (lf 9371729708147047514152) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1062930883167813640) (lf 64327135043605) (lf 64327135043605)) (node (lf 958547) (lf 8781415875692177211418) (lf 958547) (lf 958547))) (node (node (lf 103914386186389) (lf 6715371531134182948888) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309039) (lf 7896107285733515526202) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 127551134302216) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 1044925281288912932) (lf 2105593) (lf 2105593))) (node (node (lf 127005875298439) (lf 9150548914451132366872) (lf 127005875298439) (lf 127005875298439)) (node (lf 127007486189767) (lf 1157516373631746068) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 8781325800401094754324) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 1062942978333311018) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1044942873877610564) (lf 1597575)) (node (lf 128105521160359) (lf 6420223628153316507676) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 891801246972297238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 738671710534139924) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3219847) (lf 8188248180) (lf 1171471)) (node (lf 131404458746023) (lf 7895990176750040891422) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300559) (lf 107762944999492) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007367613317292) (lf 8781415873493153955862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419859607) (lf 7895963147455695224848) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622745) (lf 7822320299542938452008) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 945846087204503560) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 1062934182642941978) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7010483411371519295630) (lf 7600842268271616311320) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499769) (lf 88520619204628) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 8781325797102559870990) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 8707745999584586399782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 8781713137456840015942) (lf 10134610055)) (node (lf 129205167038635) (lf 7379481341585722294300) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486237360290627659) (lf 1062938033081122842) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361843598065704) (lf 765693308298412052) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600842271574514024582) (lf 878297595049787416) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686383) (lf 8855274911780210950174) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 111061479931978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 909809596020375574) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 32437673631771) (lf 8043708236831480463376) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550758555) (lf 7896044228741662457902) (lf 12550758555) (lf 12550758555)) (node (lf 1777753) (lf 1071950177184858120) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 7748398213060121411620) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10773132750418941878276) (lf 7600878297068635340824) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1450145) (lf 130852689133576) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 7231889366900686536718) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 1071947978699030566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 1062960570653573194) (lf 40134926082057)) (node (lf 11611234469) (lf 8043681221830785957916) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921925) (lf 1157536165915082788) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 945837293796212756) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 1080973874818842696) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622757) (lf 9371873817837565493278) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 666610811518697480) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 7305649328194964455450) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 981871590655615114) (lf 7526983234382605828120) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091067) (lf 8043618184630142189620) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 108859436351496) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 891802894092255268) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1324087980348211239) (lf 9298059816646293913624) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747289221) (lf 1062938032275816462) (lf 117111747289221) (lf 117111747289221)) (node (lf 778333) (lf 1044913186795225102) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 891806192627138602) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13758603403) (lf 3285391) (lf 1062977063596425320) (lf 13758603403)) (node (lf 34637770711055) (lf 7379454321087469649950) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906513101) (lf 91270270582822) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873069) (lf 693636813771980822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 7379400270195359711248) (lf 1237015) (lf 1237015)) (node (lf 12819292311) (lf 7822230227550390878248) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400518164) (lf 81372047900680) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 7305793443383040573466) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345237) (lf 7600815246673852039192) (lf 14832345237) (lf 14832345237)) (node (lf 8523341871) (lf 8043699252721969889338) (lf 8523341871) (lf 8523341871)) (node (lf 122610245001371) (lf 129750157590536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 1062939679798427684) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981128999046) (lf 6346391615862070296604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007083520135) (lf 1157532866306408468) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810641) (lf 7231817312605183361044) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 93466408157226) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 1071964471373447236) (lf 1409359877)) (node (lf 1044936279962468516) (lf 7379454319987958022172) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 88520753315862) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 7231871355800711905300) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3473789) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 6862999530218191224862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717255) (lf 945864784204152902) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856700463) (lf 7748515298953851863062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13745439023113) (lf 7600842263873569800208) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9298059825442386935848) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151174) (lf 90167872618504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200363224) (lf 84670315135002) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 8191210140627843072142) (lf 8855220865286147522584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 88520618311688) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 693632415725469710) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 882796794617561126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 1071965570750857286) (lf 13355901063)) (node (lf 1053937981860438154) (lf 7379517370382741323804) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410416455883) (lf 88521021767706) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789388457) (lf 8560172037099036901396) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035244966473436872712) (lf 927848735823216664) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11879653521) (lf 7527172388865490616350) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 115459526410322) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017742) (lf 1044917584841736214) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1270046982769180699) (lf 6862891440528599253016) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 7822320302841473335342) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 891820483057057800) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 765702104794087460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413531813) (lf 9150404799263056248856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 725160913396727822) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 7748515294555805351950) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 91267653353510) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205152083657170948) (lf 3375457) (lf 111058594201674) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 8043708243428550230044) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504266) (lf 90170758955044) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943787) (lf 1044916485598543892) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645553156100) (lf 6420151563962208682000) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12148056213) (lf 9150566932148176764958) (lf 12148056213) (lf 12148056213)) (node (lf 981902380739748034) (lf 78073110315016) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507057856721) (lf 738675009203240986) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286173) (lf 8043492068447412797464) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9150539922645040398388) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1062960569982205960) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153061708313116862) (lf 909817292467552292) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 100617059377319) (lf 7896134288639582126104) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 88520216494094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 1062927585573175310) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 909820591136653354) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13758505093) (lf 3408241) (lf 127551268618344) (lf 13758505093)) (node (lf 97318524510375) (lf 7895963155152276619294) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 891806195512819754) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 8560027923010472411158) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 6420178585559972954128) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9371756729744811786280) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 82471156891656) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329169461) (lf 882790197279359002) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044242358287) (lf 8855193843688383250456) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 130849803452424) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 90167873273892) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241189) (lf 6862900449926877265948) (lf 57727112241189) (lf 57727112241189)) (node (lf 7896134315035445444742) (lf 945844442366623764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777825) (lf 8559982885914686996500) (lf 1777825) (lf 1777825)) (node (lf 3375405) (lf 8781541999571487998020) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 4630683653) (lf 3547567) (lf 107760327770180) (lf 4630683653)) (node (lf 32438747504683) (lf 9150341751067296202780) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 1157515274522755098) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 8707610881700160389140) (lf 15638257831) (lf 15638257831))) (node (node (lf 1216014783430770703) (lf 3383707) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8781505959233624260750) (lf 7896026205547059920926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 108862456627270) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 882787998121885718) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84628054252200188107210760) (lf 7896026197850478526480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 7527109346167288709164) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976631495) (lf 1062940778772611080) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 7231871364596804927524) (lf 8523849851) (lf 8523849851))) (node (node (lf 270361) (lf 6715425574329711493144) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 91270269943816) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 8707601871202370748430) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 1044926380800540710) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 108859839381574) (lf 22541129293829)) (node (lf 26941055131685) (lf 7527109337371195686940) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 765702107411333156) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789159081) (lf 882786899012911124) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11879456911) (lf 900827138327379996) (lf 11879456911) (lf 11879456911)) (node (lf 12483739828) (lf 8043681222930297585694) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 127554154348648) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762097385646) (lf 1062931983619686422) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102815008792731) (lf 8043483061248158040088) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 9150485876150976970798) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 1062957271447273480) (lf 14564384981) (lf 14564384981)) (node (lf 140754468700348) (lf 8560172045895129923620) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 125906229502117) (lf 7600896311467144855576) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918762827780) (lf 747686058359308302) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587355) (lf 882783600209592334) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 8707746001783609655338) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1663115) (lf 3490145) (lf 1044950570056351826) (lf 1663115)) (node (lf 15906349229) (lf 9150566931048665137180) (lf 15906349229) (lf 15906349229)) (node (lf 14027432139) (lf 765703206922960934) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930637) (lf 1071938082960162836) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136316053) (lf 7600743184681767469072) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 7379481348182792060968) (lf 31339772698647) (lf 31339772698647)) (node (lf 119861130453186) (lf 747678904554258440) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445818464106941382832) (lf 747682208323780634) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10478164982626875818004) (lf 9371657641756916432920) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4228341815) (lf 7896107283534492270646) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 115456506216456) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 8781596025174830497828) (lf 1056889) (lf 1056889))) (node (node (lf 127004935774343) (lf 9298086838244058185752) (lf 127004935774343) (lf 127004935774343)) (node (lf 179225630408775) (lf 1157509776561881108) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056849) (lf 78073513803790) (lf 1056849) (lf 1056849)) (node (lf 3227943) (lf 945849388424118314) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13758734469) (lf 3539313) (lf 1071986461606002796) (lf 13758734469)) (node (lf 131403519221927) (lf 9371702681051725103134) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 1044928582843695146) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590605) (lf 738672810448420886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252047979033116695) (lf 7895918111459421437968) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825541145) (lf 8043600163634562908200) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 882790193923571720) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528440148023) (lf 891797396399898650) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 6420241640352802766872) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 8188248072) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 7453250308979743342630) (lf 3326211) (lf 3326211))) (node (node (lf 26940786647049) (lf 7822131141761518780444) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 88520619114516) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 6125057704176870785044) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 8781560013969997512772) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1138821) (lf 3424565) (lf 8781695121958818873412) (lf 1138821)) (node (lf 101716168335525) (lf 9297870667660967264284) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 747686058896179222) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 8560027921910960783380) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453732490) (lf 3506553) (lf 130849803501678) (lf 918828892453732490)) (node (lf 105015105904783) (lf 7379481342685233922078) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 891820489163980868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 747680009300525078) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145159) (lf 6862945479326081286160) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 8043618178033072422952) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 84670314397704) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393817) (lf 1044919784133427226) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550798350) (lf 6862972505321892069400) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516157) (lf 9372026963314640552008) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 666610818095415310) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 7453367402570055188518) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 1044943972986585158) (lf 11074183301)) (node (lf 163831125229611) (lf 8043555121041219354652) (lf 163831125229611) (lf 163831125229611)) (node (lf 1044953874766045380) (lf 909815645750247450) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642313) (lf 7305676346494193844244) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 900827137522073616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 7822257243650597011486) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 1071967772794011722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 891795197510860822) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972878685320454294) (lf 7896107262643771342864) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107355) (lf 7379508373079091216430) (lf 12685107355) (lf 12685107355)) (node (lf 972895731106496662) (lf 891806189405683720) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523833403) (lf 7231889378995314442276) (lf 8523833403) (lf 8523833403))) (node (node (lf 1319057) (lf 6863008534118911098904) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 115459526115336) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 8781397854696597929998) (lf 6376087639) (lf 6376087639)) (node (lf 3162391) (lf 1062940779444273190) (lf 3162391) (lf 3162391)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 1044946172412493898) (lf 22541666230281)) (node (lf 11068532865974057410596) (lf 9297996768450533867548) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8634058123378647646346) (lf 891802896977936420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150634525732254580904) (lf 909808496777183252) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 15944596496389) (lf 900827139535339566) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 8043708244528061857822) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 17247944820) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 82471560314902) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102815008776331) (lf 6715326495137909162008) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107381) (lf 9150512897748741242926) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 909835981346619400) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747998) (lf 882795695105933348) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1026919682631049348) (lf 8043681219631762702360) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 909815644944941070) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 8707908115977032499214) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 8560181056392919564330) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624369291) (lf 3178861) (lf 8781713156148537688168) (lf 13624369291)) (node (lf 61026049810471) (lf 6641584558137745408030) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738507) (lf 945847192018108454) (lf 14832738507) (lf 14832738507)) (node (lf 13429788193594314162220) (lf 81372048703508) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 954862087519273109) (lf 6198808649475800924176) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639143) (lf 6715425583125804515368) (lf 12416639143) (lf 12416639143)) (node (lf 102762089264516544363790356) (lf 1071938082556772360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007735) (lf 765696606833295386) (lf 1007735) (lf 1007735))) (node (node (lf 14832345243) (lf 6862945483724127797272) (lf 14832345243) (lf 14832345243)) (node (lf 4228309023) (lf 8043681238323460374586) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 127551268519944) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 1044925281423130660) (lf 2105585) (lf 2105585))) (node (node (lf 819750800968704134) (lf 9371909843336049639448) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113812943986823) (lf 765700457271476244) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 6051225691885624573972) (lf 2105567) (lf 2105567)) (node (lf 3506473) (lf 1062942978467528746) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1062957271984472132) (lf 1597579)) (node (lf 128104984289445) (lf 6641584557038233780252) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 909815645481811990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 738671710668357652) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 8043564129339985739806) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 107762945015876) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 765694407810039830) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198214) (lf 8043537100045640073232) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622837) (lf 7896107275837910876200) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 1062939679260966920) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 1071941381495046170) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 7822203197156533583896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499761) (lf 88521021857818) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 675618017215954958) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 8781532975879558823974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 1062958371496099910) (lf 11208351879)) (node (lf 129205167055019) (lf 8043564128240474112028) (lf 129205167055019) (lf 129205167055019)) (node (lf 181424653697099) (lf 1071945232335880218) (lf 181424653697099) (lf 181424653697099)) (node (lf 132506789404873) (lf 765693308432629780) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 878300893584719896) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 1044950573076250706) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 8707908120375079010326) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 50029859676187) (lf 5829873772398985314328) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844155546) (lf 8043618181331607306286) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973401685) (lf 93466273333256) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366109) (lf 8781415881189735350308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1315075283132653572) (lf 7822239225953552613400) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9445588753034933305504) (lf 10805477384) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 765690009763528718) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 1071947978967466022) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740061028098951421956) (lf 3359063) (lf 1062960570922008650) (lf 9740061028098951421956)) (node (lf 130303739125925) (lf 9150485866255372320796) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458688581) (lf 945846092506480676) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 8781695095570539806740) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 5756068777307456864272) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622741) (lf 8043735266125826129950) (lf 12416622741) (lf 12416622741)) (node (lf 50033618231379) (lf 738668406630367240) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107185) (lf 7453223280784909303834) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983952629915) (lf 7600770210677578252312) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058221) (lf 7822320306140008218676) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 108859570569224) (lf 16711884953) (lf 16711884953)) (node (lf 140754603065566) (lf 7748542328248197529636) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 161631296618535) (lf 9371846792941266337816) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412670172896167502018) (lf 1071945231530573838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778329) (lf 1044913187063660558) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 891806192895574058) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13758734475) (lf 3309935) (lf 1071984262448529512) (lf 13758734475)) (node (lf 61026049777679) (lf 7527028273677414498334) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 91270270599206) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639725) (lf 693636813906198550) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650343447) (lf 7600761199080276983824) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290327) (lf 7896017203845363302440) (lf 12282290327) (lf 12282290327)) (node (lf 119311307530437) (lf 738672804676943880) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 7748515301152875118618) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121508719730837) (lf 7822176175558769311768) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341855) (lf 8855355991966666555450) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 129750291808264) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 1062939679932645412) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531652230) (lf 6420178592157042720796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211393151111) (lf 891801246838079508) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810593) (lf 7305604288900155785236) (lf 1810593) (lf 1810593)) (node (lf 3260715) (lf 93466676592682) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 1071964471641882692) (lf 2483101701)) (node (lf 1044936280432255142) (lf 7600815248872875294748) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035271) (lf 88520753332246) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062977070777794724) (lf 7453232284685629177876) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1215997190170869775) (lf 3506557) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8781442908838841073806) (lf 7379508364282998194206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 1044943976006484038) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 8560172038198548529174) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759301641) (lf 7895990169053459496976) (lf 31337759301641) (lf 31337759301641)) (node (lf 9150418326558640242840) (lf 9371846801737359360040) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311441748167) (lf 90168141053960) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200232120) (lf 84670583570458) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1318945) (lf 9150368770466037219352) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 88520752545800) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 693632415859687438) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 909818391979180070) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 1071965570885075014) (lf 13356032135)) (node (lf 1053944578930204810) (lf 7896026204447548293148) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129206509478091) (lf 141297579900954) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108474212521) (lf 8781532965983954173972) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389090458612408334) (lf 963877532842246168) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16174686377) (lf 7600959365160463040542) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 115459526443090) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017710) (lf 1044917585110171670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1270064574955225115) (lf 7379400274593406222360) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124061) (lf 7896107279136445759534) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 909834881834975240) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 7305793448880598712356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905692598437) (lf 9297978751853001097240) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 725162012908371982) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 8560172033800502018062) (lf 8523603999) (lf 8523603999)) (node (lf 3195163) (lf 7305793452179133595690) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171595) (lf 3408225) (lf 111058862637130) (lf 1171595)) (node (lf 15906250925) (lf 8043735265026314502172) (lf 15906250925) (lf 15906250925)) (node (lf 12249124504285802504260) (lf 90170758971428) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 1062930883705405460) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339658901) (lf 6715299469142098378768) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 9298140884738121613342) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380739748034) (lf 78073244532744) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507057856689) (lf 738675009471676442) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537051025429) (lf 8855148807692109463576) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 8043744285419708792884) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 1071967769371164680) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 909817292601770020) (lf 2105473) (lf 2105473))) (node (node (lf 96218610196615) (lf 8043708241229526974488) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 725162013311025172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056861) (lf 1071934784559497230) (lf 1056861) (lf 1056861)) (node (lf 3326245) (lf 909820591405088810) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11611119761) (lf 3457393) (lf 127551537053800) (lf 11611119761)) (node (lf 97318524510351) (lf 8043537107742221467678) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 909820594022334506) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 8707601875600417259542) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252030385236410391) (lf 6862900443329807499280) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655833) (lf 7379517376979811090472) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 82471291109384) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 882790197547794458) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870935) (lf 9150341748868272947224) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 130850071887880) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3285391) (lf 90168141709348) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663433) (lf 7379409283991684235292) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 1044923634168954900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105553) (lf 8707556838504631844884) (lf 2105553) (lf 2105553)) (node (lf 3391789) (lf 891820486144081988) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 4630814725) (lf 3178821) (lf 8560199086184591867974) (lf 4630814725)) (node (lf 1342104577880981547) (lf 9297915703657241051164) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819716) (lf 747686059164614682) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911047) (lf 8781397857995132813332) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288719377) (lf 8043600158137004769310) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491847) (lf 108862456643654) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090799) (lf 882787998256103446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84628054252200188107194376) (lf 7896044212248988041232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 8043618180232095678508) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976631447) (lf 1071947978161569800) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979483) (lf 7453232293481722200100) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 7379508360984463310872) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 93469293232136) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 738668412133474318) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 1044926380934758438) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133315338245) (lf 3293515) (lf 108859839397958) (lf 40133315338245)) (node (lf 33538124898341) (lf 7600896313666168111132) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439435) (lf 1157518573728776228) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835670185) (lf 891794097865015316) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026940559) (lf 878294296917508126) (lf 14026940559) (lf 14026940559)) (node (lf 1491124) (lf 9150485867354883948574) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 1071986464491683948) (lf 14027448465) (lf 14027448465)) (node (lf 9372022478413690945710) (lf 1071939182471790614) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194837147) (lf 6198817661073102192664) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 9298059828740921819182) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 1071964470836232200) (lf 14564384969) (lf 14564384969)) (node (lf 1153060608667254972) (lf 8707745998485074772004) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 810742502202318980) (lf 7896044216647034552344) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459208065542299652) (lf 765700456868823054) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070879) (lf 882783600478027790) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 8781532978078582079530) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403045515) (lf 3514795) (lf 1062964968565866578) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 9298140883638609985564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 1157518573862993958) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 1071938083094380564) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 7895891089861657165840) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 7600842277067709333544) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 882786895388639240) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 747682208457998362) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10478164998020239958042) (lf 6346436649659320827928) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 8043681236124437119030) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 115456908869640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056881) (lf 945846089486581796) (lf 1056881) (lf 1056881))) (node (node (lf 100617059360903) (lf 9371873814539030609944) (lf 100617059360903) (lf 100617059360903)) (node (lf 179226167279687) (lf 738678859507204116) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 78073513820174) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 1044928579823796266) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13758734493) (lf 3252619) (lf 1071986461874438252) (lf 13758734493)) (node (lf 131403519221903) (lf 6862963501421172195358) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534031) (lf 1071950180607967274) (lf 52232104534031) (lf 52232104534031)) (node (lf 130307497500845) (lf 6272640665065582018582) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834823) (lf 8043492064049366286352) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639529) (lf 7379535391378320605224) (lf 8120639529) (lf 8120639529)) (node (lf 990910679573217428) (lf 891797393312530440) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8523800663) (lf 891797396534116378) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030431771) (lf 7379472332187444281368) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 8855365006862502707272) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 6051198666989325418510) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7748398214159633039398) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 7895918118056491204636) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 81372518465556) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 6272631656766815633428) (lf 1925349) (lf 1925349)) (node (lf 3522861) (lf 909834884787814468) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 1597573) (lf 3359035) (lf 1044942873474957380) (lf 1597573)) (node (lf 128104447402149) (lf 9371657643955939688476) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 765700457405693974) (lf 57729259986953) (lf 57729259986953)) (node (lf 128658297356482) (lf 8707601874500905631764) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 918828892453683332) (lf 3539321) (lf 130850071937134) (lf 918828892453683332)) (node (lf 131404458746027) (lf 7527055295275178770462) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858300615) (lf 909834887673495620) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007368015970476) (lf 747680009434742806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 819742003801809030) (lf 7379454313390888255504) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622839) (lf 7527172394363048755240) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 747687700647411720) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393785) (lf 1062934182240288794) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550765582) (lf 7379481339386699038744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516153) (lf 9372062992111659581512) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 666610818363850766) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 7748515307749944885286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 1044943973120802886) (lf 13221666949)) (node (lf 102816082665643) (lf 9297933718055750565916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 945844442769276954) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7453250299084138692628) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174410) (lf 878288798956634136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702697) (lf 7896044219945569435678) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 111061479882826) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773485263) (lf 891795197779296278) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972878685320454292) (lf 8043681215233716191248) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325099) (lf 7600878309163263246382) (lf 12819325099) (lf 12819325099)) (node (lf 999917878962077846) (lf 1044928579017981960) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827243499579) (lf 7305676355290286866468) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 127554154201096) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 747675611388231694) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 1062940779712708646) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 8781713139655863271498) (lf 40133852274697)) (node (lf 97318390292645) (lf 9371783744745506291740) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 909817295487451172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579047833768) (lf 8560235087493820203028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608667668) (lf 9150512888952648220702) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 17247977588) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 82471560331286) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120409073901723) (lf 6862900447727854010392) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 9298086850338686091310) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 1062958370958917640) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 7453376408669798318116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 8855337958876459368472) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 945844441963970574) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966972575) (lf 8781695092272004923406) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 8707755008982864412714) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13624500363) (lf 3211631) (lf 1062977063193772136) (lf 13624500363)) (node (lf 34637770743823) (lf 6715371534432717832222) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906480331) (lf 1044926383820439590) (lf 15906480331) (lf 15906480331)) (node (lf 1639378441399271468) (lf 7305604289999667413014) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 954862087250813060) (lf 6420169578360718196752) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639127) (lf 7379508369780556333096) (lf 12416639127) (lf 12416639127)) (node (lf 102762974726248130400632852) (lf 81371645247496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 765696606967513114) (lf 974931) (lf 974931))) (node (node (lf 121508719730843) (lf 7379454317788934766616) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341879) (lf 9150485882748046737466) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 127551536955400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1044925281691566116) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981531660455) (lf 9372062965723380514840) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023060679) (lf 1157518572655034388) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 6125012668180596998164) (lf 1826977) (lf 1826977)) (node (lf 3162411) (lf 1071950177722286122) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 106661890015364) (lf 3375425) (lf 1062957272118689860) (lf 106661890015364)) (node (lf 828759099802173604) (lf 6715371533333206204444) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614661) (lf 945844442500841494) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 738671710936793108) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 8855220868584682405918) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 107762945048644) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 765694407944257558) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870386419851398) (lf 9371702673355143708688) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416524441) (lf 8043681228427855724584) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 1071946878649925640) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 1071941381629263898) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104918) (lf 7895990173451506008088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056829) (lf 10805583988) (lf 1056829) (lf 1056829)) (node (lf 14832853205) (lf 675618017350172686) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 882796794214907942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 1062958371630317638) (lf 13355835527)) (node (lf 837765199746654346) (lf 6862999529118679597084) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 181425459003467) (lf 88521021751322) (lf 181425459003467) (lf 181425459003467)) (node (lf 128108608430249) (lf 765693308701065236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 878301993096364056) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 9297996769550045495326) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1071972170840522834) (lf 5436465169) (lf 5436465169)) (node (lf 131407143362735) (lf 8781695096670051434518) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 50031738724379) (lf 6198808653873847435288) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 7527172397661583638574) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 93466407550984) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 765702104391434276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315079681179164676) (lf 7896026202248525037592) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1614019) (lf 10805493768) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 765690009897746446) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 91267384901670) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205143287027277828) (lf 3359067) (lf 1071967769908330570) (lf 9740205143287027277828)) (node (lf 12684992683) (lf 9371846795140289593372) (lf 12684992683) (lf 12684992683)) (node (lf 59928551710789) (lf 1044925284308811812) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1044916485195890708) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836931263069331460) (lf 5829855753602429288464) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685058213) (lf 8043744273325080887326) (lf 12685058213) (lf 12685058213)) (node (lf 6107619411) (lf 882783596853706760) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 7748371185964799000602) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 981886983818403978) (lf 7822131139562495524888) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685058205) (lf 7896107282434980642868) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 108859839004680) (lf 1794139) (lf 1794139)) (node (lf 140754602934462) (lf 8707773020082839044132) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 161631833489447) (lf 7600977376260437671960) (lf 161631833489447) (lf 161631833489447)) (node (lf 7822338331541218279556) (lf 88520216444942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778321) (lf 1062927585170522126) (lf 778321) (lf 778321)) (node (lf 3227941) (lf 8707773023381373927466) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10537279621) (lf 3342703) (lf 1071984262582747240) (lf 10537279621)) (node (lf 91277957943850287122169894) (lf 7600815249972386922526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480325) (lf 91270270631974) (lf 15906480325) (lf 15906480325)) (node (lf 130307900154029) (lf 693636814174634006) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096552431766) (lf 8043591156435308150824) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307530389) (lf 765694402843820040) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867061) (lf 8781532969282489057306) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414157133615939732) (lf 7895963151853741735960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325111) (lf 9298077849736501100602) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 129750560243720) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 1071946879187402788) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 6641539521041959993372) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 909815645347594260) (lf 127008023044231) (lf 127008023044231)) (node (lf 1777873) (lf 7453178241490100633620) (lf 1777873) (lf 1777873)) (node (lf 3309867) (lf 93466676609066) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 4630585349) (lf 3506497) (lf 107760059318340) (lf 4630585349)) (node (lf 1044936280432255140) (lf 7895963154052764991516) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107668906183) (lf 88520753365014) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 7748380189865518874644) (lf 16040927463) (lf 16040927463))) (node (node (lf 1216014782356914191) (lf 3539325) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8781505959783715651726) (lf 8043591150937750011934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491851) (lf 1062958374515998790) (lf 131406606491851) (lf 131406606491851)) (node (lf 1648379043718479918) (lf 8707745990788493377558) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 48929945346057) (lf 8043564121643404345360) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 7896134297435675148328) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 765703198936973320) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058409375531192) (lf 84670583586842) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 270367) (lf 9297942723055982067736) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 88521021014024) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 7231862345302922264590) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 909818392113397798) (lf 3293455) (lf 3293455)))) (node (node (node (lf 891803995751956615) (lf 3195211) (lf 1071965571153510470) (lf 891803995751956615)) (node (lf 1053944579064422538) (lf 8043600157037493141532) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314784459) (lf 88521021800474) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 882786898610257940) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072136) (lf 878294296783290396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 7822320294045380313118) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 127554154299496) (lf 14027448525) (lf 14027448525)) (node (lf 8855513644349823500462) (lf 1062931983217033238) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1270064576834289691) (lf 7600761203478323494936) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107771) (lf 8043681231726390607918) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 945863679390810120) (lf 5973286937) (lf 5973286937)) (node (lf 140754468831452) (lf 7453367401470543560740) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 99517145063557) (lf 9371765728147973521432) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 725164211931660302) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 8781532962685419290638) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 7453367404769078444074) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1269899) (lf 3440993) (lf 111058862653514) (lf 1269899)) (node (lf 12684992677) (lf 8043744272225569259548) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 90170759004196) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458493610) (lf 1062930883839623188) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525703317) (lf 6862873421732043227152) (lf 117108525703317) (lf 117108525703317)) (node (lf 846777897163456660) (lf 9371927861033094037534) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117661972979906) (lf 78073512968200) (lf 117661972979906) (lf 117661972979906)) (node (lf 9445818464107210014928) (lf 6272640667264605274138) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129237069845) (lf 9150296712871999160344) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091037) (lf 8043618185729653817398) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 111058593857544) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056895) (lf 909817292870205476) (lf 1056895) (lf 1056895))) (node (node (lf 100616656707719) (lf 8855364980474223640600) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 725164212334313492) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 1071934784827932686) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 8560235099588448108586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13758734481) (lf 3482023) (lf 127551537070184) (lf 13758734481)) (node (lf 131403519221931) (lf 9150341752166807830558) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 1157536166317735978) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091565) (lf 738672810045767702) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047977422454807) (lf 7379409277394614468624) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639543) (lf 7822239234749645635624) (lf 8120639543) (lf 8120639543)) (node (lf 121510330671253) (lf 82471559544840) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511255) (lf 8560181047596826542106) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 9297915701458217795608) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 990912328639266970) (lf 7919796232) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293443) (lf 90168141725732) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174537) (lf 7526983236581629083676) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 1157554856539291668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1712289) (lf 8781343814799604269076) (lf 1712289) (lf 1712289)) (node (lf 3440941) (lf 891820486278299716) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1220741) (lf 3195205) (lf 909835984299442246) (lf 1220741)) (node (lf 1342104577880981547) (lf 9371702679952213475356) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1044949476249747652) (lf 882794047985975322) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 747678909923115028) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 108862456676422) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192058031) (lf 882787998524538902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302635278484) (lf 8043618164838932889616) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11585104751533025091626) (lf 7822320301741961707564) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 118211661586583) (lf 91267384262664) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 7748380198661611896868) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 7600869289869380583448) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 107762944606216) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 738668412401909774) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 1044926381203193894) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 8781695125257353756746) (lf 22541666164741)) (node (lf 59926403964965) (lf 8043618171436002656284) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478226456770) (lf 882795697723179044) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150666052579048063176) (lf 891794097999233044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14027202705) (lf 878304192522305566) (lf 14027202705) (lf 14027202705)) (node (lf 1523892) (lf 9298059819944828796958) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 129753177604204) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1071939182606008342) (lf 1974385) (lf 1974385))) (node (node (lf 102814874558603) (lf 6346391613663047041048) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094009373) (lf 9371846805035894243374) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 107759924707336) (lf 16711885015) (lf 16711885015)) (node (lf 1153060608667254972) (lf 8781532974780047196196) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1026919682631073957) (lf 8043618169236979400728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459212463588810756) (lf 882794047180668942) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038159) (lf 8560181040999756775438) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 882798993238163498) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476787339) (lf 3539297) (lf 115456640712786) (lf 11476787339)) (node (lf 1433647) (lf 9371927859933582409756) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 882796797234806822) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1071938083362816020) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 8043465042451602014224) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 7822203205952626606120) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158341) (lf 909808493555515400) (lf 64327135158341) (lf 64327135158341)) (node (lf 974965) (lf 747682208726433818) (lf 974965) (lf 974965))) (node (node (lf 10478164998020239958036) (lf 6420223625954293252120) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228341791) (lf 8043744286519220420662) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 1062977062656868360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 945846089620799524) (lf 2105599) (lf 2105599))) (node (node (lf 127005875364007) (lf 7896161310237346398232) (lf 127005875364007) (lf 127005875364007)) (node (lf 179226167328839) (lf 1157515274120101908) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 6051207677487115059220) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 1044928579958013994) (lf 3309863) (lf 3309863)))) (node (node (node (lf 774704907479498884) (lf 3408249) (lf 129750291873900) (lf 774704907479498884)) (node (lf 105015105904807) (lf 7379472335485979164702) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556239) (lf 93469293838378) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 7231871356900223533078) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782161559) (lf 9371657637358869921808) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 7527109343968265453608) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573102740) (lf 909811792090447880) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523800631) (lf 891797396802551834) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636696838159) (lf 7600833261072361553944) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 9371873840927309676616) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 7231790287708884205582) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 8707628905994274553894) (lf 3416479) (lf 3416479))) (node (node (lf 57728185999369) (lf 8043492070646436053020) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 141297177247764) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 7231862348601457147924) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 945863681672626244) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44440d984d909b624f429d8505834604920f1c1e100b604bc16d81730a0a078a624c3710659141601c801505b203d43d3876d0fd2141462482251e5131260098017189208947db4c498022184c0e282d3044a389a282c239043a3dec63a8f2918ee0b94174825704a60eb20f1c1e100b600340048581025e0b6c0b98039016206740098015057a078c78e8f29189208943f4876d0f261e9c04d80f708ea169c28085051e8e18841fc45d59fb23d5a0f0c581025e0b6c0a9817301d600e401d80b1033a02b40098017002a004403f80810472078410e87e90eda1e4c3d3809b01ee03d416c85d5075e0ec41d983b52216155c23d8ff0a2173f6479b45d58a02169c2a7800f221617542ab847b09b60af48888f1f006a3d22888c2d31c95442e23082bd1c760b4c7a245d58baa3f660f182bc8bab3c7462480350a0a3d1a0f1c2d31c890786224854f0252022c0098017002a004485983af08c2003c7ec85d50aae3df40f181e103b60b0453190ff833e0dcc0c545d59ef63ca471381e30ba93f662a78013002e00540088fd921fe155c7be8035221211ec7e65109813610b4881c793111620da7bec3af1c2244747be50ff8bfa3dec7948e2705a60af40eb81c29fb30ebc2a78fd90aae0ebc3038613109942ce6388f791e4a388c16982bd1fb7434407082e51e553f6679486631f6d3f3e1d783b51f713f1e04d8fbb8fba20aa7a7c61d0c0d3cf61a191289e57151c0924e2981361f6c3eec87d0f29199618082ee8cc7184c30345d585a60af2289c3b30caa111a16dc03b007205cc2ea866302a602b416d80910a261994283c55d08620c5c41b876d0f4e42cc07a45038a0e140c2ee4665807600e42ea80170a9e155c2ad87dd00b21992426cf2b223a37f23eec03b007217540568015002201fc42687dc90cb1db441b842c909b092c7bb47dd802e19967e080130cc91da601b800e8ccb0ebc7ed911d1c5d144e0a98017002a0044289807f010219941258f4308c23d52332c6651fa5199e19682be8ccb11847e045d99136201a2eac2e3222517461da911c85b700ec0b98f4f2232153c01d803902e643fc171866302a602b40098017002a004423a82db1e7a11fc23d8557039a1f743ba87ab01ee14043338009001a01642e880890bb217541fc45d18ba219947da466780fe0204333824b04a23db2333c5d90ccb0ec42e88fc08bb33c9c12c8fc68ba311bc7ec911d1c510b6e01d910b05b60d0c88c8015002606740578663007600e40b990ff1f9e174421486668bab18747f345d1802a004c0ce80af007600e487f8fcf05c6054c0568011222e144e02c805b1fa50b6e88c8581002a004c0ce80af0cc600ec01c817321fe3f3c16f82db02a644a42ea815f0f121ef43e0884d0efe1e0c4088843222200ec0b98f4f0eba17642e8803b007205cc87f82e3016202b40098017002a00447dd91090ed221943328f3d0a26440c07b451388f6155c2894fbb885211427a7c09b0f2a1dc43ed81cc9e7b448403f80811f76092c1288f3d08c23d3a890c05900b6448479482d31c4d0fc61d883f0a23300ec0b99119007600e487f912f85b24412896c7570b621d2a88cd119026d44ae3ab874a8bab1eec40785d4a2531d642c6839302be2044893c88f0f7944963ae86c522470e4c43a887710293f3e19f82410fea1fe43bf878310221f042eac5d522213eee7dd825908ce3ca27ddcfcf08c23eea890c05900b63ca47db8fcf0c26447e12c81c4a23b13d426c455d826e1ee43ba883b0861141628585050aba1774427889b10a5445e88b8080a2370ebc20983f0a23342b43da51178892199a88ac059049601fa889c0f50f561dd43ee81cea2230b6c16f8392908f226c423510fa18610ba331c6630076443613190ad220f1fa41104663807600e40b9826321fe0b7c16d8153015e06740568013002a004411c833f220e057c3de87c10efe1e0c40887f9072609143ac875d01121124331910b90ca1da4884c7d70399441e0b980390076098c87f82d90b0207343ec876d0f6a04dc882c3170581440e3d587750fba0732880c803100a1dfc3c088110f7e0e4c2eac5d502bd43fe0e580f50fba43f643587aa905f214441750fba19a10c287cd0f104491dbe3b78000a1ef098c11250f5839a06bc879c7cb0fad1ede86587b6a1a70154869477d8efa1fc2878c7ef0ef300043bbc7790eed43be21890c3044943b685c83daa1d71df43f050e98fc20f7c873c77d106143964458792a1c7147c019810ea1c30094007483990fa20e23f5c7eb035a1dc43e747d58efa1f5286fc3b3004611841ea50dd8362436e3e587e6a147000485181b0a1b3104c31f50d784da074286ac3ff07b5434e011800ea1a3009407447cb91121f2a867c42f219b000441c90cb90fa1dba864c01d0359430602a90c0a18f20f421850c5889e007421790b50779430e3f7883d90a220f2860c02f001d42be3b687d9215e0b0285fc479217b10c485dc3df2173427441b50b7885e0f0485ac835103b222440e50b385b20b02858c239044142be16c81d0a15b1db43ec81cca1570b8c0e750a98056003a853c1af214b0004851c7cb11121d9a850c055001d427e22783c0a13b222c414509b90fa1faa055c0550155181630290998a3e136a84bd08d212b0744849c7e92123222c3ec508f88f20f7a846c2650449) (ReplayFast.packedGroup 6 0x1d6c0af87bd0f7e1dfc3c088551096140c2724e4b8676392a794c25d08de37fa709c33b04b2312c4a7858702be1efc3c0884b09d21bcc4328958989712fc2a183c31896384a62ccc5718b20eb278fc1a30a0a17c41d64e458346391408f4f1d8252022c0cf818b02522f8c0978c5c9e330cd4178830b061e0c145328a671c970d6c724d101058d39160d185050be2151c2a580e914d638c61a682ad0759389e30881c498ef1844309847298bb0e6c045818d06fa17842de85c70a0a264404889d49897081c2124c3d833e062a5f1c39b011606341b9837d0bc2171c2828aff937602444c24a8794d20c3c4a34a6f8f860e4c3c28816917b2f845f183ac8fdb25dc7a38b128f57067c0d1893c8f27316c62e83ac8eeb1eac3ba882d07b9141e5428f471281049616d815302e600e40568011024a016403f80810492093c12584490026005c00a850705b203d43d3876d106e1fb43c9842f0a9e155c7078f450ba23d82432c59d0e7d1fb62308f448f273c746258c471e51141e16082bd064e383c62b8c591179078e09b821d03c31ee443587ec824b078416d815302e600e4045812503c6141c09480eb007200ec0568015002229bc16c80f50f4e1db43da87e9106e04dc18b82bf10ca0c0411c834d04423c6461d8c3d05d2062c3c983ac94df02b400882c1062e04dc3dc87750fda20ec4328317002a08e410e8f32917b0b341d641e3824a078416d815302e600e404581e30a0f024428341e381d600e405680130022078c16c80f50f4e1db43da87e9106e04dc18b82bf06020b3c16988650472094c1108e1105d22f9a0f1c129007602b4009801105820af418b90ff05a60b2c09b87b90eea1fb441d81e310cb0224224842e83c70d1418b823904a606cc10e8a6306e22f9a092c015024a078c02d8f550dbe3d4a3c9c2a5055a298a0f1c12503c20b6c0a98173025203ac01c803b015a022c00b8015002201fc04082390f263c9479b8c3f1e360ecc00781e30442024472282e903ae062c53a843314dd1e4e00a84611ead17561e2860683c71fa43f6876d0eea1e9c3dc80f5225e04da092c1e105b6054c0b9808b024a016c0758013002e00447ec8c7704ae094c2ea8317150e0afa092c12901d600f401c803b015a004c00b801100fe020412b8253024a078c16c80f50f4e1db43da8137062e0afc18082d317d6384c5f48792909b151c28241e195fe155c0f0809104be04bc2a782db02a605cc09480eb0072022c0098017002a00444328009001a22f44268f251bfe30fc78d8f3904d2136479f84ef0c3e07b417282e90a0a062c07082b9128d2136048825f007202b40098015002221341348e2705b203d43d3876d0fd220dc7244e279c62136427a8e091c4e37ea718cf1f1c4e3d6a45ec08b025205cc0a982db0a9e04bc0f0809115fe155c43280eb007202b40098017002a004445e82d901ea1e9c3b687e9106e38c48598e49844610b411c8449011138c60088e31011211242164e318c2600340098011047201b412b825307aa0f442a182231efa0b94174850517ce385e16980e097cf2f945f383ac917b022c094817302a60b6c2a7812f03c2024457f855710ca003400480eb007200ec056801300220af445e82d301121124888825f04d210b441b876d0f4e03dc28084db1c2e3924713c61f03d9219607580ad0026005c00a801100fe020411c844910ca38548598fcf1099385621690c30445219605680110102112403f80eb007200ec00988bd05b203d443287a6917b0b0415e90ff036622f47134aff825e0b6c0a9817301d6004c00b801500222bfc02d85d51eae31de7ec8c770c2638c46438f8505a63f6a63bc1c503820c0416782d31c2a2fc45f782e92225175601c8013002a08e42ea82d901ea1e9c3b687e91c9608e412b825304463dec63a8c771e530b943c94aff83c204bc16d815302e600e40568017002a004403f808104722bfc72282d901ea1e9c3b687e91e52088c7924f2988c2392e1118f289c8b097c16083471c8a3c9479b8f1b04d2119c79f825d0c3e0ab40f34e4584be11842378f1d1e52097413482ad1ea2187c0f34aff82a602b4008807f0472020409782db02e604a4075803d007200ec0458013002e005412b8253024a0b6407a87a70eda1fa40f182232165078e1d78461001e078c543c30105a638545f88bef0f270ba41d641e38c2611840e181e303ae0c0c07090d118c63caa092c2c1057a3f6487f82d303660b2c2308a6b127a2fa409244298c3e181a0f1c4611c8907860f1855703c20034097854f05b6054c0b9812901d600e401d808b0026005c00a80110f260b6407a87a70f521db43b887e90f2a026c214822521663df44268613150e3fc40e24a8780da2a1c15c81b315fd2a1e15f81c321fe074c543479383c6155c0f0800d001204bc2a782db02a605cc09480eb007202b40458013002e005400882c1057a43fc3c980890892392c885822522121fa423a847f08f61db43d380f70a02136c78f8f5b1e92187c1fc4e4b8026392a88bc53b0b2e13fa725c2bd05a6444411287e90eda1e9c07b850109b6392a889c2030759444615e8ff185a638ba3c9c00d0a9e00f401c803b0026005c00a8011047201b47138ff10852026c3c9876d0fd20874885c84d21653fc6536894b15660c247a3c1a3024b152c0924e278596)) (q (ReplayFast.packedGroup 6 0xd3c0d08949127a229c075808b0022037c4a78fdb127e1fdc1d682b5054e25542838091129a4344888910b129544462c1865f2165442e25c806b001e0f948848209083e108c23085e1094944261f28036a1a300e401e803b127a24b41a78011002a005c453894901be3f6c49f834112b2168439d47f78ec21d8c3b2895912ae25542c283410dda14cc32e84eb048a212c44187f69fb70d3c15681b300fa310c10b8f518c6a0f52705c015002e004c0ce80b1015e00ec01c803d025205cc092872b0316252449e892d0022250c7a88fdb21a20cbc1a98357127e256433090c31296167c880894f0de6382c0e286131c6d44061e184fea1a306840b783ad0b3e1684156894b12b224fc19e86609fb705cc01c8015002e004c0ce80b1015e00ec01e8129024a1cac0c5892d02d23f6a861c52b0a7a15242a1895112ae253c17c86f10b0a099a330c5890cc242ce12284550ff6211642e88449fb70674057803902e6049400a8017002602c401d803d02521cac0c589431ea224b40d08949127a03ac00883ad055a0ad4153893f12aa141c048894d1ec33f6c0d0816b1ec13f6e3ae8339002a168c2dc85c50b7e254c4ad895106d61a447ec80f50f4e1db43da813304361c9c12087491ef61fca7ecc2f30e023f3e1c9912b1efb203c7bdc89b11313d8625c85f91eaf150c0734f51802600543aa875f0ec21d8c4ad895912ae0cf437782f90592200c3bf881107260d841b3813301ea3c763da8f1991161e9a709c7550ebe1d843b1895b12b2255c1b58c5d867a0be45f1c6ef0a1d062e00a80170026067405880af007600e401e812902e6049439580eb0116067c0c5818d06f20df41c08be318ba0d641ca85df0bc2178c2de85c30b8e298c0b78ab3157e1d5c16d8a7f1c8a384c4af809112d539164c380911381384e06f872707320054169820f042e18bc31a81ed001600d426a841d21be3802701c6f90e02278a700cf610aae3d5a625c3af150e01ac1ea42db86620bcc1c982db058d2afe4cc809113b92ace4c1809113552a1e1d7800f0ed2085401a84228ed3081c1d784130ed129fe4c08091133d298e4988091126d1cae075808b0346047c282852b0bc217c42a3854b0a9a15040c68a6b15722adc55e89f50eb6035454a86f105f2093c13385830b0a2acc55f8357075a0d6403e8a7f0672143e164839305b7200c447881084cf1d6c27588490efe215443f85dd0a1e1c32127c2ad054e29fc28383390592200c402877f0f0220443fb839304ce0902092c173025203ac01c803b015e06740458013002a04941788397073e30f4127893d06120c0c4a189450676392c543832d04320b1c40291010f020d8c3fb89410482089c49f424f873e0e5c178830b061e0c1478c8a6914ce2994196833b04320b1c40291010f020d8c3fb8a630482089c53041e380220382092c03901d63c740b9803d0022005400b8013015a0674058803b024a39144a4893d05b602bc12783951c02078c16b80ad033a05cc0758f1d1c8a24f44a48e01073a0e641ca81530366022449f8c4b067e253c2c3815f0f7a1f043bf878310e61fe41208245063a251c1ba837112b6141c7be875704d2188c31d86c512a9078e0088015002e004c056819d016202bc01c803b127a00f44a48e01073a0e641ca835912860cec0f182170c7a255c17c8f3d22020b244ac86f10e7616644a741e38072250c19d839d072a0d6401e894902a602bc0ce80ad0026005c00a8011222a3fc40f18e23063a251c1b7894505e639220f1c239007200ec49e81b504b20cec01e8949114e04a40ce8013002e00440f183d521be384c23684cb0ab215dc4a941e3802202b40a99115007200f44a4803b127a04a4058819d0026005c62580811296016c2c5815f0f821e0c421845508a2156c4a9858f0aea16ec39e85b912b625644a6871f0e5602440f18e2a9c030e6470082d3041e085c31e82d3114e054c07185431c063d4402c8081001e12fc01a841c9ea3255c792831d128e0dbc1ba894512b61be47a14e03873a0e641ca84f71ea21cec1a189589c03054c070424f80723c7401e8949007624f40a980ad0026005c00a8011049e38047018dff1ef60d341a2807f128e016418e8dfc9c070b440a981291f9e0ab403f805901c60cb47018947063a3c927e7c1531886380c0714c43988630fc1d64e0382a604a41e184f509ee020402c805b065a15dc4a3812f12a5380649e8153222a0b4c1678fda849f00e401e8949007624f40568013002e00540088fd901c237fc7bd83a1042e104c700824f011201fc23080591c0637f42ad847b063a1572127c24f068e3f3c6fe4f7b97ba2f7c1d682ad056a022449f895508da11bc703873d1ef53f6688a8ff1055a095c0708fd89fe3022403f81c5097e016c309860d18ee17a42124fdb82520cb47ec894704060c747084fd982522f9c1968fcf863a251a722c15301d6068c08f85050bd217c42a3854b0a9a391407488c114d62adc55e839507320b4c10b8f850e763d043768abe9f0b182c1e94f7d8cb212fc43286dd12aa3dee32e89589eb709fc11b4f538c42181a7a8c4f70786252c2c5815f0f821e0c42184550cb21cfc4ac865b12aa131431d86dc9e930ba41604f378c7a1c62795c347057d39160a980eb0a0a391429585470a9615342a08a7f15722adc55e833f0b0e) (ReplayFast.packedGroup 6 0x4c00a87bd0f7e1dfc3c08811100a0e4c1638af306ce2b923a5c3850f6a22dc50f8a17141a283c50d800f0df214bc19c8a09044e0a4414b80350d1a108c3a58623113a1c3c3ffc78111011ed619d8aef15e22bb42c0852f0f4f056c266c5dd0f7a223c42a42db833a0b6c266833b02b21efc3c08805058d133650a809114150b6e56c809115d1062e0cf80eb023e141429585e10bd217c42a3854b0a9a15040c6819306b20dcc1bc837d0702133409e80d50f4e1ed40c587570eb62e1a0c5c7ff0af6062c5a782db16b51ffe5a882db16b91ed65c08b4d16b21d6c16d47a796ce1d6c5b08b6316ca1cfe2bd818a899b0d642668afd16222bd450983350eb60bdc272ca6f02b11336074839906b2133451588bb1466293c5248a4d14721bec3ab82f709ca06cc511833304360e4c12088110e1b223c3fa44e5842e3e147a144cd87320e541ac84cd02b21ef43df87c10efe1e043c1881110aa212c3fc870d03661e9c2c384e509d61ffc3da82450482196410d873f16761bb459e47b596421ed459147ff96c62d9c3dac75b0a051e9e58f8b611666086c120470d841e085c30d81ed001600d47c28f351e863104288839317060bdc5ad44cd872a0cd41a1873b16d109be2bc85950b36254c4a7818b8b4a1332092c19d016202bc01d8039007a05cc092818b011603ac0948397187a09bc49e85a186120c0c15e44518786020a1c7c35b05b50b8611381d5052109be1d382f101d6004c00b801506160c3c182831313d229ac5338a6514ee152c09080d714e21bc429981db06720cc4530813300fa1ed4536876d0b061e9c13380f683b71d6c16488030efe204443f839305c21c320c5c12502e604a401e8039007602bc058819d0026005c00a872b031624b449e89490342382c1ca8399073a11440ed816f0b36167c2d0894f1296256416b81b3127e0d041c741db88a2382c1ce839902e600e400a80170026067405880af007600f409481250e56062c4968949127a004406f894f10b624fc0ed894b04de0e3e2c1911112aa131431d86dd0cb242ca137c0ad03b6004400a8017007200f4009819d016202bc01d812902e60494395818b125a24f4705839908a2216c041805b02d6037c4a7894b0b0624fc075838f0666251c099837506e21ed44ad85070eda02443d3894d01ee16bc26689530b7215d20edc1730072005400b8013033a02c4057803b007a04a4092872b03160044496893d1c160e64228885b127e037c4a783591292229c075808b097e01ac00788651e9625341f29109038e076c0eb81d50a0e389c18b821b070609042e287f309561e2434687ff04dd389e0098017128e04cc1ba87b512b61db43ab87a701ee16bc71384bf094a12ac2308435083e18ec35a4f4b87320d644a4819d0122141c1bb837f03aa25144ad82150c4618ec31e895512ae1a3c17b912490cb005400b8013033a02c4057803b007200f40948173024a1cac0c588a7125a11440088e0b072a01ac007893d0732216c49f80df129e0e744a480eb01160e3c1998341128e04cc4ac837506e21ed44ad85070eda02443d3894d01ee0f942d788651c4f16e44a9857b0999219625f84a508ce219242dc0df02e6252445380eb011606cc10782170c5e18d403e83d500d2003c01a81d50a0e02444a684b9083a178425284ab09d3194430344519c160e540b98039002a005c009819d016202bc01d803d02520494395818b125a06844a184e902de15e42ca859b0b3e16844a98451129d13a600a80170026067405880af007600e401e812902e60494395818b129203ac705894321a2141c048894d09720e741cc892d127a00447a5893f09d23d844aa44e98c76085c71386dc88a3252c4ac91190eb21bcc42d87210e62224444987810f06212c42184e90aae11427a5c1730072062c00a80170026067405880af007600f409481250e563d2c4a7894901d6382c86885070122253425c839d125a06840b5807d1296160c88c885b062e44744ad83830eae0b6407a87a70eda1ed409a85a9099a254429e85bf0bf1133629684cd0bba1394424c855111e212288ec4b9073a0d641bd85c5128a17e416d85490eb6255a42dc359128e04cc1b783750f6a25144ad876d05e61d5c3d3839301ee205c29685af0f0b1e1442d85dca1a30dc48688946a233160c70583590316005400b8013033a02c4057803b007200f40948173024a1cac075838f0662251c099836f06ea0dc43da894512b6141c3b680910f4e03dc29685af0e02177442988550f121dfc44c88410e8e1144889c55b0ab93d2e705839d02e600e400a80170026067405880af007600f409481250e56062c49681a1129224f445380eb011600442cd854300d2003c7a5831721a2141c048894d097244242fc81d7221717141c150d186b20ddc1bf894512b63d7e3ab82da9e97005400b8013033a02c4057803b007200f40948173024a1cac0c589490a86382c49e80eb0116251c099836f06ea0dc43da894512b6141c3b680910f4e253407b84b907ca44243808423083a081c27a8f4b0a163d7a705c1730072005400b8013033a02c4057803b007a04a4092872b031624b40d08949127a229c0088e0b069e43440b7859b0b3e16847ed894b12b224fc1a08660a1a305cc01c8015002e004c0ce80b1015e00ec01e8129024a1cac0c5892d1c16))) (q (q (ReplayFast.packedGroup 6 0x1db44148867139a104c4d38215051612a24e6c47507b637b24d3c475082612746f98df70a971b0434b43838116004c09280171bd6150c00880eb097200546f28399150e002402d854b027200f41c1836f057d1fc625c8df5073a0e64209849d1be61b746fb82690d82264a1c1c4750026005c6f583990706283c18b8413044637b43ecc7f121ce0f6a2a5c4b9073217141bf837b094a104c50742bb802202b40928013002a09340708de504820e647f880171bd60ebc30980eb0072022c15d83d521be12fc03688bb150d0aee00980af007209341208125002203845ec854305ba0dc41bb82ba87d703cc4d542dd873a0d640ce8a6314fe0cec0ac87bd0efe20441c982f91e6e286a120c24d0272049401e8039015e06740458013002e005400883eb129224d4046817f0302023c4c389c1054e1f64120897d0366306c2a54241854e0cfc0ac87bb0f7a1f043c4877f0f06226440887f904820864148829703a61a3435889a7139a1d5c89582dd07251f660708bd71bca2f6c6f58613075a095c0e243eb849a04e4092803d007200ec0568013002e005400883eb149211d44f38bd71bca2f6c718911500fe02246f4805b089237bc21688370eda1f6416783ad0406379c13181cc942f12e450b85f8930725140468982949302b41f580eb13ce2f5c6f28bdb222a37a452482cf0759292615382031bce098c52448bb9bde0ebc29e841109ae37b445d8df0949b219457f821b1493141c047898a93cf02b407189e7183630840d983c30111279e056854b0112150c25f83c31d92109460f82d5041a0eb22a5c1b3183238c21f5c0e117ae37945ed8ff1055a0b6e12b83ac849b04e409280eb007a022c00b80150022068c08f85050bc217bc2a3854b0a820b6c12689e707d628ce194814893cf0f4c4bfc37100ae0522126c399049a0b4c07442db81d614142a385f10346047c09c8125007a02b400b801500220b6c4bf80e885b714142a585470be2068c08f80ad0116279c07482db07a50fae004800d00ca0faa4f3c5050a82152c2a385f10bde17840d1811f01d238c403f8009001a016c1f5c4a5095218741fb43d387a602440478a8487a72ad40468b30849b3b241d7824c85b738c4153807f001a14142a585470346047c78f82d5049b085c7c28ec88317083c10b861b03d905161d783d282730494075803d007200ec05780b1033a022c0098017002a00440cf818b05b60bc41cb8c3d0326168c2de85c30b8e17240a2813b027209344b3897912e225bc4b2875706c21c9c1f58307060225d44b086f70662213e3a3855f9efa0e4a1f5c9790eae25bc39f896d0e4e0d844b18701071e1d1c4b08899061a037c3c489751c72214c29783c30bba15f44b4424d8bc60ea41d28397033a022c184830306221ed442d855f07d6093400743eb8bc617841d783b1083909360ea803705320a441f58653046a1acc31d86dd049a08422afc19d14fe2acc1c78afe828b03ac045819f072e064c2e485c30b7a177c2d183a9073e06740a2892f12f225c44b787570b02056c3dd87bd0f121dfc42788550a06157c38e873b12ed0516075808b033e0e5c0c985c90b8e16f42f185e1187a0e94178819d015a0c241818a3313ce22c43da814500fe0b8400749e780ae0e941cb814f00fe0b8411382910416279a519c19d157e298c53f8ab306760d9c72442db85b6288e1bc83730581287e0d9821683733bcc76981b9189527160b08e0d0366020a403c935139a26e419a81590f761e2440383210e4e1c7c4e289cb0b261cea50ec5491e6d286e4ec809113291ed63da89cc942f10442524a15886602021f2c3b107ca003a507c4b908460f8c0f6821494130bcc72542db8316067c075803d007200ec058819d015a022c0098017002230f40c985e10bc617942de85c30b8e172416d813902760afc1a783ad1412259c4bc897112de25ac4b287570e4e1cfc048896d12be037c1528083078638ea504c34f075a03ac1538e4505820bbc0eb820913cf003c1d8842285b703ac045819f032617242e185bd0bca177c2d1818b024a00e401d80b1033a004c16d89e7125e25e44b8896f0eae16040ad87bb0f7a1e243bf884f10aa140c2af87270e3a25944bb83450e75279e00880ad011603ac61e819f0326179416d897f9c6222da45dc50b08f6274a45bc05700fd21964bd809112fd0b6e0c58125007200ec058801300220b6a42dc7570eb6279a3a5c78710bd0b6e075808b033e064c2e485c30b7a17942ef85a3033a0b6c4b0892f12f225c44b7833b02b21d5c2c087bb0f7a1e243bf884f10aa140c2af87270e3a25944bb834b0e750b6e045819f032616f42f28c3d015a0b6c3a547b58eae269c4ce838f13711d2e02b814e85b7067c0a2807f055a0d1c1d6418b833e0494075803d007602bc058819d0116004c00b80150022062c1788397073e0e941d4830b061e0c141898c3d0326168c2ef85e10bc616f42e185c70b92048442d82db0276035c3a587b5071e2bec57c873f15ed1ed65818b050e7e2c023a5caef15d61cfc57642db8076216c092803d015e06740458013002a0b6c432814f0e962b9c509833b0f6a0562432c00900c60a4414b861f03d5216e3ab875b16311d2e092803b015e02c40ce808b0026005400882db0e961ed40ac8a17141a283c50d852f03b61bbc39d8a1c8f6b) (ReplayFast.packedGroup 6 0x255c4a289510df60d8c3ad84b9128606842cd85f90b4617144ad8069055a0ad449f895506721a447ec406982c23b4c7798a87078e01a40e241e3834203ac0ce811f0a0a3d1c06a80d70a5617842f4854d0a82078c04682c7054e0afc1a483711e3d0b1e0ce83d316662cd44628b2516761bc417c875b04ce1cfc2c18b37165e10cc0b0824f89ae15c20f1c0eb0a0a15042a681a1023e035c06a8f4702a62ae455b872b152a2af4378816305f21d6c127873f1e3e2aec1ac8143153e0cc428741598272049401e8039007602bc0ce801302b20bc40f182c712ce29ac509830b062605fc57382e116210b1e1788309061e0c444ce8949126a140c4e441e382b20bc409c812501d600e401d80af033a004c0f183c5127a24bc046817f011e257c4b586af09ca0cec4b08301058d1abe25c83a9074a1d5c3ad875d12f225d44b986b10bcb18dc36d43c586160c1415e42418c26070a0f1c15905e204e40928039015e004c00b801500220c24181830f0622078c12085e5061e0c0c18483a9074e0674056808b00ae22dc04086af222a089c6ff814d12fe0f140478807126d1abe1d2839f072e0a441028f288bcb06744c185e5011a0d8c496894305c2255a2f2c941126226044ca850382fe0b8619d875b09c90b7e048808f12810906187830306120e941cb82f1033a02b40458de5040a44546f38de90522098c4c1893113020b7c19d8e4883c70564187830903c5056609c812501d600f401c803b01620674009824102b2259c5358a130a0a060429585470a9a2c2c58885870eb61e9a0acc241027204940758039007602bc058819d015a022c0098017002a00447a3893d011a05fc0c0808f12be25ac0ac82e089ef0dc41d642e18022005400b801301d63d1c49e896b05c212e44548057010213dc4b0850307360e741b88377029a258c2dc859101e617e429e896e8a07004445b834d054a004c00a8805222a06ec14b86af141d13de4978013002a13dc1b8837712ca28244b144f7802222dc1528057010221940a442e181d62f5c6f28bdb1bd6184c0e181c1054a0d341d68377058f258c079896f0a7a0aee2df83e10a4d05660758f47127a03ac7a382bb02b2015c16380e2857712e41cd839d06ee258c079896f0a7a16fc1f085f908461074252860b09ee437a0acc0eb1e8e24bc07082e112ca0cd40ac87bd0f821dfc3c1881110aa1fe40758f47125e03841708965066a12e407182c700b6140c03682bb12d21d543b18c310b160e4c4ba870b0bb9140e4ae8089048a0f0c2cb865908e50aee02d84b9054a0aec1a6806d0bca0eb427a8969094a309c5c6858b07c2140c4b742e1868a038c1698c1918363b241d683c3054a0222163c54309720f94040824d87861072120c139007a00e4056808b049a09041638949011a261c4588011054e015c45b800f02920dc417042c7848204e41638057146529362dc85f885bb0b741c14a1b855a2932163ca1b058e09040568013002a004452782ad116d293e52688b6900f0ebc25c85b9100e285c2fc84330a860f52526c1b3069a201250dc2c7048209340568017002a004450d80e2949316dc2fc4a0f8d56181a36ec765098a1b720eac3af054e283c00781d5041d17962f285e7075918be31786358c6a181a50dc057116e020415681b3069a0f0c62149a78b7212e41ce839b0b2210cc2fc84a9094a105c1458214926f24dc4cf89bb141226aa4bfc92d128a251c504894291771d9436e4865889208e40098017002a004418b8347100a44545f38e1510ca0eb45f8846117d521965f4846117dd0b76048808f0a0d0b1e008824d048204e40928039015e004c163897f00ae02b4045814b02920dd416e84b907ca16e450a84a485bb0b743ab8abe858f00441268241027204940758039015a022c0098017002a0b1c02b82a701c2052403f8347100a283c5f58be907590b1e02b82c6900f163c2c883d4858f0b1c0a5480597be2f741d642c7811602b404082c70fe312fc1f285b90f6b10cc25242c7833a298c53f833b02b21efc3c08805058e0be450d876d8ec6287226ac37f06e20ddc3da4383929a02344c542dd86b206745318a7f05ba0cec0ac85490f7a286c3bf82f905b720441c942bb98423b2460f82da8483093409c8125007a00e40ce801304820d641ca839d05762524046898706fe0dc440342bb84820e741cd824d024a00f401c80ad0116004c00b801500220aec1c18de51bd606cc88a83af00fe02246f4805b089211b41e1846f1bde37d44328475142e10b42dc85bf106e13543b68df11052219c45d8ded0fe2097c4d348bb8a160f62432c12500260e0c00b8deb002202b415d80151bca06cc044807f00b60f0c88a8de90482093409c803d007202bc45d89e703662f641ce835901d606745318865149a0cfc1b7815915661ef43bf88111e6e0e4c17b8a1a8707093400882bb0482049400b80150705283e1d78769001e075410a438381c60e0c4f3c371139b0ddc1604383815a0e0c1698ec887070e641e18081011200240d9820f05d2062a15dc24107320e741cd824d024a03ac056808b0026005c00a801101c237946f58613222a0ebc7f88de90472096415d84b907060f5486f846d00da285c2f08a86870712e409280131bea005c6f580151bca0e64075803d011600442a18a8700b60e0c12f82210fd2)) (q (ReplayFast.packedGroup 6 0xd3c09f817f0302023c0dc852b0bc217a42f8853d0a92150c15d82a707d60eb41bf837106ee0bdc16388b5135e27944de8e03071e27844d381d4858f0dfc1bb885b054e03ac0798367115e26dc4d989a70dee07560ea814113890aee04680eb033a022c16e88ab131e26544c680f30eb6260c39f82c7132106e6047818102fe03ac0ce80ad01160b2417087550ec21d8c17981b9057627644ed89d1066314cc1ac41b9873a0a9c075870b0ec61d7c0dc89af13ca380c31a41b98ec61d7c2fa80eb01e626dc4d986f7037205845ff42f7935a03cc4ef42f3873a037c5ed8beb1436015c22842e1854e0d3c0d080eb075a0dfc1b883771e6e216c17082bb13ba26ec4d589d90df20bdc17989d10a660e3c4ea85950b6e17e425f84c5139e275c2c185dd10a6215442b87890efe1e0444c8841110244ac198845485c30d3c0d082a7075a0dfc1b883771e6e216c1f584b903b60b841b389af13c627944de89df13c214cc701838e86cf03cc4d6873f13610b861a781a10b36037c0b7805702a10b260c0808d01d6067404582dd11560aec4c780f313060b244c6852d05c21d543b08763132e26541acc6ed0b0a177442484ea85c312e40ed89910e7e1d6c79b8994827f0674056808b114e04fc170894506b217842f4853d0a92150c4a88957129e1d6c37d873f12a613940eac24f1de6016c0ea4359914e0b844a28359129a0aec4a8826f12ae1bec31a894512a2255c37d875b0972076c4a9873f05e6253a1acc8a705c2251415383590eaa1d7c3b087630eca256c4ac895712aa16c41b382f70df21a3c89588990f12203c43883930d8a0d043118a1f127d0d6645382e1128a0a9c1a781a1075a0d641bf837112b6251c2d884f71e6e255c37c82f3129e14cc1f2838f12a61654524438f8eae15ec39385dd071e1d1a27bc34f03420a9c1d6837f12b61d5c1ac88a705c225144a887011e6e255c29782f3129e1cfc4a983e5037213960a081d502c238e21f2c5b10eae12fc262894b12aa160c34785dd22560e3e7bd885285e70d3c0d0859b01be05bc71c80570786271209fc8a7033a02b404582dd027e17842f4853d0a92150c4a88957129e1d6c39f895305e60b1e1638141087a093a179c95712a2229c4a286fb05e605043f889c485e7093c02d8433010606cc769413f8972229c15d8951027e09bc4ab875b0592253c39f895303b60e743fb8fdb127d0b261a781a10b36037c0b78057058f0f9400781d7006d04fe15d8951128a09bc4ab86fb0c6a251415d895104de255c37d875b09720d3c0d081db12a61cfc4a7859b01be04fc0b78a1b00ae020c1e18e3883b706842d1413f897206842cd80df0bf204fc88540698022005400b8013016202bc01d8039007a04e40ac81e3024a0674045806902fe060404784e5054e0b1c29585f10a7a15242a1850307d6076c18982be83b70a9c0d082c9135e278c4ef82f30eb61bc41c781db137a0cbc27b42c9854e068407989b3135a1d6c17c82c90de21cfc1d682671362160c4d389a887d722cc4e982e107d5140e4568502858f0a9c075850f0a0e12e413782bb058e0ddc385c1d305dd0b1e0d082c7135e278c3ad838f137a0d241b883ad0ebe279437c8634858f03cc4d982c9058e1d7c4db86f70c6b2ffc0b08c34858f06841d6837f06e226dc4d286f7058e26c42d1c59514990b2617c875b065e0d5c1c989b510221bbc3bf88030591141e15381a111660b844d582f30b4609bc4ec875b071e26ec1a483ad0ec2141c4ed45a386fe0dc44ee8f5f1375143e07588ad133e0aec281c9a301e6266c170c37705c1139604680eb033a022c16e898109ca14ac29e85490a86263c4ca898d0eb60be4378873f04ce26442c1898900d701ac3f844e5897202340c0817f01d6067413789950eb60be415d898f01e6260c28184e50ec2265c283c33d17c513960d084e50bf1140e2ca859b13221cfc4c644e58a5e0be43ad85b90b8a26444cc86f7058e261418982ad056a25ec4c9833906c70e4c407881110261e243bf878111321fd4440912b048a0cc6360870e858f0be43ad833080d3004400a8017002602c4057803b007200f409c815903c604940ce808b114e250c034825f054e43441708945058e1db44ab42c782b2068409c8039015e067400980150eb60be41c782c7128e026c1a48795075a1dc43b087a912b203dc19e86ef0a5e076a170c2a703a60a4414c82150c2e194c31a42c785f21d6c0d0838f128e0d241d6875f0ec21d944ad895912aa0d9c37c833d0d1e157c896426f8ec63cda034c943034203ac0ce808b05ba141c034826f0a5617a429e85490a86430c4a88957129e25643ad82f90de21cfc1ab826712a605bc2c181410fe2252a137c9431c2612e445381a1058e25441378f3712ae1d6c170426f914e0b1c4a88943128a3cdc4ab875b0df60e3c4a3826f027f0d2425c81a102de04fc1f28423083a1da470640699eae06844a18e13143a255c3ad84b9114e0b1c4a8806905c30b8413785f885c30be43ad85a30b7217144a9895b0dee0dac1708313128e0cc61988727109d0c4e0d0834906de0eb2170c36b05f21d6c15682b5127e255419c86911f9d0b1e25c81a10b7e0f842fc8423083a166c2cf8f5080d3250c0d08e13143a255c3ad82f9097203ac4a8852f00d2253c37882670e7e15e4526895280d3) (q (ReplayFast.packedGroup 6 0x1cda40cc059114d10860d284208a27019c28947e391061f8a3a5c3930bba1d2c40c480f901e0e4a458c39310362062256c61d0942129e01780d4853712b42f184a6852b0a541cc829a915f12043ca48ada13a1f32455c027001d1cfe02f873e9153018c19582368df700c437d48a78c9e094411a489ba17210c23b9c77300012266140802d03d90d8e1b183da911f00741df40dd81ba0b5a3cbc8510f2d223628883de91132a6c047891a910307e40e7487d803a0f0206cc00f01b2042243ac3df213a1fa2438c3df0d2e21a4415485b90b60f7a434c87d10d1219e848881e90cb156c218477780021ddc3ef485b90561d0443e88690d31213e285884090931444420c3df10530004414888b0ed5208e3a08698902720dc34c88119116219a401c47508611fde87481d08f6f1edc37286e119891fd601081c08fe3180c2fd802307a11fb638d8b788fc31a3c48c808f151d1f1602d85748f870c5c2a787bda21e088a3dbccc90dbe331a3dac7b311fa024c48b47b3811e0244546469196622dfc3488b7c8f630f4c490479582e6026c00090cb0f291d4e2dd87528f4f0bac1608373020d108626482b70181107e20f85ef08411e7e25b87b48f3b12fc2c885f88d8b1d74362479b8b321cea3c5c3430e651e2630783d08f0f183c1ea47838a7a16fc25c85f88f0300ac050477f833a162c0af477183320cfc0af476d80021edc099476980b611023aac02b0b0505060a081ce8e7f0a0411b472b85da0af2296c4130a590f961f283be8e33007c2c14701803e016400746fb85da043a17ec01f01cd080617e82008d77016c00746b988c2016c04046af8192161c16346ab90f21a2e42e879c8d0f0a8c25a80b48cf7147c084466190ba1f0a32dc619084918d631a8a5f148e04c450346358c6a2ac40968b7a8c930ec484c4647a2461b1a31ac12f02562b5a2fac61d0d6517c626885228bcb134427d45a380be003a283c19b0b1a031c28342c783360b1a2c1c057001d153644187b08a67007c007452f90260e4a296c60b0c7d14ae30686068a1f066c08e80b90f62220c3cc43f980c20fe207fc0ff0a09141e1a1815e86631bbc19845038bba1ec4441885689ef1e0c3cd44eb90e2139644d87c489ab09441ce44cd80ce003a16ec2dd035d11463c3879e887b01741fcc02d001d0fae1de83e585ba06b21f1c7bd111e1eba1d4c78310e90e7634585fd0d0d0e3e32485fb0c8d0d9e1ee8363877e0d6640e882686af030c27f4339854612d43634331867a1cd217cc3430b1a1c4439a887f05ef223c44642f3803a0f0441287d503610b8687981ce85bb1f4c164c85110450b1e08e87af0efe1ef40af42bb80da003a133c7870f65093616b82bc83c71aec30086b883b70cac16041d580c6003a0dcc61d01a906060c4814a82c71f5c0acc8890f1505063f090e707b904e628f80d4824b18e438c411f855a06cc10740d781ae0cdc1998a2681af28841a08a4481ab0ec41fc40b1897e0932035c4cd02bd01a601e8039007602c40ce808b0026005c008813902b201a417883a9078a168449e8967011a023c4af896b0d5e03544b681630a5614f42a4896f12ea03cc39f896312e20c044b086f104ce160c035896881ab12e445483a9034203ac2cd85430bf216fc4b780f312c6076c1d28397001e01641728290815f0c2c15e406982b204e409280eb007a00e401d80af01620674056808b0026005c00a801100d2035449e8967011a05fc0c0808f12be25ac06b811f0eaa1d843b187ed12ea0504198896c82831d944b980df17be2fac30983c3038225a412c865b17ed047e1a788a9034203ac08f81b912da058c2f085e90a7a25bc079873f12c625c41bb83ad054a07540a0800f03b7077488441d5849e10f4219808283730d3c25c81a10b36150c06f85f902de16fc02b896f01e6258c1bb83ad054a020c1e184251bfe18340e040d781d6258406b87550ec21d8c3f68c5d12e9035e4b08967097222a40d0811f01ae25b40b1852b0bc217a429e854912de25d439f82f90de225c413385850b0625dc4b48433094a12a450b847307c61aac33d860682c725b425c88a903b6058c4b8873f12dd035e4b3854301ad047e3ad811f12e9058e25c81a10b7e0f842fc8423083a167c30583d4823f12e43ab875d12f225cc35882ab0bc9035e4b0896709720684075859b0bf217142df897912de1d5c079896306ee035c1d682a5055606f44ae89730672047c4ba82f90dee14bc1b1411f8b36047c0b09101027f015c041411f9bca3b2427a8ecf0e32142c2098eca81af166c4b3832f06a60d5c0de895d0fda19844b483c32202058c76440d5834203ac0ce808b023e14147a380d501ae14ac2f085ef0be215342a08a6b15ce2c2c5888b0d011a023c378875b05f203cc39f8adb1612099c57a8b0f0b0a160c1bb8b13160e0d5c21983ad095209ec177406982b204e4092803d007200ec05780b1033a02b40098017002a00440f18069129202340bf8181130e04fc0dc87550ec21d8c4e589c903aa037c19889c283ab1d944e3876113960e745ed8beb1436015c4be80830cba11bc5fb41b9869e0a9c0d089e7075904fe15381a1133a135409f83ad0eaa1d843b189cb18ba272209fc349057d01a60088015002e004c05880af007600e401e813902b2078c0d0812501d60674056808b00d2) (ReplayFast.packedGroup 6 0x16340af4c218052070260dc31d04492ffe2ad889a97ef14441718140962f299c57c80ef12c5242e5398b17011e242a5f8cb79025629725f5c06302a12f8e11f8930849b0bbc1264bdf8ab60c7487744fd89fa0f3a5edc2ef05792cc600c8b3097b300741de4bc1806a07aa5c6c05702c2021a5c3c44901092e0e00f816101d12e060b981371e3a03ea5bfc1f102812df6032856d08892dee4d2809a96df2a9c54c80f1128d2da638e8ab096cf019c11a4b638042007c16b4b6180ce08da5aec05b08c2110a32fc65f0cba2dba5adc25d00fd2d66397874a96a311ec5a7d0ed08592d3684e83da967b00d41fb47f584961fd259dc6f50e8d2cde01383d0966b07cc0e64b3385da041a587c46f161d2cc616281ae965f20743f343eb803a0faa591c4750fed2c8625483f490c743ac4314b1f85b22c6616182bc9627192c303499b933610b2587c0230f112c36327860695e72bcc3614b0782e6026a581c1f3039d2c0613681cc95ff193c12880590465205617b881495f71c6416b406f80ba052403780a095ef1ddc0e74af5805a1e6a579c3a9113d2bc6326805b08ce110a577c35907b52bb6308860695d30b5c15f47438c961aca384c64d0885066615184b5068616340cc889510f21ccc39a86c30d8e1c243a1839295cb0c1c38b4adb8b1e15d256cc02907a12afe01a81ec957b0df40c84ab78a8614ec1f84ab5977e2f042fc482990520f6a559c2bf057a0c5c16c9096951f0bdc16d4a87889e0f04542c42f09ba153c26c4a7fa1e2088a53bc2d3057d29c62808a6f89ba135a536c60d14cb185c303496d847225b2531c3b50b0504d63b987b9026929861a682a50759297e30e83f4949f43c41104a4d898222ea524c001103a427a523c2b10db1287630d8a1c946710046804a2789760fd250ec20703d1157e2af874494370c2410a4a0f804242824cdc99b107d282600b8d06940f17ec1fa49e78efa21ba4f2c61907e9278e00b876e93bf1dbc4da883910ed02260448017002637fa044cd0900363362042c089000a02124eec25f0f29276e246899893b3074c1c749d7860e1c5242fc47b10bd275684d822290bf217c1ed49d18262026a4e7c60b08260f424e4c4dd138f25dc1e049c589e6136243bc3fb10ed26f62a7850109b526ee1888714936f02ec03f49b592ee0ef24d9c0130ee526c626086d8935f12ec36c49ad802a34f24d5c61b04f626a610481e8934f052c0d081650bf126963cb87ee934700d44c1499f85c607424cdc77d0441266620783f4932f186420983f4927f07c449f499584d208824c9c4b707a1260e30c8982932300543bc498f8f920e4a4c6c54f0861262613181d0930b4254110498388260fda4c0c6430c7e0c4429fc53f0e2925fe86d822092fb0ebc305860692f7007400a8d1892ef2074000497584c608824b9c40707b925b60f781c092d7102467e496988f642ec21649678226004c4b2c0f921fa1dca4aec0130ef5256e309886a92b3130c060487f90fe0bdc39849578c3e09ec10181e892ab11b41ea494f86f2064a4a6c0130ef1252e11f8942928b33b400b8e7090ef21dc1fa494383fa24fe00a81ac926f140423a80d492631dbc000909b0f96246e11181b112330c5c42a4917851a07a23f5c1ed03d6097c0f787eb0441231617682c0916b08840f7825f03d122ce02b8023075e003a445c7851141220e309802907a9215e01983b110ad21de23a842c90d700a40e2485f885a0fec22483d090bb1dac84e83dc90b3015c0b0814e90a30ec442848578042160a42ac2c3057d21460198582903711ec1ef480d8d861f861d4885280d7066403546af8d2a1f8217cc75905f10e0e29a86ae85bf0b7c1c1478b83323cf23b1c7590f150cc63ad8330824b1d8c0924749861238c2388c75b0e211c3e3ad870e82bb06640ae415b8332056a0afc19902bd1d1e3ab87468e8b1d5c3a4419d8eae1d12059c19d016502e60ce80b8816b067405a46c78eba1b1a08ec19b023904660cd81188237066c08d47318eb21cc239ac7590e691cce3ac87328d871d7436147fd90361ff23e4c85d0f911dee406877a8f5b20343d647a3901a1e8a3c8c80d0f211e3e428878e908721dc42147f990ee1fe2425c883109520ce44188328f7321ac3dc47a190d61e823c6c88b0f19177642f85dc90a721642ee481790ae177240ac8550bb91e7e42985dc8727205c1c94767902a0e4a000c76700011dee3bd80008ed71dac000479b875e434a0c1c197030506160cb8184816f067405b4187832e061a3afc5b90f3d1d4e3af87528ec31d843cd46b980461ae23c4c3af0f111da61d987688f0f0ebc3c34687833a1a1a19cc75d067104e601981388163150c058411f8612047a453c02122291d961d78f8481830694060416f834205ba1e8c3af07a1110e1d984428327067c0c9418f833e063a36dc7650db51b663b286d88daf1d9436b43cf875e0f3a1eac3af07a9135e1da84d689a70ed426943cd875e0f321fbc3b107ed0fce1d883f287eb0ec41fa44d9876a136226dc3b509b510fe1d9843e888f0ecc22341278346049a090c1a30241048e0d1812288830ecc22044458766111238bc7630e2d1c563b187148e271d8c389418d833e06320c8c19f03211d463af87508e9f1d7c3a7474d8ebe1d3239ec7610e791cee3b0873a8e731d8439c47378ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x6140f888bd03de07f45fa861b03d2097c0fd81a5033e23dc0d188d9022a03345c581a111d606542f289230b0e1dbc54a909b067606a40af8661072605fc1af8bb3043a22245f240cd834a067c47b81a311b2042449280ef17a9032e00f80cb1726033402283a3074e00841d5839b100a008c5f4801102b506161d183a707560e6c402815b834a068400089b50f96112451581ac819b007c065802317d2068c0d08935033e25240668129025626e4002800302b60e8c1cd8011034a0cb41138085089226d20adc1a3033e25240d280a1130e02345d940cd8346068449a801f0196008c008815b0b0e03320adccc517d1033600f8021074e0e8c2f681a3019a0b5c39d899d0de6272a066c0cb0346068449a815b0f8213dc3df884b0f76139406684cb003e2f5c0cf8949000a004427385cd0bae2bf40c2838901692bf60cf81a1029615b45f7854f0346252404790fa938710cc04240cd8196007c5f986e91801032e06580230042007c0d181a1126a17cc2f68afd019a13fc4e14afd874e0e8c0d182d713392a5600087cb034a06844da81b1089228ae11c8084942717cc2f386210a4d032e00f80210046000c0cf81a301962e7c08980451812042408382d9166614045cf8113181217cc1d381a10bda0eac62f820f0282284c64280c90a3e13ec58540cb802200140018021145606940d0877b000226d441287cb08920efc04280cb047206c2515c3a7034a067c0d083ab03462e6408980451806041c54a89f51426083c0e980a122a228aa54ac1a3033e2e640898c03020e01141d381a50756031c57e8ae7152a083c0e980a1164a45460468bb895fb068c0cf8107074e06841d58b330572083c0a48afd14d604ac60c514f903a1f2c1df80cb035d0b7606480c705b917962f985ed0bc9453627f8922a2971e343b5514988120ffc5d05147860a07aa8a2c309060207aa894c4e308121c0c1df91290c55447e010911e815310045fb40a7814e00240545143864a0eb28a0cc6305c6303289fc2bd068a0b02532c60914c944f623d8840a1ab120486a4529854612d436245258a521784292513b811a0da40c3513986060a9c0e98214a26f44e416090ffa1fe0dcc0c8851d226d44e61bc8ec9032244de2de84daa26b150c29d83f68aef188401a85770aea16e428d80d4a267177c2f584a8a26316542b9512d84a6095c1d6512b86a21d82894c2c910c1448e03084950885448606a8de903c544768598a270db51b7636e8a271175446631080351c16035429e8424922f00b430f8916a22b186c32151118ca2126c22147a38f462092887c4bd0b7212aa885c02108ce0964041510990560f6a0dbc003036e07a2881c233000a00240f485fb03813f6e30d82070c1a0c341838fdb038516761258233046a3404865434b8b3a0d2a880c5bb0e9d379632a837706de2d821a5cde50e7a0d2c11a50ed8b8a379a874c6b30d7a0aac45d50e78caa3f3c28983f501aa3cd62db8f34957b170c55e50cb8042092c3fa90c321960712869c25f0465432e1a290caa1a319545b3823306e2432e15383aca187092c01087f50612071285dc4db09b214ec2934e0b806a382a859c4c50db54266016861f051a07b284bcf7d00a142562cb85f89fe3081c30d81c11fb7000c0f54fd9806a03527e7c06708853e1625b84a89efb1e444124f6188020ef27afc08d00992afe3108abe9eaf044c0294f518b7216fc26d4f4b846e0d1c1194f3d84e60ad415881e9001208ca79bc6530c3e1af279ac53d0f393cae23f84309e53188401a81e91e3a08da78fc0670caa188401a8b6103d23c76119836f06063922765c2371c9208ca764c3790206170c0c94e4b88fe10c4881809a96cf19545b34e49855a0d1c1d64e4589c60efa718c2070c361912713c02d1111385e1f084a49667067c0d18b329867067c0d0832b029124a60d2819f1111242e01281a10346385a444c28101410f2627083c083bf0694494819f11f6024c48a88dd01da222408980eb0be60e9c2fb839b05de074c0ee81df121603540258925083a1b9c1e449d3804e038a1e4c1a103462fec64e802708f6038c6548c9d0a1623742f981a5033e06842fb81a312162ebc02281130096249447d8bfb083a05cc1e48c3301c2019415c814891bb06940cf81a313a6237404789508d071a0c34283510b3a1cea709c4bb0d4a0aac36d4e0b8c420fd23d6c7ad1061380e29d8df58b7e17e26f9c44f085937c61b985bd028e063a1f2c01d07c90d4e1a9816e8be314ec2f84def869a3caa137c31104dd37b62c682f7224e1c34399815d063a090a6f4c5c11bcf0dec3a7470988be1c226f2c3550cfe1cf2431c1f90c56218c0e74d078cd61a7436c4aeb82d2283600f80e087c70f8c08c496192c22bac0648a0c9a0301641198371046933b630b86c90d6d33262c8859709b1331e0438081055e0302530c5e902d613cc07480e30616141249bd0e51e32026c49b80fa8f6f1edc53049a78f6e269a3cec7b70f391e0e3db8782900f1edc40347498f6e1d22189c7b70625285e3db8a168bf31edc2fc43ad8f6e0eb2662c977077d317628083d898971124621c475088531065f88ad4987b04b45224c35803a0b7616e83be96db0db43a24a818b6a0db43a5493993fa03b449c4a7d94a22b040958b6a8cbf197c5b649eb93d62a040978a7c9863) (ReplayFast.packedGroup 6 0x203c3c2879f0bba200443c84e508a209c4362913b016e189c07681cf00721dda2d9c17d0bce0e6c3a881a5034204b447485ab12661a343588a3d011e203c2d987e3148516ce29c85b2901f06841d185ed0afe1cf452245b3834a068447484b505461d742f981950bee1e143cf8879108e1b1424286230c4a0f5c2118a3884df06840cf836d101d05f60cf81a104de2aa40be8b750b660db41b48635063e2cb22d9c1a104de28fc0cf8aa90bee0eac0be8b750db216c45f883430b1a1a340d189bf0fc62ddc29c82ff15a6069448f87ed032a16cc31a85b50e8a22844518785116212bc14e8b710d4a2cb22d9c5f707561b640d2891f033e2aa40ca831f0d422cb45b8829d0b6612bc3a5487f8b6a2db2343c87f0e2105f60d1826f137e1f8c5bb8ad3034228fc0d2891f033e2aa40ca83a30bda296c0bcc2a305fe0d0c0bc817d02f60e4c345868682f30d0c2c684b5054614e417f874b0bba05e4228868695a709bc0cf8aa903420e8c2f6875914b52a5e0cf8aa906ca222c5ab4a5b8e7a2fc2396c68b14b909be0cf91690e5a04ac137853915a61f8e2f983a70e291e660cf835b11162a72137c19f0e5a04ac0d288fd066a45a43f683a7032a06841d1826f14ea011415082fb14b618d45c48ad10eba12d48b2835b153a222c56986270a1e02e406180c70f322a5c3f18201034e0b5a8b2c2fb054201141c9868b01712e260d2819f11fa06542fb83ab0db21a8418f8ac5014e2a3425787b306ba2e248b24a5ba2d20bec0d2819f025623f41508045066a06542fb83ab0eae0d84458839311461a2c05c85cf096a1d14568868d0db109be0cf872d025645a413782f505fe2a74569888b8be6275a137c19f034209bc1b0880fa2e618d22ecc5e707361d422d8c3a30bda1cf218fc5f707561a8c36c426f8e5a04ac52d81a5033e23f43f6819503420e8c2fb85ed075609bc14e82a3151a2b4436c91770d1a1a943518abb158a18d425985b10e7a1d148b5888a84df1cb40958a5b034a067c47e833522d217cc0ca83930d16297455d831f04de2b4a18fc72d0256067c8b481a511fa065452d833507261a2c52e8abb22ee2b4440785d91162225c1d185ed0e7a1cb419a812b0fda067c0d083a3075645ac56a87630e621bbc32e8a9713d606cc12e8219063d45de2fb83ab0c7622ea52ec047096602e252dc19f0eba1d6c568916715a51cb60d083a30bda1cb439e8a5c8e5b067c0d089ff06be45a419b917714b60bfc29c872ca2f31a343a8472d8eb206840d288ef033e27fc3f685e7032a17dc1d5839b197e1d3c31a85b50e5a188c45d8a5905461b042af472d833e06844ff85b50eb20694477819522f2296415184b511621d2c443872d0e2145e60cf81a113fe16d43ac81a511de06542fb83ab0db21a343a2889d1142228c3ff88b10e220a743968a2d0f0a1a942578a52a2ef45a42f983a70e2e1fb40d081a511de2ec40238045149618f450c5175808a2ec28b9c5e707361d3a3f6c5e707361d3c3f65171833e0684098812f0e4228128b7c1a5033e23d41518aaa9487067c0d08aad025a290a61ec19f034230f24a3c1a5033e23d425a84af15561a845514933833e06840d18933025a251a8b6ca5b02562b4a8b5c12b0b1a2b528b4c19f0342068c4a9812b1275459e2fb83ab0c7222ea3f6c19f03421fb431a5165816e13dc3b347ed8bda0e8c39e916522c61fb24c7c0ed05ea263c0c35165833e0684393871f1881458e0cf81a10e3a30f661e8aaea2c306940d083a30756097402c802301012d6e1d583a3034206945ad515f8b2a05ba8aec59506a5456e19282bea2b3109426284bf0739455e19182be81b70c2c06d8547024d455614081e8a2a7194c35b469784d21a5a8a6c01d08a9040e08185c3031d3f3e32a8fcea1e70c3438b50dd88be1112847c1b91e6a297a7b0c3f709720352701d0dd04452dee5bd8224998b111425b844699070b3c15f4c09802e3d825ffc47f21f50606002818097170cac5b345c98b921d3a592c56d09b509d6142827507592556011895496170afc18082c095fb1184220465b8bc2178c06a865b07e52ad623c8bff211d2a5625b8cc909b6380c26c4a2b89da1d9250ac651088d1f463d087d093971c242dc8444937300bc051499d8c32104c3058642930f06940d083a30bee17b41d58473010a09744a4c1a50342008404049358bda17dc2f385f3156a10945c884090195249e0d2819f07560e6c05380a3005a0a4a491c107021600cc29048eb8dce2f4246cc02b01452226284850b182919ee33d8c9290972e942038cac8f7706940cf802f092a028a379cc370dc230ba33dc56d184517965d886e11759175e87981ac8b9b07c41f54535984610045cb452f8802032a273c19f034619ea0fdcc830dc231fa0c2cc7308022e720adc1a5033e068405080a700062852066c5f30bce17dc2f68ab509c22f1a065c5f3034a06842f681a30046007c06588eb11b20334064914c819b069406581a311b20684475801f0042008c001800500220e9c1d183ab07362e4c5c58be9100a033427385e5030a248c2c3853507c606940d188d9034223ac0ca815b152a0bec0fd833b0232153429743e3870a0e1c1f1815e89cf06940cf88f7034223ac0a58927025a2f5a0c2c003074e007c1d1839b075600844028b9300220014065802317d2)) (q (ReplayFast.packedGroup 6 0x85a323c2a3096a191a397c1a1034a23bc51f86a702fa0a7c1518a250cee1c3a390c4b50fc20ce2387c19f034229640958ad08e0b1a9c3828b768e0f1a9c0cf81a118811c160cf81a122d91c0e353819f03422d5c54c812d14611b160cf81a300060422356c05b08891aa630b897c8d4f067c0d0814d0de51a7e0d2819f158a24ac0468b408d0f192c532466387560e6c148861f052d18f62fb83ab07361a7c36d861b052516ce15186c28b630a8c25a880c8abf193402d8467088914a62fb85ed07660ebc23944e5983e17cc2fb8535081b1074065417d8342067c0a6817d0de509be6128c2b034a0684224844f010a229c8b08c1e840311ec131899a833b11fc134899a83330664390871f15ad06665b48aa882fb17cc1d381a5033e06540d083a30bda068c3f6817d033204c4097892d11c60674500875d054612d4100826f0d1a45cc31a83610e7a1d14502889f1ef615fc1d4879f0d8a14e4311871714050c7e429827189ee02e2137c201034205f40cc8131034a067c09788e3033a280425a82a30eba068c49685f3074e0e8c2f6873d0bb2281431a857f066e0d841378539063d09be0cf81a3034224b42f981950e960bd417f89f113ae280a100c17d0342067c2f3839b0b5218d43a881a102fa06640978131033e0e8c2f68201066e1cf45024201833205f4098812f033e06842d486350b4e27e435889ed06ba1a340d1892d0b4a27f43f18a0305fe0694471819d140212d415185f3032a17dc89286230c4a27d41f08422833b05f40cc812f0262067c0d085f707561b640ce85a90b4e18d435089f8833b05f40cc8131025e09bc0ce819f034217dc1d588bb0b62281419b857f0eb2188c0d288e3034624b43f685f3074e06543c285dd102e22543f2826710661cc410089f5008e10341db8271063f1c545014271833e068c0d0892d0be617b417f86ed023a0d5c4fd420184de067c0d085f7075622ec2d88a050c46069447181a3125a0e9c1d185b322ee280c4f482ff0dde0114150820113de04740d380c305ad09be0cf81a3034224b429b853913ea16cc501419d8332067c0be8131025e06842fb83ab0db216c450283370eb21a340d288e3034624b43f681950b9e12bc25989f913ea18f435285b30c6a27b45018361053a0bfc2af419982fa1fb40d2819f032a06841d185f70bda0eac499826f13e623d413887e314860bfc0cc85cf096a12bc5558aa30db218f4352873d0d1a18d45418c3d06d60a741a1855e833305f449987e3148614e4138819f034209bc4f98581034a23d43f681950bee0eac18f86350b521e142ee88a108a2066436c868d0e8a0e2452e865d153e01148bb8a68833305f449987e3148614e40ca819f034209bc4f9858104e20c7c31a85a90f0a225444288a105fe1fb41d185ed09ca06643468745033a1cf41c287030e6230f2272c6f50e1d06660cf81a504de23d40be8933034227cc3f18a430a7209c42c08195063e18d42d48aab0f0a1fb41d185ed0e7a067c0d08635187a06643608cc2863f179c1cd875104e205f449987e3148614e40cf81a104de27cc2c081950a52177422881a511ea198c55184e5063e2a0c14e8091016913960cf826f0cc62a8c346827102fa24cc3f18a430a7206844f98581032a14a42ee84510f3e211c3c28879034a23d445f85f3074e17dc1d58aab22de13943628a5d0c4e2a7c5348217084a108c30983d70c3a12140488a830d52181a331c68d04e205f449987e3148614e40cf81a104de27cc2c081950a521774228878510f2069447a88bf0be60e9c2fb83ab0c7a1a9c3568aab22de13943628a5d0c4e2a7c53482170cc6109232ec451017114a60be87e31486067c0d0826f117e1fb41d185ed075615442d38aa30c7a2aac29485d90d4e1ac4356873d197e32ac65d8c3d0cba2d8431389eb0c0e29a40da825c8cc3067c1f08493153e1894651452984de067c0be85a7154618f42f3839b0ea21396311826f22de067c555817d12661f8c521853905fe06844f98581034a23d43f6868d0b6214a461e887910e60d0c345866105ee1a1c3b186ef0cba2a4c27289ea8c7b17dc1d586a10db109c60cf826f074617b43ac82708b6717dc1d58637117513960cf81a113e60d0c0d288f5074e0e8c61880b90186011416b81b314d109c639e8aae84df0e8c2f6873d0b6606940d0817d025a23a42728a41096a0a8c0cf82710c6a1d5c13785ab12661fb40ca8c3d0afe32fc66186c1197618f452182ff0a721d2c3c2872f110a1c4231ec1a5034223a45d88047008a28e431e8a108b6706940d0817d025a23a42728a41096a0a8c0cf82710c6a1d5c13785ab12661fb42f983a7032a0e8c2f6868d0e8a227c45083a90d8a188c39e8c3d0afe1e1429c8717148513960cf81a104e218d43ab826f034a05f409688e90b5624cc3f685f707561b6445d868d0c4616c43a28c3d113a2284451857f197e1ffc2728a4322ce45d450844e5834a0684474819505fe14e438887850e5e12bc4588a3d053a1a94514427184de06940d0817d025a23a42d585f3074e067c0ca85f7075609c452086d9063e1a842d88a29147a029c4078c3d053a02342578bcb0eb22f4438a8bcf14861c143838b5884e309bc0be85f3074e16cc2ec82710e2a290a138c68d034a068409688e91452023425a82a30eba16ac49981950a72) (q (ReplayFast.packedGroup 6 0xa8450c829f144a068c49d83a70756011c525863b04b2085a08cc38b0231061e2118215042e188457641198332068403586a7033e0694477870705f216242c28a7d14aa0bec08c82dd030e02da16ec1a3034224ec0d288ef008e00e452589b50786323a0c3c1a100d628fc38383370eb2067c4ff835f034624ec2f983a7032a1a2c16e83928233067c0d0806b13fe0694477817d07560e6c045808d145a046440c8296823301ac0d0819f13fe0694477808f14a6023451686a7023218d417d8199147e05f432c868d0d4a21fc579870e823306840cf806b13fe0694477811914a6061c0468a2d0d6217620c3c06b03420464529870705f2161452a819f0d4e162453e85cb147e0cdc3ac819913fe0d7c0d1893b034a23bc0ca898f146e222c38282ff0ece0e4c27b87c9016e061c02380ef1496295c1f080b082330684035870705f2067c2e58a3f066e1d640cc89ff06be068c49d81a511de0654047898f146e222c38282ff02310be638382f905f7179c1cd819f03421a9c383806b147e1c7c3a7863485f306840358a3f066e1d640cf89ff06be068c49d817d0cb217cc1d381950e66225c45882dd85fe1c543824199834201ac51f819f13fe0d7c0d1893b034a23bc353817d0cb217cc0ca85db0ba612c425a84af14fa1c3c52986790cea1c1c06b81990e66225c45882fb05ea0bfc50c8a370e0a18e457241998d4e179c0cf81a107361c7c0bcc63501671a843a8406b8d4e05f432c81a5033e01ac8b4812b11fa066416e8179070e0c6c1ae87990e0a14e417c870722d61d8c4488893112e153427b8335023a197408d80c5095e1e5405943358d4e01ac095819f034a23f48b4819905ba05e40be865906360be48b587070ec622543968abb11260ea41ae8a8d06b62a740228a752272188c31d83390e1d0be6353806b22d204ac0cc82dd02f21e643828539033e06841b0863506ba2a341ad8a9d0632069447e833502fa19642f381950bee0be438784b507c627ac33f8ac10b16120c43c868b108a1e1405a845308fa022c2138ac50d6212a2241c1a5033e23f425a85e7073645e42d943e3896a090c3fd870d0d1621cc05c86c7008a188c89c8a7485f3179c1cd815e85bb06940cf86a700d604ac0be81a10eba1d643878ad50cea19dc0424199834a067c353806b025623f4151870f02fa068414f89eb0ce619ac14e8a8d1186206431e860682f31a9c035916902f214e43f1870482f3067c353806b025645a40bc82f505fe2a74445870482f306940cf86a700d604ac47e833522d205f432c85f3032a06842fb876711620b6c1c987f910860ea444b91270e5a2aec0bc916505f206643a5916b0b16161c53e8acd0cea0f0c38784250c46191a0ccc6a700d604ac0cf8a751576069447e833502fa19642fb83ab0b960f8c361870f0c761b6c16e87070e66066435086a30f662b1216ec19f0d4e01ac095833522d205f432c81a10cee19d44f58ac1048a1dc422a914d05b90f8e045819f0d4e01ac09585e7034217dc1cd868d09062b1425583e1159e16bc19dc7510c690be60ca806b066a0b6c0bc81a5033e1a9c095811911f905e60d2819f0d4e01ac09588fd066a05f432c81a1096212d453e870f0cea19e43838ded13d504663b384f7016901ae0d189bf07c61c143ad81a5123e067c55486a7032a0e8c2f6806b16ea05e408c406b833e2aa435385e703420e6c035836d06d218d4596815f8d461d42035c1a3137e0f8c38285390eb6057c035833b034a247c0be8659032a06842fb83ab05f2188c36d850f1162141c44b80850cea1c1c2c687348a1f068c4df83e30e0a14e43ad806b0676069448f819f15521a9c0be8659032a068414f829d163a2cb41c586790d461c1c5b586350b1a1cd425885b510290be63ad865905f21c445bc88870cee22c414f8b1c87c7057c035833b034a247c0d189bf02fa19642f983a7032a2a5c5c787170c46191c5ba8125160a01145d6415f834626fc17f850f0e0901ae1d185ed00d6046639d8b7880d7069448f806b163a0a7c0d189bf033e2aa4353858d02be1c1429c82ff0232030c3c5817507c504660af87050dda2dcc3778b4b034626fc08c81a5123e01ac58e829f067605f432c85f3074e0e8c2f682d709fe069c1e1824516ca1cb43fd415f834a247c0358b1d053e1cc45ba87590676068c4df85f3074e065438b8a97024a18dc5828b6505f61cb41c94119834a01ac0d0808480d70cec0d2891f034626fc0cf8aa90d4e05f42f983a707460e2c38387590b1a141c1c882a105462c145ba81250cf21c145b586ef0a7212c45a581b305ae030c0af806b0f7e05dc2a681188a0f0e2c383858d034a247c0cf8aa902fa19642f385f70e622dd433c8b6b0962141c27b8843016a114c045808d011e109c5968b710d4a12a2283c1a5123e05f41c587070e622dd433c8b6b0676068c4df83a707461f043bf850701862d2c12c82d68e631d6419d81a5123e068c4df819f15521a9c0be86590be60e9c0ca81790e0a1c5c54b8623067221ec458850f85ea222c381438b874617b439d433b8d4e05f41c5838d067e0cec0aa8343163a2d2c5bc867716ea1cc40d2891f096a068c4df817d0cb217cc05c850f0d1614e443c87050d8e188c8794731963a05f43368b4b034a247c0d189bf118e0e9c1d58045008e2c145b281b30c5e) (ReplayFast.packedGroup 6 0x6842ee8733016e281208dc1a1034a067c47181950236177425884b513ee19e4500411b833e068409240d782321a9c03580b3025e067c0d181a1026224b417f81a511c61d6c0be8195023627ac06b81258afe15f4502867f13ed035e35381a1033e01ac0598131032a04643ad812f034a238c0d1892d05fe046c4f580c30c6a14e40be86590bce0e6c06b8a05023b19dc18d8a0082370ccc14f88b081af0464353806b016604bc0cf81a3034204c449682ff0a720694471875b02fa19640ca83370e6622c444a82a3053e1e1450089eb096219e44fb40c382321a9c03580b3025e067c0d181a1026224b417f8539034a238c3ad817d0cb2065439385a906c2030c502857f066e1ccc44a88970f0a22c425884b5053e27dc500867913d5030e059836100d616a439381190d4e04bc0cf81a3034204c449682ff034a238c3ad817d0cb217cc0ca85f7018615f42bd89f713f619d433f8a0113d60a8c19986471162188c31288a313ea1d143a383c30d1e1bdc20d89f907c227f2061c17d0d4e01ac059812f026202dc1b085a90e4e04640cf81a3034224b429c875b032a1e7c7bd8b3a816f06840d2819f11c612c425a89f70cea2802059c1190d4e01ac49982ff0a721d6c0be81a5032a068405985ab025a23a40618a41054612d406b8a21023602dc2bf857d187a19fc51d411b834201ac35380b3025a035c51081a511d2030c52088b90b56046449985390eb605f432c85f3074e06542fb83ab008a011c5088a39023630f4336867f147615f43908623030d046e03586a7016604b40d08933034a23a40228a1101ae28840618a41096a0a8c2d5811905fe14e43ad817d0cb20e9c0ca83ab0afe1c842ee811b0c4622c410b833d036628ba06bc6a700d6035c2bf838b1879035e0d281a100d61a9c059812d11d2030c52084b5054616ac08c89330a721d6c0be8659032a0e8c2f685b10d1a035c092411b82321a9c03589330a7206940d080b3025a23a40618a41096a1d6c2d5819502fa1964390862305fe05ec508836906ca28a489c870281af046429c81950eb60bfc35385e7033e06841cd834115020cea061c1a5034201ac35380b3025a23a42d5811912660bfc29c875b02fa19642f3819f032a0e6c14e811b142205e42ee88530f0a11441338843112a030c510829f054228ec33a8199187a035c38e874b0c6a0da43a886a31451030e14e81a5034223a449982ff0a7219641d383a3075619dc61e8331145e06cc16b80c3023a011c10b863b14710a860d281a111d217cc2fb829f0172115402383b7147218ec2124199853a19640d086790cea035c3998c3c82f301ac35380b3025a068408d8a11034a23a408c893305fe1d6c0be819f096212bc2598a3b147a28e433c863b14420be414f863506da0cd40cc411b82fa1a9c035812d053a06940d088e90b56046449982ff0a721d6c2f3819f032a0e6c0bd84b1095e28ec51e8675187a046c38e8178823704b40d081a511d2065449985ab053a05ec2588a3b0cea30f433c80d7008a0a8432c81990e6605d4448854d02350a760d0857f0afa30f433a8a3a82f7011415080b782f6177422880b6833306940d088e90cb206542e984b1147619e433a80d7187a22c444b873281670464353806b12660bfc29c817d0be606940cf81a10bda23d44f98581053a29a402280b3033212c425a8aa1155619e44f5833f07060b1c2378357154902ce0cf829d14d2046403586a702fa179c1cd80b3128e1d42059c933033e069447a8045054206844f985810a721d6c32c85e7032a0e6c32e887b0bba169c55182dd01662aaa16ec62706710a760cf81a511ea1a9c0be81a10bee0eac16e916f053e0a744f58a830cf22a84258819905ee1a8c36d42dd80d6067c0d089f30b02069447a81190d4e24cc17f85390eb605f432c819505ba18d42d482fb153e0c7c19a8199096212d42578aa115562a8c33c86751c2627ac61e8a83067e1ccc1b58a8e83331a9c035819f034218d419a85a913e6160408c89330a721d6c0be8659032a0e8c2f68785112a066219ac3a30bda1cec8b1431f833e069447a81950c4618ec19a42fb808e12cc18f42dd80d6067c0d089f30b02069447a81190d4e24cc29c875b02fa19640ca82dd05f6188c17b83358e422aaa17bc5e707360bda17dc19f034a23d42f981950bee0eac19a8aab0db60be434689470d462a8c3cf85dd1506211c2288091090a29741eb82fa866b19642f3819507360c6e8bc85b085bb067c353806b126604640be86590bce0e6c2e785510b4e16945518aa705ba0be45558751033e069447a85f30bee1a3433085b310f21cb417dc423153d0be62fb83ab0d421b6a16ec19f0b9e19642f3839b0c460b743638aab05ef1b243a842dd833e154c0d089f30b0219641d185ed10e60bdc0ccc763024b1cec61e41198d4e01ac08c812f033e04b43f18aac823301ac35387e3033e06845218131140501ae35385f3074e06940d0806b147e23bc08c82a1054628643878199024a1c120ccc17d00d6046435381a1147e069447782a30e1e06641508a19053a28b41c8819f13fe068c49d83a7073614e416e811b01d603b43858a3685bb01ac08c872f0e0e06840d288ef053e28940be86a7147e0a8c387867914a216241c686590f5e0bdc17d873282f705cc0bd8503023506660d081a511de)))) (q (q (ReplayFast.packedGroup 6 0x12442fc84630aca1112496c2e1035924ae0b9891f923e1dca494c2d90215114e1fa845301a921c60b988710ee5247e87e80fa91d309943bc87df0fde23a2229c2a1092a114c89148ef803610240fc81311efa3d5a474c22112da0732463c24b0389230e2ad842e917f11542fc8565088122e68a287b6916b194c2ce48b189420a341c190988aa319442a848a3a136278a38ec71d0dbe1b9483048a188fe224244fd0f1211922764ae882490f707cc43d4897a1e243da44ac017081226d243bc3fb09ba0efa377c46b0ddd1e8e43b87a2912708fc11048339be642d484f47bf90661efa448c2690f29222e2048f56910f3f8c3048fdc910b373c3048dc890ef113c43b487f84d2089243dc777160121e624f848f0bf121de164883d10ee2f62439c23f04d2293a438c7b9026d214e1bb829082db111c426844281cb05b4072484d8866382c79a829c908f07e40e64845889e210e00d84e3138d205e23d90fa902b0dcc0c7480f88f642f23b8c7710c16183c83347ff8ffe18443048f62901b3adc3048eb090033e8c3048f9a8fff3dac30690668ffb39543048e4e8ff3410430490488f6705cc3d947f79eba183482d47ed80321d9a3f2c5c7031d1f8e78086091e0d1f8682d860920b9175e0f985d716691f467e383da8f9311244e447c1842a06f23ddc26d0f291ece28880fa8e8b10043a247af847e380a3d1c23f0fa61fbc45a90c88f3f112462183da8f331de43f789748f171204420478584d21204438477f847e25d23b8d00d0c12401a3b3c2c521451d8e159873c8eb717f42fd90e88eb317f42fd828111320d0478e873e8e8b2bbc604473d83d207b418182168e6b1f445984733a04a182481647038802138438147318a820482397c40107b51cb600c82c509c603443d1887c8e4f0c7453f47218dc23ffa38ed0630dc2417a388d0a512951c3e00e81fd022610240988f7d00a51c2e00a801919b91c1e1328a4e8e0b25dc098437d86fa063a381c3bf06b2142c1ee46f785ca07b22cfc07f0106167c0b746ef88e217e2376c5b915b51b261fd850103311b0e28f83f68d63058407146ab80b611542fc848708851a9e22789de856f0ac415b80828d4717f419382c106ee08da350c323069a08d233fc447088616dc2c885728cef01fc4ac80868ceb0c2c2a085048ce710240fe8c348cdb06840d2807e8cbb09ec0f3445b869e0d3422d865c8cc30b940f3465d87420d3c1a680c100fd191e29d84fe8c7b07bc0d74639869a0d145b34637898611ca0b5c16b010d18d620089b48c4f050c2ed445b810e130c03f445588b61152312c4910a36196a2f8c40107b90d4e1a980828bbb0dbc2ee45d98bf617622eec371157d176e1a4816e8bb3145489a84d68ba7111c6628df48b9f177c2f084fe8b9717ac2f784fe8b9316f40c645b38e760e722d8c3050245169e26b85a709b516be1be81928b57123436583828b53068c0d080e08b4f163c27f45a58a2a105c0cc458d868e02122c5c25f03cd161e210838e8b0b164c39b457f85063d2a2bec29703d115ee2f1857484b73d44252425584b609541d64553850607a22a8c493088e423c221454d84ca2cd229cc033082e14641fb450f8b1e165c22245078bfa17ec20b86310bf216ec359450387fe0f7227ec23921a513de54a844689cf0f041ac83de8967163c2fc44b18aae433a257c83f085d121619582be890700cc1fb447d880207c461a445588ca17e2229cf35088d114655b84f8883714147a3854107e10f8e23a8af08727038442680e88723092413b8232871b0994559438b802e44a21c4c36f228501be001806e870f015c4d34385804624d21c1c61d22410e0600e914e86d7019c868436986e2432a1b2cf29157d0d8600f8a60823712dc08d40b5854602d21aec45f1395056e02d815a86b73c7c55f4341805a4552109c64d21b9084610983a504210cfe20c8a2a867b007c5c6433b80b62bf219bc05b22150cd63258cec866316dc2f8431f854a341a18dc60d1fe10c6602f892885ff017c71342fb8c1a38c217cc2831e6d0bde1958bea825f195409740b78c2202da081c37902050b7601984e6854301843dd429d8c423f62133c611223d090e1c085c88333188459e418780c630ca0bec375220105ee32a8b6082f3184c56c415f8892110a098c01708120efa097c067088904961d88f52823b451415e411b8bd617bc25c84fc8233120413687f6816b12d405a86ab0b65035e2c9873a81870a9414840b7804209640e040b39b7e371c23c8dc080d7179c0cf81a1073605f432c86a700d602cc0978131018618d406b80b70b96173c2d389f90716281419b873311260ea43a881a1034a067c471868d0d4216cc50040d7874617b439d9170816f067c0d086a7018618d408c806b016604bc0d18131125a14e40d288e30eb605f432c85e7032a0e6c06b838506ba27b408d80b7140a1ccc44a8785096a057c50040b782fa04643ad86a700d602cc0978131033e068c0d0892d0a72035c1c280c30c6a046c05b87fd06320e240d288e30cb2179c0ca839b048604744f5411b833e06841d185ed0afe1cec50240d7833e068435380c30c6a046403580b3025e068c098892d0a720694471875b02fa19642f3839b01ae21ec08d89eb06660a7c05b85d30afe15f450289f70cea28048bc86c2816f225c32c819f032a) (ReplayFast.packedGroup 6 0xe8c2fb839b086e01ac1f5c387065908062fb800b04b214a4100842914a908062fb83b70be6107429485e7073610a425586030c0e186c3a882010cde2f245d38c95090210041f5466f8bee0edc2f9841d22921b043488b390d2a2e12301c5f70bce12ac1db85f3083a06940cf8c9917562f3420083d387a60fac488809311ed0fae0d2819f0f6108062fb85e709560edc2f9841d17962ea464b8cbd08021204348400b801611241d183ab04ba119c337867d0cf22aca005c3b7047211242f385f70bda109c239865904b20944337867d0cf201ec0368201024a002c61d8c45016a2bcc5dc84a508f6266c12f861f0d6d02d62f381a5033e17dc01680a101460a34251400b824a06940cf86eb0c06002c52780b5051a028205ac68d0bee0edc2f9841d0016180c21385e7034a067c25286b704be0fac32187eb1182229446588c9011e02d23f5c1852292266c5e4847b19290fae00e81ef03a60fac3f58184949f109c2f385f707560e6c2518927052e07a40f790c907d61f4c3e78185107a426c509c42f1393088c451c54f062e01aa375c125003a109c2f385f70c0e186c30f84a3124e003c0188a1311461bac4e389b509be293a451c9c909ad1bae6578c79033a2f1a100c5ed0bee0edc213806d08e619e433e866f04a2096411c84490bce0e6c57788a30186080425283b11e9d080619a86b70c3a080400e8ae51602088c18b806b0a9e10bc85b88350f9620740d886eb07792c0600e87ef0fce0b243e583bd078206c4375c6eb149f452465b4201987230ec5dc82011889228e2f685f7076e109c036847304a2096411c8449034a067c58080a70146097c0178a4f18762e644518220949f00745278ae4960311242fb85ed076e109c239825904a201b457784a108ea11245808b99188a10045a74b0188ea112400e90cd08592bbe21385e7034a067c2fb83ab07360a4c5778afd8142029c01784a295df08e41d383ab15e6083c5774af3987631440ce8bb895df179c2fb842709520eac1cd8293074e0e8c5778c7d173a1e4c5de847f04da07c456e4aef95de06745d58c69127e436c4ba4aef979a2e445dd826512fe24fa572c3a707460eac1cd8b9d0f2606142e64ad995ae2f345dd826508f2266a56bc47b033a266c1318c68956708e46238ab3024a2e8c1db85f30bee1074648840107d607bc0fe911519452ace5d18c47074e0eac1078c630b9a0fec204840119462acc648437586ea0cb2569c41304292b4616582bc959b182c322418b858200c41cc837103162902091ca9d02452ace30c8642848300a41208e4903892abe2dd84da955b136c26c853b0b7e149a555c5270b4d2aa600181d703792a962a284d69547120434c41eb83d60a9c0f64aa1806a09ec0f482b507052a7e35a849d0e9d1d4e3a887530b82136a54ec5410a8e135a3e2c541021d166629d85990bf10de602b87c4831b0de4086818c95330d4439d4a9780b2092c1174a958a02135a07ec0fd001d03fe18280fe82d7016c33685f908aa05aa366c1f9080e2fda341c64b0d9a1a0a445c5fd00b21a848ab4163910207e40b1888a95270c5c15f4a8f8c32181a477c4e311dd0e2e0fc838a9507259c4d982d90f420af41618a3a850f00540f890f484ef0a1c13b45598ab23b5476785551d991566700855b0ab23d32540c2e905da063a53ec65500ce0c9c7ad4a698062041a532c64709b10906014824094c30ba40f24a378a1e28da52ec591086615d252dc0670caa08ca52cc0db0215292e172803114960af252ac679148d0e06139838094a700cc2a84a51906e204640888228ccb0b0433282be94970b9c18581068a4b1494291853d07e9291635e81e30c2e22ea521c14906f20b021c0c20307011f9605087e501491d662cd816e8703091c1c086010bfa1d62520c03105da079251fc32b00c608ba50ec3270e9d0e0612382732205014e00d815903e20e04029431f86ee0aac1d641bf840e18340e181bf00060c7c50e4a3d810212f404e8cc69477044c00980d08a3300cc28c8a39824e041a3b0c6850d020d543b044f78c0213dc2224a378a76174a518c58f0a7616dc2fc44af8ef6113c2574a2d945a0512517c161010128b61ea8f3509b128ae0a283d10a764252513c415144e18fa514cfbd04da3de2512c55910e113f60f8893f09fa0732510c40116fd22fe02b88be8acb01942b2470380361c0a50cc0131ead22d602c88b4870b188c1c2457f8ca615fa1c8c05907210d76326835c8a73186429c4a1180622cca502c1a30342038c5f0479d882e1e72501c161029105c604d854f062e05c40a84a018a9e157c81544cd87661332458c3b121811b7602d855084ef09dc1d645ab806a188445889170b560ad436e492d83e624b24fec493037127ee2628a468eb306fc0db81c0863300b418c87588b3b01642ce49f9a14a24fa3acc05f0eb127de00b8d1488a7018424a802f08a50fe61d983f8894f125425349f58586428a31ec2c30c7927ce171898893df13044f749f18c8a27be15a86d893d7193432886d893d30b6449549cba15a1daa4dfc4bd056603024d3c5c10e99159632685648b5712842569099051a0fd429e85ab0849263e26384249117006c4454959802e344a4a5c2390d09251e3bb90d692771ddc4c4493782e624da07cc11301f124d600b8778926705cc09b4565890e)) (q (ReplayFast.packedGroup 6 0x1ac631854f1e5519e61cd85e70d1a1d4431685f7011612a41d582930be60e9c0cf81a305de1abc4c58a8916922c9c0768c150df21c545a2462d874e0e8c1d5839b0d3d0aee2f385f70d1a022c25483ab07360a4c1d383a318ea2e743c9847f04da19e2065c1a503420aec06580230c591abe1d3839b05de06940cf847f0d5e32a48a08b288d3f09a413687928cf306940d1898b1226011456e466398261b7c60a40cb857606940d080cb0c5b020402b87b08c5306940cf87b50d3d0f9623c847f1785032e1d583a304ba08e400880050006001c00f86790de2032c5f78c75033e06843d88149062e088c4a687ee81970e9c1d583a3003e0b5c3148007000a19e41f5854f047209743dd801100061bc434382bb0be6179c0d2819f034217dc2f687150f6215bc06b81490b4e0c5c28082bd05b2032c300866b0c7e19041fd841d07c207bc16e80a30c5a43241f287cf13aa31f2316cbdd12ce300a1f2c3e5219223043e9847f218d032e00386070d021864316866301951bc63438b9917462e4c5ce8bab0de21c140d887d30f9e20f484d89c908611bc60d2819f08ea11fc0518b908cf3007c3dd82390be617dc21280cb0cf210245cc8b930de21c161628bac8de300448514679874e0eac10b8ba717ea313c2f983a703420e8c2f681a309fe0b5c3788cb68c531eec15d83ab074609742f983a7034a06842fb85ed0346182438b86790102007c10b842509fe0b5c0658629189e32dc5d38bf50de30b1427189a100962582314c3a707460b5c0d081a308122e645d68b930de20b145a9862912c119e61d583a304ba18243dd8239074e06841cd81a3000a1fac38288cb18fe19e4071876717cd19e63048c7b09ba19e43e982c902622e72465c23907560e8c3dd825d0c1200143f589310e09232684d8a9304451bc62718b9303fa102457386f1162123065e784e3176522be13185d6914b31943718c6a8e0b313c62981a1034622940718bdd09c61c12452c4dd0e0b1c145cc47eb8f76007462986df18a91eee11c87bb18e119e62f985ed036219e427f47bb987e24c461f8015173d1ec62f385ed0aea0faa15dc22907560e8c12e846f187e2e7c00a82ba8dd7179c0cf81a10bda15bc0a542bb845208e422483a3075609742378c8718e21dec3bc883f0fde284a03dc07b057519f624083de8b9b06940cf88d88453173411484330016195403383b3049608e4224807b001e19f401a802f00661bac45280670766003c01a80170f62429449f818718391ec60c38c188dd70eac1d3820f0a9e1bac00b87b11772300c4388173062e26d43b782370fba097c04a804700921eaa3d8c017034a067c0d189b500021f2c49f90c917763014024804b02e6233a375c54f17322e445ca801d10e20c5c3d8467d84a208e40d2819f0dd60bfc0ad82270cfa2e6400e87b08cfb005c3dd867c8dd71fac37548a5830e2e5a3f5c2390bca005c3ddc7bb002e27e23ddc63518891d163728bb08dd7019c1d9800f0a9e19543a28b9917222e845cd801d00622e540c38b970dd621c45d583170902277411b4745830e1d1460e8c23176e14d43758c09185a207c2408b4c8e8b005c03383b3001e153c33e80310dd61d140bd83170c6a2f0c4388c0a8e8b00c400b823904be089c3a287b190aa428a3a2cc45177231444578c028dd70a0c0be467d802e18d46304679858616a20bec6550bee0eac0bd817d1489173600583b70bee17b412884728453002c0358229049608e403d85cd173200745d690a305860b142d48b928b9b11240cf81a102960ecc00786790a2611d40358317002e173401a803309260fb426d867d0e061bac60786e9182d1c0e61b86e9184d1bae00b86eb178e1eec65746eb802e23ac3dd8a25198519f65dd8c05183a31945128c6e8b9b11d42e6806b002e11d418b874518c2308c5e18c9f0062302c5568a25192519e62898475034a067c15082ff0bca17343a28c608b9b17343a28c448b9b1734331c4010c05185e62a84298dce31321e9c1fd03f230e21e4c5e70bee186430b84aa843f23ac5e34201979e1b7c5e841b5834a067c1e9406d89360a4a005c00b036a01b41db8259130e10a4294807b047211242f985ed0402087c1e484f989fe13621f5c06b0be6179c0cf83a30bee0e6c1f543c9876e09644c385f30bce0e8c1cd856d065a0afc16081bb001e181c2d3810507de149a10fc90b001508061db8201043e19bc27c83c918ca1e645e343c98ef61dbc412909b07920e9c1d183ab07362ecc4ba88bc89f30e9c1d183ab073631e45f384e1138d08061db8987034a067c15082010936029c051825f0056087c33787790fde08843318c78843f17cc0d085ed034613e40714201876e261c15085f3034a067c2f683ab07360a4c3c0815b00d60c5c485866f09f608043318679043e09946308a0517361c0c602467999322eac5fc87031821198e1d383a307560e6c6398b9d180e1c0c5f3421fa1e2087a100cc6518f2227c65741b580da0edc0058259130e01ec1fc81b500160964294807b00da0edc4c38663001e077410081bb057908062148606836b002c03683b704b2261c21482010c4200d40f481b502490806005806d076e09644c3842900f6080430681bb0b52112433c9149174e100464a4679936a19be00b801b1725180e64e86df193510a62f985e7033e) (q (ReplayFast.packedGroup 6 0x28442a783a7034a067c1d185f707560e6c0d1887d18e61e4c475825b177a11ec476842b0f8620dc280909d2122042c1ed82d9039e2e74024804b11b523b60d281a1170d23ae1cd83a7074628441d5879305ba31cc473c19f0346235243ec87d05ba180a43ec62d033e068c43e88d58056041c16c81090a0201540fdc02b034a067c3c081fb014518b6508862c90fb0b740cf80b51422153c0d1887d11aa3184407850111c71b1408488d9801219b246ac54f034a06844658b87085d232e41b883f212223063be888d931244bc87b487d816a153c4468bbf034a06840d18085089210bc41a883f103a23045d9890b003e038c5dc84dd10f9230600d877a911b153c0d281a10fd62ecc0428449085e20fc4ae8b90911331841f2c3e521ed215e00e81ae8a5f17cc2fb83d70a5d002e0d281a10cda002c040452f883a14ba047c1a5033e241c0478a6a808b06940d1892113820114584484b8cde2fa2411c0b501091fae0d081a309ea274a3e1c47b103642e4215478988be1e223decbc7174a31941eb85f30bce0e9c0d2819f034217dc1d58cad1096108c10a81f9120e29ac0478b090d7212923a8c01503e2429a286c4130ec9077e0328148819706940cf81a111ce024c47140c397461d4464840b58186077c065850d03be030c02a80b48a1b00b410ec3b1141d077e06181df006a0ec40658021043a003a100c47f04d2208a0efc0c31422032c485820103be2e545da8c0d17aa302c607847b0026222442041df8196242c0618a11040217cc2f385270bee129428681df0f6b2ebc3738ba483bf142c48587b517de2ecc5f9847b03bd1ed6285811311ba087a285c50b0a2232ca286cba1178632745f68c930226143446e4201819608e43da8c731922087410087b08f6b032c48585f3018628442f3852709b6153c3da87bd0a2232a45d78bd117f611ec00990fa8f7b030c50886628f6b17cc0618a110bce149c26d854f0f6a2ed44078c0c8f6b032c48585f3018628442f3852709ae136c2fb84a50a9e13743da88dd101e1eee5d1811317dd1ed65c88a831765077e0ef806910811d463a88ca28ecf081c30d81e68ea317cc2f385f707ae101c2528423036915560d281a30076240c01c8962807706940d1803f00762352061c0c30aa91c5e25286b68e0f11243de46f1874e0eac10a45cd92ea0f968498988843b179c2f6837907d5030e0618009000a298c3d84201833e06840a4814b062e153c10e40c38186032c100854f0f620f945ce890b17ca257441f86f1085d0f960cf81a102920c5c2a780cb0472087637887bc8403067c0d0814b0f6107ee12f8b228187030c0fd80cb034a067c6488c630402087412f80a708ea2e8c60683e512162fba1f2c95d10622234654421d98ea032c85887ef12162fbc4a68ba2840331d411c81a5033e1e042e6825f08ea441c0cec19f0346427484883df03a2140449440c384022f1410e8c6304c608e41108201178a0874631826303f632442f385f7094a0e6c061819d019606940cf81a30fd21fbc84e90911312073416c8ba303f2328c19a8987075e0f94085850107ba012c02488d287cb2e8c01b90e1129a2fba100c21d03f6179c2fb84a50736030c06583e504011c160cf81a102910f9611c81a5033e06841f2847b18c225d413187ef107a1c1447988e70de210bc2a7812d0296308a382c26308f6067c0d081a305be023c4f68799018a242c5f643e584720f94378899b085a098c41b8c61213a067c0d182df07b6011c5cd43e5847206940cf81a1122623e4476826307ca1bc6224894887cb067c0d08e15062e04ac0a48c1c843b07ec2f385f7094a0e6c06180cb074e06940cf81a107460eac0d18c750f2631cc5de847b043a23e446d8021010211245a88969085a14040778837180e424408582d9039e012c5ce421d833e068c16f81a5034200840408449043a2d420cec5e70bee07ec251892707560e6c14980cb047206940d08021010211240ce83ab07360a4c2f385f709460e9c0d283a3034631d463e879318e62ef41f2826d16a2262c489821d808e2e720cec19d1932329456b8bcc833b179c2fb84a3043a067456c8bc2843b06940d18c9118c62f14240826d0f32262c4898039174507ee3d881fb019608e42f985e7034a067c0d085f70042015c4588081070e05245de8705178907ee06582390be6179c0d2819f034217dc0fd8c6318b6008402b80810e0e0e1a0fdc0cb10ae198c065890b043a0ec411c86f10c3a07ec33c871683f7032c01482390be6179c0d2819f034217dc02b8081070e0524224854f062e07ec4ba87bd0fd232a484889f28e2f015c4c3470782921c1622487c28de331f45fc879900262eaa33cc64b15d919ae0d2819f094226e2316cc6d0dbe31aa2aac5e70bda15bc1f5421d8aaa015410e42bb99021b9c63c421d84720874065890b0575155611c821d0196242c2aa83ab07361a3414981a5033e028415d4555805e0aee5c88bbd17762ecc0098706843b17dc34683b101960eac10e86790db6291c30c866b15d9087631685e70bee1a3404584a907560e6c1498239033e068c01982dd020e0b6415d82bf062e1a7c314821d21ae318c632855518dd08763ed909b043a07ea357cc6318ca155c60e469f8bce17b42b742bb85b218b4065823903660aec11087e90fde424441e82b921ae) (ReplayFast.packedGroup 6 0x67c084802b0012042c36283d700da17cc2fb83ab073610740da825f05320744329909102820464009876a82332fcc5378118828311d4508806d074e0eac48585a9041e0ae4047823503e2311c61f8229088504664258be917de057c1dd408d8346067c08586c500da061c2f985e70bda43ac4ae888103a2073c86b825f03e2096c26d84cb0aea05ec15c85a90b4d00ee2f2817d07ae17cc2fb83dd028220c40fc81f121d6074401d81fb02322574046841d0996096e626890b17e502360d2819f124a023455c41fb83f6096c5e3403b8bca0f7441881fb07ae17cc2f385210076096e475895d176500ee2f983d70bce14841ee883121d6074412f85e5028207e40fd806d0bee046401d810512ba132c20e81b504b61334008877a899701b43f58bf908fa2fd201dc5e500761dea23ec6530d510cd65cf87eb1725087e0368187172e05f40368187184e0ed40d2819f0342068c23e821f0a02042c08484d705b200ac26e8bb7066a1f7c41782c907b611d423d8c251f9e11241dd86b9183d0cd6508806d030e307444081cf21ae0cd210fc19f0346132c16c821f0012041a265c06d030e284460e81fb176e0f7441890eb02fa309c1da81411102046419ac1f1185230b460c865314d9087e0368187142230741ee88270f96067c0d182d9057a041c161800309f107ee036819f034600ac02f81fb05b2041a0bec1a3033e17cc1eb85e709961484084802b12460b64508806d09f6087c28488dd18da1e4c3b58829212211d423d8481110207446548cc10cf6097c289833502f91e4e0d281a1002a229c62a421f89f601b41ee821f106113ee3748bb089f311f40368187034a0684453866d183208e43c9447d80da061c0d281a1002a229c60c421f834a0684374877b002a229c62b419d80060512061c47518b901b627c84fb00da01ac0cf81a3142211f40028009020e0b6415c85a900aa030c63a8c4718c62fbc5e280191275030e23e805500da067c002806b0346002408382b90b5204242808a1109f20e9c1d183ab0736067461c8c6d117a2eec00c913d18c20b74061419d88fa0014036806b033e068c0048107057216a427c819d043e30ec00c8be4843f13e423e800500da01ac0cf81a30012041c15c85a900aa067410f878185b20c5c1f2421f977200645d9419d88fa0154036819f00d6068c004810705b204242808a1109f20c5c10f82dd0fb61e040ce8bb90a322e423c0d13d1779087e15d8897043d14660f88af689f3284427d80b511121f0c3c085f3033e06840368889029614641eb890b0bce17b40d1810909f21482444c4fb016a01b403583a7033e0eac0d180050012041c15c81c5037a183410a451989f602d41d383ab0a32222410a80210379222627d80b50c1a00840e247db98e622245e1451980da01ac1cd84fb12161e042f985e7074e067c2fb85ed0756068c15c810b020e146427f802b094a32445e18c2309b20a44314855719251e0627d80b500da01ac0cf81a30052184c0e282b911b2041a0cec47b04c643dc0ce87e888570e9c1d5803104290f4e21583d318cd19ee64a8cb90a1232b227dc05b08fb01b4035819f073606841d1814b065910ae0f881f9189d030e3738c6480db06940cf83ab07362844061842b005601843c0806d014510ae0618a1107460e6c21584cb05ba15b419682c105b219ec3ed84fb0012000c082847c89f72844061842b09960b742b6839b07460cb416082d90cf61f6c27d88d5172206940d088eb1766004c42e84010d722efa475c90b0fd62ee45108bbe91ab10ac3ed84fb1422030c26582dd0ada0e6c1d1832d05820b6433d83b30d7615b41cd83a3065a0b0416c8011034a067c0d1877910ba21043ef81d1039e26240498091173a012c46747db89f610ac50880c309960b742b6839b07460cb416082d90cf60eac1488bbb18b63074637831d0fb604141d986bb063a004446a88e3a1e2306a46ac011034a067c46a88f50126210246ac011012221023edc1a5033e2cac553808d123913ee50880c30856132c0cf82dd0ada0e6c1d1832d05820b6433d81a30a021b14084800908fa13ea33dcc730cf62f0c64f831d111111f62b6839b07460cb415f81a503421f6c5ce86b909ae137416185f318e211f461d890b0b4d1f6e2b6839b07460cb416082d9034a06843ed86b900162efa43ec90b0fd62ee423e8bbe8fb7098c4c487db213621f227dc1a503421ae40058c5e8857068c0cf842b0a02042401980090d8a030c46a84fa91bb2f442848bc291ab06940d086b9001632342848c8490fb42c433644fb834a068435c800b191110ae0cf81a30856000c08382d90be6030c50881a5034217b435c801f004213ec45283ab074e083c008839b0522235415d887d17e631340f888dd04c62f1a46ec1a103462b7c4af80c9141523565d28b9d10fb1b9c49d8bd08f2707c40d5442b87560e6c508829101860ecc2f985e7034a067c0d085f70346248c02d86b90102003c0058433006604146388c5f177e2e7c20e88dd04c606d402389148187179c2f6856f1422067c0d182dd0856324463188d5033e284416e842b1922318c63a80b507560e6c0d18291178a1e4c28084d110fa041c16c89890fbe20bc1ee83fb178a32445d180c30be2321c011876490fb02d400487c3800619b23c9c19f0346238a215c2dd016a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x271a0d5c42f194d057e2f985e7033e17dc1c3412f801a1dcc3dc812e82b706940d080850102016405a4141913e09943b58317215d04ce18b90f8825f05cc09988a3026902362f381a5033e06842f68141039a07dc094812f02be15d4035808500b2094404682270022000c00f80a10bce17b40948575001a056c0ca8173043e1dac26d84d91e32140426e80f7138e1eec227855b197d06565e2855b17a5056e0068871178a12bc5e5412f832a07340fb8129001a06ac097854f1f9e019c0a081a503420214453808d002221c40da8003002208e4851800105861f2c15f81ad044e07bc0ad8b91070a24fc5e48bbb079207a20d5c5e7034a06841d185ed07360cb40d5808507d60de400582bf047227d461d41f7832a096c0fb86f284b707340d281a102be061c612808500b20944046826f0022000c5cb84e5112a277c30c8c28843f003410f8ca103f632d210fc00d10e228942ab8caa83f7156c43841f7830e01b415d41198bce0e8c2f6839b025615cc08c41f580c244420efc54f10e1073664786e1191506560a08219035606520dacbb917320a842978c448357179c0d281a10bda00441f58379010106560d281a1010a08e453f417d84d243e20afc1a50342208a0abc6190d0e2c820a0c5e70bda0c5c0358379028105563258f4e82830c5c0d082bf034a050209ac173026905060658080825701ac2f3819f034217b42b981df0add0466097832c811b06940d0808c801b00ec3314007801a001c336410b8762194c7a740cb874e0e8c5b1408f8c122c32036c19f034201b2046c081045219b2005c1a503420084453800a8117229c05a406d8ada01940a54045804e16a2020c4f509ad00ee01d8baf00761d1201ec2b90b5100ee01e803b142201b40c385e7034a067c0d085ed0346011460e80410092012c04688cd119e0b740968c6111be100462f86b90ae90106508803d008a022c452803b14220b743f58040811700ec1d58a11074e023c107808b007a011461c8be10196031c85340cb8076022c508806d030e30742f381a5033e06842f681a3127a04b44b885730aea0b7435c804198c2100462f403d8076284403683a7034a0eac0d180150082004c01e804311a2032c485820e808b0114085803b142201b40c385e7034a17dc1d5839b03460b746118535080e239c60f8c29176e11f461684ab05321204136898b008e244a085c04500da061c381408b834a06840d188e5008e24ba022c04505ba02340cf81a30066022a046c03b00da061c2f381a5033e06842f681a30092012c46688cf025a15cc46f4045807601b40c385e7034a067c0d085ed03460114046804903ee012c0fc81f5119a233c096812b11be235c2b98a1d11c216d41b6810b114e3112085c7570076065420084050806042c08c8be91802132c3a08bfa8217055c0aa874a811b284403683a7034a06841d5808d114e083a046c045007601b40c385e7074e06940cf81a1074617b41d5839b011a2394478812b025a241448685750caa2874487808f188a315462c840708021d046278c3f0d523142047c06d034a0684453408d807601b40d2819f0342068c023893d114e31144e588e722a1011601d81f1075628441d381a7041e01b40c385e7034a067c0d085ed011a011c47288f10ef204b4022890c811b01b40c385e7033e06842f681a3125e24f43bc812d12e201162ba865500ce01b43e987df039e073416c825f046608e458c81aa807701b40d281a100760234022890b00b2007c2d480810cda0b0c11c82510a521c040198c45002a428a045c141020d0116046803b142201b40d281a1114e01640858c61188a07c400a815f076a023c007802b1786022c022408f8be617dc011840c81170ed403681a50342229c6228059001e19b4082823913ea0af2022c08b011a01b40d281a1114e00ec6228a1118c207c41d583a7041e016436284db09ae02043af80b1011e01120afca1118c217cc2f3819f0346248c0a0c2d915ed042e0368059034a0684453808d14220ec4019800f0022008c0858c6d17f632340298c54821701b402c81a3033e00cc1d8800f0046004408382d905ba06940d088a7011a28441d383a307560e6c08588bd0a32032a085c10b18be146461f410b8852042c2708c6500a7014c000410b913a0efa046c03b17420b743da403b80da17cc2f381a5033e06840d1803b05b2248c085808d0282229c5cc41418032007419a410b833e068c01d82d9021614041ee88310be6179c491877b00da005400980170196046648587eb187d032e0d281a1114e2f72046c19f034600ec16c810b0a02217201dc62d0bca05f403681870bce067c2f681a300761404362810b021200ac0468bc709b6135c26e80cb1766004c3b59091110207440e78bc904be07bc0f88bb90aea18340e182b902f5032e2d482c310f902360d1819f00761404084802b0012179410f817d14220f5c2f985f707560e6c046883107b611d423d84810232032c0a0829902be1ef42158423099607e4047415f88fa01b20a0c17d07ae01b40c385f30bce17dc2f681b50846188c2658573195e285465040cb88ee16b40d1819f0bce06940ca839b00261de43ef81d1039e097c130826b012602440fb80cb119e1d3c0ab81550a6223fc3ab874a82331794508817d00761404046883107b611ec23a88250346) (ReplayFast.packedGroup 6 0x2e1828126800f001c0d081a50d72002c02b802300fe061c05a408b88f610c2035c77b10620f62023cf5f01e9011630c911a807b184c610403b8c1e2c4a006c76f1072200a005c0450c061bcc2f385ed019215d42f9803b008a149c03584db001a142c18b800b033e068c10f804713c22b3c04880ed16be0ae401e4047819201142f385ed0aea17cc01d8527073601ac26d83170016087c006850b0f620e9c0d2819f0342068c0ca82ff05de011c49c8a34808f032402285e70bda15d42f9803b0a4e0e6c03584db062e002c10f81950f6206940cf82ff0d5e0e9c177800d0a16068c096808b1536254447d804705c62eba048c39b0bce17b4064857500d61ec42f9803b008a149c00683a7034a067c0d081a313c22b3c52b80ed16be0bbc15c82ff16aa031c5d9408d8c1e117c384800507a1022e005800d0a162172022c007075e179c2f680450c26022c303808d00d6024444184370ae9024600380450052023403583a7073600ec309808b05820bbc1d786070662066414e83c30876056a046c007075e0114309808b0c0e00a42f983a70bee0eac04681c10e2a0244569821502f218fc4f586690db2194c3d84091808a001c30983af0116181c046886b07360ae41d18091157d022e00380450c2600a41d381a50c420eac30c82150382068404580c9800e06840d286b8812308b4196408d87460e6c115832c808b001c01d85f30bce0e9c1d580450a46023410780cb01920244006408d811a179c01d85f3008a148c00381a5075e067c2fb83ab05fe188401a8199053a268c39e8283095219542ea81188197179c01d85f30a46001c1d383ab07360bbc10780cb019303343058413019103361e98ba7173207cc5cd408d808a0232065c00d033e068c58b4091812203cc07887aa812300340cf81a312de03b4539408d87460e6c196812a808b001c3f583a707460b5c01d83a707460e6c15f82bd065a0bbc01a804480f718644be404988be19343404045800e0ebc0d281a10d72008c02c866d00f6056a01ec045000d002e01e8049000e06840d286b90022179c0cf85f7025e0334035800b00b20bfc33680cb044e055c55f84a50c5202343f58559002a02420abc12f019a01ac00882b90b52055a097c049000e00440d081a50d72056c2378057030e2d6a066c0070342069435c85e70bda15c43f58156807b00f40ab408d8092001c0d081a50d720e9c1d183ab0736023400c8c471832156c62c408d97de2f5c2ad8c00807b004400580590cda023400381a1034a1ae42f385ed0fd605ac2b8806b044e024400885e70bda001c0d081a50d72002c02c816b0fd615c4035803d00920e9c1d5820f019a1552048c5e70bda001c0d081a50d7215c40358317001a067c5d18ba5172e05cc2ab8a8d11fa02442ae40cd819a002c00682e30f262eba066c049187200545cd400b8022012400381a1034a1ae40ad846f07560e8c12e800a811b0124066812f011905ae0b58006825f001c0d081a50d7201540ab812f02d71fac375412f8022001c0d081a50d72056c024846f00aa2d6c3358289033e029c2f385ed0aea04bc30b80150f69055e0248157173200645c9415780920e9c1d183ab073600540098804825f00ec55640cd8092001c00881a1034a1ae40ad846f0bce17b406580550cda2d6c066822700d61c142ba40cd8bce06940cf85f715f9032e024808d977200545c8406d88fe10b2024c0070342069435c8011114e02d4005c8b70f61001e024800b074e0e6c0d5803b0c420bbc15e800700ca02340e68229019619b2005c00700920194036808d039a08a422485f30bce067c0d085f7030e04ac0a583170866119c0ab866d001619bc00189b507f60fd40b58185080229fc5d4823f1731032630c803b0be6179c1d383ab0e2a148c3228199041d0126003808d039a08a422485f30bce17dc0ab804917ae210c6174049839a001c2fb808d00b617cc11485e702ae19bc0d582a1089226d41fd876b1e321dbc3ee89c70cda000c00680c9112a03345fa8bb30c3205cc1fa804908ea011c04b40cd87f60034089804902e60332024c3fb001a06940cf81a301ee233c280804907ee06643d586190de1033626e8007054202340668bc909b2186421983f48193023422480070be6073411485e70bee055c33781ab0542271c26e876b1e3200345c98b9109c205cc0978ba501922a5407b41ab800e02340e68229089217cc2f385f700b6055c336800b0cde05ac29789c71726138c5d6416b97da2e840b58c44819f044c4d987a1019d05ae0e6808d08920034089852f0e5a326a0abc01f02d5001e0da81570be617b400384ff039a19bc04684490bce210c4e384df17e6057e2ba84d882af06842f6808d02be06940e68229116e032c2a781b50be613fc3378449001a1a7c26b82bd0a020b640ab8967219e2e8a0abc1b5000e1b846004007835617b42fb808d00ae11cc0d6819f0342052418b81a5039a08a445b8003036a19bc00384490bce07dc5d18c750a5e22544da90f91922328c1fd825f02ad07de0d5815f0a9e0234224842f039a06d433790cc82af02840ab41ad830e06ae04681b5039a19bc224876f107206b426e8ca7185e06ac258854f09b232c20d6c1b5039a19bc0d6808c836b07340da801d002e242c5cc41b5811a073400f81a303421f2407141ad8892)) (q (ReplayFast.packedGroup 6 0x5ba409cd850dbe360a408c5bf0b821aca235c46b0105201e25d84a89007200c6db4805856603d229ec53d098e0462401c2651b551e0e66986df19a90a4e1d0829282b70dc40ad4403855a287a1f5c3eb0f06100a03ec07d02911fae2c885b702310b7e16f88db119e024c46947e98f0234e40f98d188fb71bc43ecc56902311f0e41f877d106a1f2c11f891a8d4316dc29385e90ae908de329830105721a8413b8236846b018c19588a909f208d2290c52109ad14c63bd885d104a14c21d6c26d07591ef623f89d11e551eee030802f03ed1ede43f826910221fa23dace890dc23a120cac6111032065457f47b1865615ba2a2cc09002e425a20cc54508311eae0178a5e892f178c32884968f4b20943ea881f21221e760e78b1f10ad033e00980ce8f2700d431081e88f13058445b44918ada01942208491090e136426d814b0a76166c08c43118c32104c305863f0a8a0c4205ac481000a19343c4845f07f602d4884437d8e461a62051c0a306fa02922a5c269132a279c2a5478383e207f470c4497892e43a23c0cd091e7607e478d43eb99c20fac66c47659a7a33942718d708e8f0db43a3435b88d20d6a3afc03105da0d123abc15707a11d2622b81188dd71bac53b474583e60b82216c2b5041d0d1621682bc8193121c06441ed83d607b48a283448e5b182c1e4470582c22832381c51f00661bce00584d68de3136c26c86ef8a361bb62788118878f0f1c1f846eb85a6048e09182bc8dd302048ae80828dcf19444fe861d00120fc422384428dbb1b9469846c580521432361c4b9098e028a281c3ff0a62140a35fc4c106b51abe87e80f68d5714f426b46a9a1be118402d869f8bfa110a027d14b009d1a06015879a87a712741e9467b82b21e9233ac2bf0f020af2337c2d907c919b667f844f1a0505a60b48392862717e4336801104a7170c169865b057e0af41c9836f06920c4c2f68253037919b600e865f802e197a335c1732225198e17283928cbf34543708d108cb70b4c39546378dbe18b63728d788c53353c3708d4a8c2f34b436f8d2e8c0703d405f807e8bf3005c00d8ce9002e006c36f8ce688cf192c23345f780aa26da2f9c677018217ac0b744678c222bc42338259066e126c21086848be303d40da820d038117b6177820301e9179e1cc82e90429179637486e7211517767fc86e11fe9175624088908ba7320c07a45c385ca2b422d8c2cb02b516b64098f2a8a93136c2a3c4d701aa3d842dc858f226a04620e2c5490e29070e1d88a8e82470dbc0e281c30606067a057c1230a8e16c405745a99a82167636f8d3e8b33006c722456f857e15bc160458d8b862c922b8c99509021f622b7c30102f62d9c6f2815a8acb18845e045598ab20ffc519455992d63bda1acc5f106b23022170c2e1035d0dce2fe89c50575052e0a58373029d155602b801f02c2216445883730295154626383f08a73007c0b08521170514d635b837f0be914c62808a6f077d14be0f98856877b0f6c62583bc8a33000c28c42dd8ada0b7426d450b8a3e142a294c5631389148e66486368197032c26d45218cea038a16ec5fd0ada019416e451982c228f2285c4db0066032a284c5b900061d7c1e784b9094a141e26b856102ad13ee26d82dd85ba136227cc2bf1616056a27bc2b5060603d2272c4c701810406080894e89bf0024001808689970e541d08296896716e4254437f86fe1d3a258c4f109b112be21f84410bfa00141ea43118c16143486c899d00060c4429f8982893f0ad431d90b2883310643b2448d883a127c32d4477803e42821b9c373032511560c08754888f165c25f811881e70d242c640ef888e03bc4b780f312c503be07680ef15f1111e539893d01e2299a21dc26d04ca36c2216c1ed03d645141608345868a0dc407a442b87aa1e1c3ad442989da0462206c5fd0c022602202c47904ca43ba201cdfb03f238121f5c1f319b50f6620a811887a7123408c43cb803a00647e084f51c5906360c681908793009c27a8006877716e432d429d8c420a747b085b902310eb64cf81731c5104be2dc858f09da08ac08c812f1325002e084810f0a8e002a1d5c0330d850e9e30c80330272192428f85390b720e147b0856302310e8e2de85c309b50e6e1248273045d0e2623f8a5108610e1626b86ed09b50dae227865f1635001e00384d686d30b0415e85dd068a03d2003c00714590d9600388b884ef001c13b435b800e28aa19ac0070b310c7e003831e85bb001c51b42bb800e174a150c00709ed0906003824084eb001c529426f800e1e72135c0070ddd0986003856484b7001c45f4255800e22d2128c0070b3908b6003884c82db001c0b6422b800e21e2114c00708a9089e00386aa8443001c283421f800e1b720fbc0070aa107360038254836b001c89641ad800e0e220d5c00704e906960038f348347001c76541a1800e0daa0cfc0071c9106560038368830f001c8734185800e0d6a0b5c00706c9056e00387b682af001c3c1412f800e201a096c0070e9104ae0038a168233001c2fc40f5800e0eb2066cf2f0dbe3cc2065c0070bf603542dc8f6109ae176425940c988ae032c0028442818f001c06380cb132e011400480c88197103c22b844307a2002450340c99462111a063c0050796110a05ac86921361204134869704421afc4a540918212) (q (ReplayFast.packedGroup 6 0xa444298fb9072e0dc418e850516dd14962498651087e110c00489fd0b6e187407585248ff30b8c0b147e396ba3a4a3f0ce390f4b1b7c71b479f85c624aa3cec01d002e342a3b8c1f10f01106e185841a843f00cc10f41f7800a000c0fb4417882e04620cec4930ca220442dd89fd00122852063c4930826182c063819d132d031e3288493018d080e101820501e90bce1e082f310420b0c464473391a23d92287ce9b0dbe3a72283c5fd1ea2128c287850709b1143e287854302311b261d188148c6b379c50e82c08b8b17f42fd86b522a617143a74557925626f443842318bfa0c8c118427384e60c8c07a41b1847e25fc0d84253804a094a14ec0350539140e15f83018582199418084fd872a0b5a279c5670ac210a426b40e585a213cc07244e190fa22b44b944cf80ce13ea229c1ef214d0c660f9801d0f3a1e94170c8310a05072e0f982e305c103566f480d4830f17f42fd80f50f1209ec0f484f7153d035687680d482d70b448ad4137890221d443f40cb863a21c2061c6e1008f030c3fc8187110a011c399847b0ffe1dc400e90fb0a9e061c44280470e66030c3fc847b0ffe1dc400e88410a02133c26d87e0808f061c44287ff0ee20074023803511e620040f884fd0396011e2fe85fb08a62004023888700b205ac13f82731116234c08e4047808e23cc2298801030e22143ff8771003a17fc2fd811d11d60b6440680cb0ffa1c6444f87e2819713843ff8771003a013c48c90f8808f23cc2298801030e22143ff8771003a17fc12f8abf0f260b640f788eb101a032c3f187190ffa044c4d9800121fa056402340cb88a62004475880d04be2afc16c80c30ff2061c44287ff0ee2007449581730ee624c428087b90436032c18c813689fb221c131877921f21f4c18b8855035d13863ff85fd09fa221c02c88f313221f4c3ef84e111c913f60c388850ffe1dc400e84e11002235c47944e181861fe43ff8771003a17ec01a89de8633155c3f041cb80121ffc3b8801d006a23cc40087790fa6072a0d4ca71138d061e0c38453100200b447980c30ff21ffc3b8801d0bf618d44ef8732830f23cc0c387330ee210042298801005a17fc02a800f003e1ff418c88870ffe0074475880d009e00044988159035228620c3c453100200b42ff8055001e007c3fe88f30632221c3ff8771003a17ec0c3880d00020564027811d12620b640d489670d922862027c449003a428c45280cf04720ee40a9804f015a02120c3c18708a7114c47941cb8ffe07c43b8801d0bfa24fc0d78239058608cc12f82bd05b21ddc0e544538ffe1dc40f8801d077b00043b587cb212223d40d7418791d62002061c3bd110e23b441287ff0ee200742ff88f308a6200406187e1030e1ccc2008635077e11242708fcf0ffa11d4427880d00621c020c3c3bd110e0c6444285ff006a1e7c38087fc81870ef44438319110a23b441288310ffe1dc400e80c30e6600d43cf85d9030e1ff2061c4010c6a0efc22484dd1f9e030c26b445391e61ffc1de888700ce1dc400e85fd00021dac3e5909109f904ce13187790fbe074416c813305810ef6479805b08a622143ff8771003a0ef440088d783e21c1a1dec453110a17fc1de8733006a003c3cf801f0ff91e7e01a88ed104a1ffc3b8801d0f3e1f8427083bf07f6235c473819905b2203428089668f3f0b7428580cb0fc62034357c5010d5d0ef6476882510621ffc3b8801d0bfa10041de445391da209441887ff0ee217f42fd845300c21ccc200879f17b11e7687587d50f3923d658f81ce91e7358c3048d6a91db1ffc3b8801d0ef523ae01888e785da235a472c4fd100123862fe80630d4608d20f6c02d03d9237e00e88dd8ede1dec41c88db904a2a1a46cc02308d20f3a46bc5fb068915062a087ea8987130c3f548838606220a45ec3991179146628c871891ab015c501470784c6272a1b4c403057908c6118812d057d01fe03f808104721c1a0f5c47f04d243ba08ec03503d604741b448d385ca03d224cc499023123463728f66919f104428a83f68d5f05cc08986af136523364b38d76917f269404c48bd85661f9245cc893134a2c1a187c30f228d22d6265873c88db11b41e748ab802a33c22a5c47f0a9522964d987a11475228e0b28472913f24dc3b5489d8dca3d12322c64513de18fa401c9f10c7d148629088031b411486514826304d23e321b9c52101d1061e065851b0bf6019c0c38373090e225e2b08118911316fc70b4883854e074c107448d854a0aa42cf40b1888e0f0c058802f09190a762c79135053922061038bc08247048c15f487d83fa00540d7448d8bc612320c5c2eb0315213642682bc8a8b10042a246e789261b9a2f6c3030bd918d600b86348a33015c28c45ad88fe16b22d1c02f0b4521e60048a3c8bcf0e5c2f3429d806a0a72435c3291485090630982408f13187c55044038612100a3a3c5b50e8d1b8e00f87888bcb1b8c2f2439b80b20e6a024c60f0091216630e89da90af16e452e47ab8646320a24fc4a10f55111e2a184468723194c1c84221882a0882237c46f04b2099c01e80290c261e1c0bc912b073a1a24325849e909b00ac26b913714b1013e00d8113009d212e1d788aa8d770ecc35d48298caa2d72411c2950552340414c481f842e08441818abe8907187424145c18b7e170435e416f8742) (ReplayFast.packedGroup 6 0x8c617482e5006a0a0c2a98231030d05a600f82d102d11f666fc89671a091eee05e80a28f4700d43d147ad80e20c8c117479d823210541fb478183fa429a3b8c3ff07b70f6c1b1882b09ba20e44c684d88ecf232c2184761937a206a3abce6f0dc239aa3a4c7a706590e4602c839111161a8c07a4737880228622a6c7770a991cd678886e11e191c8677f86e11df51b4e77486e11dc91aae00f88b08cd31aac76e452d8da21baa1d7c4110a59093e2ec83af0a3e093c09c452d804e13d42e884d70d42145c28e85750bd6332421183ce8823176427a85d11992135c28d8574879b25f4209860b0cd21b4c208856b07990c464ce852d062226ea376c3af0c1e2c3201dc3af00751bae78b86e78dc23c4a368c6df0dca3c52360c63f1de519ee11f844f003a1f0c54282f287ef00bc33d83f68d7b0b0c85346ab8dbe3b6a31fc6df1de104360838abd021910b63058acd085a18fa34fc0250dd51a163d680f88cff1cd451d431b8802223a0adc76702b60c6a1b3c4dd06cd04c60988867108d19ee11583f48a8f147c01985470c9119c62e78ada841303d410482ee816702cc338903f08f6408a338c48108fe40722e4c1131c4108ae28a822a831b0634084406b88f601aa090ca9d0241161639b8585096116c64e685b08b7b00cc28f83f30c92103c2de86ed09ad14d628f803301210c160938121060a438a0dcc49d0371141e29a89ce8193103c24380c90b921812278c36f06590d5601186e885270dc4149832c86770ddc0f1421380b61ba2046c4bb098a0232020c0270081055e01180868083010427a8157079d0126307864d0092084c1aa86848577016c278850709ea0aec2b986e9098e12f434f83d0857713b427884db05760cec0ab86058bfa0f42283c56d05ba136c3ab833a87ab0f3c1ea84b90a0d126632687608917122c24c435586aa035a2ecc041004e104427a851b0a3e0f3c20783e107ce1bc408c8595018d17260018005088618041fa449180ca15b45be84410c0a12422cbc5430d5516462b084b089131f5443e429189e210e408c829109b511163288443088a122421c400b8066002c2de86488ad713c437787db070a0fc2208c4ed08220f341e780030bb1043e2b5912281230244087453d8c261fd2259c5bf097e0f0c20887d909a5093e29e84f50b2216e41274483890612cc32444298b2e10a22dfc5910b2e134a2d7c4db09ae15a4214402b814a029c0158a23031d15ce27684388ad71804253453d89ea134a20cc9830836000c20c45358006260a257c28303cd125e28a8228887f40c481b86c12051105e28a851b082e12bc21f85fd092d12be28a84870dde10e426c44978a36145420b843f0c0212bc2078497133112be28d8515082e1bbc21c84ae887f032421c843e8a57103c0bc452580461aea268c41500c210e408c8cc90881130601086ba833f067c2b74491892a12420d0c061005e028c29e83f4833f16841918327033e068224bc00307a1124e234817888db008c278846c88c713c44aa445d81f219ec50c4451847e44320a2c40f028a0f34001845088b30c3429f4451896e266220dc6190826182c401441788ba1d22130c0650696193403282610885078618e8c1b03c224ca1a5c64d08c611643f582ba853b182430c86d313010a462db85bf087d09d61fd8b0e84ab20fc46d422d8c42135c14e84da843f18647b0841707ed07de87588c0833b01942b682a080fb179403e416d8fd21e043b881fd1f1103a66bf8013199d038e73f8cf103f23a52063c0e90836038a03ec493045a016c063821f076e124c30e86510886164422884930ca2110c2c8821f0c3a0ecc148807d04aa0d2c328861d033a1b442498443098205b40fb87bb07e216dc33f854104de1ac41ca839706522ba212ac2910ca218741d9852a80fb0a4403e8255092d01f624986510886164413a821f0f7615cc45485af00f9125e063821f0f3a124c3288443089218742db83f107f626d21a5c2210c0d0956306825485230a44249865108861644224816d018e087c30e87bb07660d2c7cc8dc320b213443f785251fae125c3d88572892f16ec24b452584c6224c87b8f59062e181c53b87f71086391a268c0c7043e24d46ac434b843e0d2c6ae86e11ab50d2e06386510926110c22488948523124c3288443076606743388154833b124c30e86510d6e17d40ce837e84df1d3c14886bc818f031c10fc21f0926187455b826f001228542b384d10dcd087e249861d0ca2087c2f1834b14be002429284428697178c249861d0ca20d2a10fc21f09b110e62b38896843f159c2b08438818f031c2498651043e1f8a063c49315e2031a21cc1190a2a135a137c4930c3a19441fa89fd0a361344223843e818f031c249865104de016c221434b898a14d2137c4930c3a19441a589fd07e2002425f8a150ace09bc21c434b89261874328851b0a2a0d2c52f8009142a1fac292c4c10a690d2e28d81a5088e1362063c493018e08b602d8a14818f1494249861d0ca208b42b5834b0192031c21cd0e906fe1d3c35b839914990d2e390900080fb10e45c5832b00f908b624985250b2208b421c854f01d6187432887bb0cfe17242b983f10bc216ec35e85f5092e1b4406382210c763bb46d990011f0e34dc0b987fd06961fd479c801503e229e453d871f10e11ff66d9817301d6)))) (q (q (ReplayFast.packedGroup 6 0x265c20a811919920cd407f830d03a503fe2ad80350c4208641da815501fd0a5e6cf892b1cf503fe07f838882ab055431d86d50af905560e6839c81ff0c742ad80350c4208642138657038618bc31881e904be132c14b82a518360cb43f7836b107a3da47958d9a81870d942968621006a0d1416c822d0a2a14043af83b501fe171c352869d08ea0f841e988650f8611b431980c302a91a9675a892b1b9918ce31086330f4637144858eac8d3b188401a834505ca0ba42e3878901ea0fd41b2852d01fe0354116851b0a2a1cf412f869d133200ec37781190eb6255234ec3fb01fe08b428a86210ebe109c21285eb0aee136426e85cb05a20afc18b82250fde0b24447900b0c6736d44858e948b8f0d94213852d01fe08b428d82190c66382c25491331f0a12ec3108035068a0ba416c822d0a021d7c2d985c7122516ce34e84cb052e0a942d9469d8f26207c1d082ad0b6518ce1b2852d01fe188401a834505d20b6411685150a021d7c10c84270b26171e1d789208b27171c48943358b260cd426c45c7884a17ac3198793103e0ab41d085c68c6710942f584cb052e0a942e3c73b22b103fe01a8621068a0354116851501fe134e18681d307c20e0c35289d887070f843108793070618cc34d81248707103435a41d3806a18841fa81d30c6218ec092869d03d1074e01a8621070617d40e985fd0c8103fe3108035068a08b428d8515084e159426983e1095244cc25d857709b203fc3108035068a0ba4172822d0a2a1d7c18684ff071e08241688aea89a7109c2b28621006a08b428d85150a020fd420a8119068a0b643af84d306c2171c4958cd712ce361a2e3cec50dbe3b1a2cccec11256375a269c3fb068a0b643af8361063a156c26981eb0dca363c66a89671b09134e26985991b1633444b38d808b3307ec6f18ebd12ee1662269cd3d1c6a259c74c436586ca1ccc01a85c7132e134a2e3c621006a0d1417482e5045a3b2428d85150ebe109c1f085c709760b64280830d071e08240b584f90a6b1b9436f8f7489f339e468989671c190e266cb8f3f1e8609a41c444d38c4200d41a282e905ca08b4764851b0a2a14043af83f507f6105408c84d30ac6136426e859b029a0c5c192820903d2097c11287ef05920efc7388d09150637fa1b2c621006a0d1416c822d0a2a14043af853509f20d943ed84b70bb224821b2c22d0c4214543af8219084e0d94482c90507a50d961168621006a0d1428d913309523e1425d82e9006a18844898915057e2a641ce8365025a1e4a27cc535006a18841a2822d0a2a086421383f5123610944c784bf098a13e448c492192421b9475a8d6712ce394a490ceb31ca2259c6b2491d9d5e35844b38e4c89f30ba417280350f120e0c0d680f509f20afc1a78084923708b428a80350c4226643edc7db0ac61bc248cc2e9006a188448984250bd612fc2628915057e2a648ac836508061e4a48ac2e5064a06b439d839d055a0a940f449138c2a244632b81248a6b188401a822d0a3614543af853507ea243e20a890502311f4e3728dba8a6b188401a834505d20b941168ec90a3614543af842707c2171c4eb85348b8f12a408c89ab0ac606b407a8167029914d623a84bb071e07bc104832522b60b0c1a781af029a1f4c2a790c6896712cc4198f6d0f6e3da2259cf3f0f6e3d0a095c0330a3e233c25985d90a6a171c095490d9f5a242c6d249079f4e242c6d1471988fe1eda2b2c0350c42241a269c3b50e31082e38a89d704161592258cda90dca369a0a5c1190ac6134c2cd814a86ff0dfc367828902310dfe20686b706fe1aca095c12b0ac612c2485c31d03f5241e4d189970a3612a425d8310920b015c2d1c5df051305942b1814a80e30ec42d184a100be0a2401780a500e208ca026c1130099240e58582d691ff33cc36f8cf491fb165c4c7851b014523ee4768d7291f341bc36f906c91ef3a9447ac6df1d4523ce36f8ea88f7f0ec40aa479d803a005469a444d9fbe1b7c7ee440b8032005466f415d8c32146c3ce40d385c6259a068c77b0ee6428c4e38779104a1e8411e844d08961f4c44780d101a614dc0ae87bf081523b636f8d7091cf3f2436f8fca8eab1d547df48e593e6424c3bf48db9f762c1a46bc401002a1dec42e88250a0229bc18d43db88f20f6a469c019199523463bb90aa9193363c36f8d8c9183374436f8dce915f35b446e8d40915b273c0018996913f04bc0224451a0221b7c80943ad88fe0eb21f5c0150032071c67183eb08a10a1e1318286912f18240e147558dbe3f02205c7510a5e102a22acf410dbe3d0a03cc75500f2115244aceeb00fa3bba446cee100fa3b8a40ac2e3128d0a1e40a8286910f3c9c03e8f2c83230e5c0c8416f998e05bc060470b803a1c2a442c01519d121d600e813290cf1a1c80748559b721b7c6dd4853802a07c43bc87df039e213e16c82bd05861d42424c7ef0fbe2232411c8230465211e11f88ae9083007c35d482183e61c1a40ac2c30ce9204613683888a9b00542a6480d8dca3bfa401cd950dbe364a3fbc4d70fee1362400c40107b5085e10b81e68b8b3cf42e247ff8a2244f2186c71513ae0c3415e47fd89ea135c2e887f78a02153c85f47f58a9e17423f6c2c511491fa600c88488fc73c4c6fc823f0fd91d8e01682791351154e4de843085ff0bfc14087630681) (ReplayFast.packedGroup 6 0x12ce17282e912ae06b42e944b191ba0dae18f8365a1060cfe370907e863f1b9436f908086031b7c7c7400d89b6135c2d3854f001a2ada0f4c61d09b6135c0f4858f09da0f4a0f4c4db09ae0fc42c78569156e07a408c427f84d2392a105c6530461080626b887707e1002e28f84d70c922b6c1d7800a83d3103c2d341d5865612140ed866516160ddc54b81d4837f06647d986e11f5d0666372830082f30cac3328a2311a904be0cc8e0b0a2a0f4a048c3c9025e13b42de809081ff008453140c3818603fc30686190762081c2d2803506ca07a42e18607041609fc32081bf059e0c7a07fc201018603fc30c842702f20cfc14e41798cb2030c07f829d0c1a18640bc420181fe030c21383b106d60864258868709663684100877b10dd12ce1e6823484033e4c7c882011f1912c630c860d0762181c7c58657067f104c01486c5067e15ac367823486d7186421383b10962023c343836b1ef112c630c860d0762181c7bf8f8b0ca605e6209802902f20cfc080c30d0c8903fe46e80c3020218642a3877b10de3a0430683b10c0e192c7418d891d123a1c10080fe8203237406181010ee61e8430683b109721a1c258860d0d3e1dbc3ee87730f421dec41f82670042096416182cf096609a423f8bff00da02642a78449015a136409f8759010912ce68e8fa90966387225cc69f1a36386c01081231f460b0c259c4e31475040646e80ff8c320ec407f808f02023e0a07fc0ff1f4d030e31180c2893b3ae436f8eb6891b00d411683450a0227a21e6c61907990a4627682908907147c24142a5882e0a92181c6210f45082618182088577008c15d44198bde1062005c51f0015012622f804888fb0a9c45e4457874212320c5c65b03150cd62ef83348417082c389442d8b620afa13fc619144d03a62fc80e884e709fc139442989da1bba08ec621023902c62a180b0877716dc1dd441b800621e21fac3b5001d0f6632a84ce870712e444443658c362202064c45701910c462ca8626816b183c05a415d8a2a0572038c65300e10a9630c83110a360a940018807132d0a96209860b0d7e273a144c6190622106c4d783a50e2908d630c831082ab260c022850700061274214850c81ff23743728fa4819b1b9474f40c38186033407f81548463076c11a8377115107562a384fd0cc9051631086530462181a07fc621006a0d1417282d9045a3b243af8501089a037429686a501fe24ac3728dca81ff1b9475940dd876a0cac031848503aa05241a780dc819b030c2138619074e033407f860b0e5a0a2423e8e7d1f06345c708877b107e0a9476b81450046135c44f84da851303fc06180cd05120d94296437f8ab62ffa1b2c77b107e0a947d983018dbe3ec2152c865118611d422488ac85131cb421383a705120cac1808484851318644be842706c9070e32988e10385037e195848503b6037c107c94f029103fe06180cd0c320ed407f8f931f06023c0e9c8dd1f4d03fe30c80ff03a504063728f8081ff0ed43728f81011e23747d240cd884e0e9c30c8035045a0d1428082d901aa083c2b280ff019a14b414b81010dca3672080c92b0549033601a8619068a035410780cd0c3200d41a282e9045a146c2d283a700c608d414483d902010a963728e78841f186401a83450b4a134c11640ff8c320ed407f852d041e0a946de8db1011e23746e942a58c320ed43e986e51b5e023c46e8dd0841f186401a834505b208b42808427074e0ed4495837f1c1611d4899857709b213741078e910b323a7c0478ebb089e427c85a806c841f219441a881d041e427c152437f845a140430c8035068a0b644958427074e0ed41fd837f1d223a7c04788dd1d750dfe2ad820f218a0a963728eb9011e3a3a107c6e51d3903fe30c8035068a0ba4172822d0a36169421383a701fe382c25484bb04160e3c0f782090d7a456a080ce0b095212ec20640ff845a146c2d280fe8187030c08081559f3e1b947ce4101818604040aa41458a02145454187db09ba05120aacf230dca3c82080c427074e186406181010a5a055426b838509ba01141f8820f07f625dc4474155884e0e9c30c83b50a2a0a9434381550cf6083c209830d085a168456642a5884e0e9c152436b8c3225f41b2c311079a195a152c7b5121a2284258420f9cfe3e4c4858da082ab241c74041018186040423a815509b6153c87d41558186040421383a70a2a24140618101084e146c25484bb07c20fb428a83a7061a0e3c2d08155041d0a767c981d38dca3e420aac3b507320e841778afb0579040621383a7036204040aa851b0a2a18644f2800906fd04060d885150c3208642138101082625f43ed829d0cad040608081b18c32135c26d83f10a8615a42b183d88203109c1d385150a3605544f280090512046414e810105820af418b82c3036219ec6d18fa51f4211fc3db8fa68363086429081b11f15040600482890232000c186810103a60bbc19488d50a05074e10c83a5073e0c0c12e838f099226c409f41558a36145407fc427074e243a061c621006a1d7c11683450a020b641b2852d018603fc739892b1b3103fe310875f045a140401a834505b20a5c18e855b01aa03fc23a8bdf04be0e0c11683e108ea146c2138565071212a4899857709b21374419829d0966366a07fc621006a0d1417482e501aa08b428d851507ea)) (q (ReplayFast.packedGroup 6 0x9428583048403003406182010ef2212420c8613096314840c8441982160a22209c24f1fdd0eae37286df1fd90806100800c867f0b4c53b8025060b0af41b782ef073e16841e281bd04961c1419642358dbe1322100c3b10c3a19e425840918a1600cc28f802909b6024400341878f3225b438340df8ad2037a006c00d030e00342bb41c39d3a237475c413982663fbc09c8fe68223251c7f4400d801a030c0e38111038608040ea8234840314b4100833e846f3afc43d8eb2846b0c1420c823484031dec41f8201211221ec83b42018dc2156c79590848387030c0068111040208dc0e18534846f071c213823703aa002c1d583cc83ab08c430081d4846f109c11b84130c0208c400584ce8827151c26741d58a8e05e40ea4201840214d21e6c6e51cf50eae17186e5128e3dc2100c0c3001a08040e1c6df038620843729074874f185432b86068403030c0068111084e08043008231046e133c28f8033062b192426b828787762b6a11bc2e30dca1de44a387df160641c2100c547099e109c1d882e3054a2c34470852d0f3e1dec28088250dca251c1c282012029044600680c3074e044419f85350223187401d8111046e0eac18a90691fbe1dfc11f87e70f9624fc6b24237822218742a383cd08260a1a088c61d007608dc36f8110846f18742a38236874f0e9c19f83a70a6908de26782e3046d0e9e061800d074e18742a383cd050e104c20cc6e120ee20847f74413841614b411b82d9057a0b041618317214e07ec0f99076879b18742a3908b1d8641cc4108feb041608dc29682d9220a07ea18ac82106290eae83f9073108e3faa1d3c00d01861b7c1d342378c3a082c296892b0aae140418b8549057e0b040048236874f18742a383b1074e19643df8047099e07cc46843a78c2a181c32981118dca420483a88471fd90036213800d008a04441b5c535067f3dcc11ac6e11eed011611a83cd00890cf619e859500f50cf680b88dd20fd0a9636f857d11ba141a143c6e11d8d0446006861901860ec4088836b0c122c341528305062a0a1c18fc6e11af50c563708fee860b422c7f5908504c611fc3b3837d0e521df487b42a58dbe070c143862c83871b947f64111822223740c8d01b0dc2405a088c8dd0a4101ee3709082801b01ec006807b08aa0ec4343811111ba3db2088c3b10d0e237436f8f6a80f708d40aa807b0826000c34d89e4801b109c1d380c302220644287800d202e38e416287511a8100361d8868709a6239400685010f3e14b40e18754801b1864006419191ba0ec4343836a8223109c1d381110a1e0ec43438427074e237424e41118186064428083b10d0e0444152879f0a5a070c26988e50ea90a962808427074e186480d82a5018e14b2152c55b10e244bc4954289849e3fb436f8fee849f1b943708fea83631b9419f40c78a36007c531855502c20fb419880c68223145418683b10d0e1de43b588dd0fde3c6418f851b0a2a14041d88687084e0e9c30c81c7210604447f2890b12ea14b411c8555067a130c371411182f2194c296860702e624ac07b839105b2044416685a1062906461d886870c32109c26d84d70a9216fc2a7858f09de002400183d303620fc42968415026a054c663413984da1dec1be412b82720eac019851f119e04ac0c6824f060a06440934045854a08d420c804509760a2210fc5e90bc2145410f4155846a14340aa86cf085116fe2df85c682ab08d436781548b8f11cc25f84b707e116f63728ec08b671b94748437d88fe20fc437837d1e55159669789671c59152e3728fc286071b94707414d90c221b431586f50d310516464814d0dbe39e475f81451d1d053675e8e771d1a051611f854a81ff02dc13382cf0405030e0df86210a8e030c2b2852c818705340a281bf006a030c21380ff060516c63708e648b3335cc4b38e5c8b27233473044a99ae2259c72d4303806a188411683451d920b9406e82e90a3614541818e0b1236164a181c4a91f0a44cc25d85b2829b06fc310854709fa06fc3108035068a05142cc82e905ca05341c084270cae0494309830310aa1234360438187021eac07a4599837e00d407f814c8b2b1b8480d88451cc915f63729080829b06fc3108547029a14b427e81bf0c4212341a8456b874222d20a6c1bf028a109c01a80c30c4208b41a28ec905ca03744598912828b06fc0618145029a14b40df86210a8e15961a8848d09fb133c25ccec70dc23b0a1a8c577030f37743708dd8829b18841168035068a145417482e50f7e061c6f7803b1d92456c1928351069e45640a68563025d05160df80350c420d1417282e905b208b428085470aca12e40a2895701ea0b3c6f7895b04a6215428787e1091a259c67d4145837e0ec401a8621068a051425c80d5045a030c28a84fd10b21bc4214854f0fd643ec23a8023085512e61d881bf006a18841a281450aca0c0e0df830304a606fc01a8621068a0b6411685010a8e109c46e89df097212742b589670cd90c0e0df86210a8e14b42b5857d091a133c74783031cf115f62bb8daf060636722bbc6df0dca376a2b5c6210a8e2304246849c8acb0ec40df80350c420d140a2822d0a2a12cc25884fd10b21f6a27ec4fd0a423d0c5f18fc08a431b7c283c6e5203113f680784d38dbe4032267c6df0dca3b12264c6e51cc512e672b86df1ca9) (q (ReplayFast.packedGroup 6 0x18843af803502563bcc74e80c5091904ae310875f019a00d43108091018a123431f40c580221aea006c00d018a049206ac0d51fa9049682b810b8dc2414a078cbe3209503be4798eaa81db031c82740d58dc23f42063c6e520a1031600680af8dca1b7c82a409784c6238a049c0050a8e180415085670ac2000c28f818d153a089a048c2dd092215b4116812509b2146c21a84471c1501a60e28640808b1b7c7ca4043858219946f4833a807f07dc12740398bd6172c0af400d801a004403480390c3a00fc3098463000e13b41e98043085216bc0624043881e124a01fc42700d200e4095861d001a0044063803f0a06010c19483250656298c02b81e90b46093428a851b07da0fa408c83a508d218141374043801a00440348427018e00e4095803f0a061874079810b0086135c1c283c680870ec4006801100d2109c0638039025600fc28180f300b2003c32981550c3a00ec28d83ed07d218d487485f508da11a421085db010100fe0068011007201a421381550c3a00d4116834501aa216446786f108521fac1e78383085500e6006801100d2109c1d8812f0086184c237800709da00e40ea87db0cae103c23487f10c0d00e6021800d002201a43098123059e001c21380c70eb200e402c824b0a7a229c1598676807300340088069084e031c022804308de184c003803f08c6024409783b10cae181c04b84db0af600e201fc7830026204a01cc427070a0a5489b80110c26048c16782cb000e02bc01f82b9065a0e6410a80c1007a0b7c11c8039037e04e447f80ef01e203b40e48a8a807f0a5489b82c10cca0b641cc85e7018200f416f8239027200e601c803f11e224240498900827306fc2e68d2b1a5e33bc1d68cf8812f10a41f384690fe1010e097842700d200340088045018e120c0218a6300ae21442d181d50a060c5c04b84db0b5e0c44207846908361fc41f84097828a00444288a630a020fa458788ff028a04e404b4145802a004c7048dfd1c1a1c647074139837e0b8c69783eb1a25025e04b801500260c0c27c4097837e0f9436e856480870034213801100d2031c241812f008a002c296804309b6135c2a7858f15b6178c28183170bb603cc02c8cc7089210bc41d87b91266025a079c13906de0bbc1cf832c818b135c26d858f084e00340088069018e15241f88009078605bc1aa404380d20034008851b008617ec1f3835b07a1010e28d8515084e14b4034800d002201140059137018e120c09783b101e60164376800f0b0a0fa423681190aea11a41e8850311161a8c2ed81570102092405680f505e2010c04bc8ff002a004c6ef40438e6214041088173012e010c2ad814505c635ec00a8f7680872aec56a8953158229d44ff80430a6e16241a180c4828b348400a8f22812f03ec3d487dd012e11fc2cc86df095103ce28d8515084e01a40068011008a002c09780c701e600241f4846d161e046423485030bb6055c0408def017e0972079c51b0a2a109c034800d0022011400580c7090604bc1fa81450de211a44cc84bd0a0603cc2788138828b1404296854f06620de44aa860f0a060c5c09c82d912422e040a2849c82730af489f82d7072e0cb2097c42700d200340088045018e188401a83f514c60164097861308de2442097c34505ca0ba42b582d70ccd031e27a85d90ba2104426b86b108d21502034c00d00d217e43f080130b5101fe2fc857c80d301a430e8547025e0cfc034861d0a8e0d84213807f0416194c0858391078a0b3415e82fd09de0f4c063851b1bd2046435986cb0d9e1852063c3d30c3a136c1f885750442178c212407f801a01fc00e816880ff0034034812f097618742a3820106c2004429584c30992098c09c852d14c6015c0b080c710d60dcc26d866509de153c2b4831707a6052c2a8807e82d3197c22a412f8c3a151c1b08427006a08b41a2812f05d20b941c181690f1203d2034c069060a003403484bb062a00cc00482010a1e14b40bc816110d6199418b80c709b6153c1c4801d002e15dc68988111a290e2625d84c3099207ac4d68388818f00cc1f780c6862b00442138a630a5a143c28f83148a1f08042d3801d002a143c6a083ad1a79169e4a28577075a1062034c00d0022188401a822d068a094c189875f14c6140416c84bb0a5a14ac0b980fb0f521f742d4801500d215dc23f80968b2b136c33884d68afb38d40098d3c8aef3cfc00b8d0e8aab155400e801b1c19031606282c68aab3d0c00c8e388a8735044b38e388a5722ac4a2450d8bf233ec0098dea8a0f17e46a180131c7513fe2fc8cf100263782269c5f91a46004c71140898e160222264cf45002a350a261cd23002a3c92100c97b040112ee25d8ccd003a333a25dc015002e365a241c48311a63332241c015002635f220cc9591e850a9601a820194123c6a0dcc03512f504e62ad81e08257187428f8033037204aa006c00d06a1030e54e84fe80530504773400d818600341008139012200a2036c6df1cb500a601484b9099e00a615286130052001c276877b107e0cf45ff806d0a9e112429586f0867b42243709084854b0b8c4a381958dca1b7c84341398186071c00683050402109c09c851f0066135c2d385cb0a86120c1f9413989fa071c18282a5067a065409c433d8266065417181118dca0442152c2a506790c1634f82d314ee) (ReplayFast.packedGroup 6 0xd1409782d905d202440728637001a00bc2a48501099e259c11a40f380ba158c1928167029d032612f818d0449024630c802f068a0b9410480f504f21e4a01fc091007e06fa04fc0f30a0502460df800d005e18841a282e905ca16ac116851b0a2a0ec41d380911232382c1fb848f1992158c26c859b039a0e1c04f8084812300340178621068a0ba4172822d0a3614542d583b100aa14cc061826b039a024401c911d066a0e72061c00d00aa00bc28a851b04561eec08c4097801a00bc47e4091805e09e423e8792807f00340178625092a18841168091223217ac0d040358042231a019c00d005e087c30c8495094e279428d84d0805341ec36f90788037138c3f6400d807e0034064812b0066025c00680c900fa00fc014801b0ade0f6409c814b062e153c1828d911cd23c3c03f8110803700a404b800d019201f401f83d70266364444a888d006a0c1476c8df71092006c3bc4029812e00a40a58757100600fc006803500520c1404b80c90296143406186e50dcd00a604b8133100600d409980970eae00fc1828097001a032428680c3005219a2061cf17102a3b7a014c6e50051025e006812b019200fc04b80338a3e00cc28586490212135c34f85610185025e006815f00fa025c6eb86e51ba9025e01f8035060a003403e8193007e00d4182815f001a032403e807f03723a0c76080971d1506e601f8035060a057c00680c900fa01fc3bc87df0fde06e4127831d10e243dc2a78e1d1a3a1abc26d41b9a1123eb44f98fe882bf0d4401f8035060a003403e815f032719542b7806707b20c441258823114d057e01f8035060a003409580c900fa0a54090815f09fe064c0aa415f82e6057c1278269063a07845bd854f08ea136426d805b222e11020c9c169030b0504744415f82e6141c0af8269028225042e48d2082bf3e0c40a8fee806b003401f8035098105562d98e8e8297003432a803f05ba0942099c00d164a003424885150a3608a2097c30f0a09040608086e5021504060579056807f00fc00680c98192105c27984da81270c7443f403f86a2003401f8093020204bc099856d092213641ec844909ba3cc47a183c105922122099c00d007e024c080812f0266057c0958e7902960554798414b9cf2052c769415f80fa0f5c0c2815f1da2025c44341858ade0f6418b81df1da5057e0a08f30826704bc01f8f76825f1b9401f800d012601f47b881010256205473d851f0066055408484d71e66036c33a4101807e040420c412ba26e288c2c6856d0c92064a080c03f0dca27dc7a24093807e024c790803f01261b947914093801a00fc0498621006a08b41a2875f0122140416c81010dca18843af8e79091a3b4a080c2971da9024e00882a50d7500fe006803f0c32151c08080930ade0f6418b854f025604bc3758871097104be267811190e21b42049c00d007e04bc080913700fa05e430c85470126071c14a812b022204cc75f8ec71cda3a3c75c831d071a08fc1618e02826704cc2d9411180fa04440af8263030a238c0a08f0e830b0504844415f9fde3b9c7f3817304da2a44392872310e10446097807d02222394372814120f904be326889682230b8c03e81108257007400a84c90dca3502049c00d007e0404049812b020218642a3807d099e3afc7638e6d02d23a3a080c61900fa15b424882dd09b2136c28a851b04c2111c080412b80fa04bc0958f81030a3eca095c619006a08b41a285a5091a04ac280851b05b2046421c89c50fb104be03e812f0dca3e0c0af8fac825f186424686d08257121c20a8e0a812700440dc86ba807f003403e812b025e0074049803f0caa15bc11883d902aa0c5c193854f038a072c438823683971954118801d1e1e3c0c1368b350bae1f5c11c87cb14b614bc14c82c3074a2f6a0e2cedd10e23a1a0a5d0e3063a19ba01fc00d025e024c0a581c5003a072c2b6849109b2112426e83c1007e20920e5c01d0396098c41088e31e05072e00e807d1fce21ec7ef41c5825606fa0c2cedd1f5605a618e817c8297024c097812b001a052c0b49077025e0074410414b812604ac7d94093825e04ac006809302aa1b941ec854f0ade0c9c18b86550462007403e814b030a3ad443d8ec0830b1954118814b10e20b8c7828745125a0b0c11c82bd14b60bbc1d2829882973a244388ede81271b94006812b025e052c0c288750256003474480330a8e067404986ba831b2cbc1df4185801a04ac09786e502d3007403e8fe11fd221ec7c1414b82961b940b44179934e2abc3a64169803a05a43bb89f282d3007403e8fad02be15b4248806509b2136c22484dd0a2a0d2c179823f1f4d057e1348edf10e61e541f18fa6829701f4372814a82af15b403284fa829703ac14a801d1fc23fa47c181f3039610ec16182bd057e0dbc3a982ef0b420c1c57186f515c104be095800d025e05140a581551d3a19542b7823107b20c5c0ef8ef2829705147e08f91104240220a2c0151a8104be0a5812b025e05140668155801a19541188033012613320a5c12b001a04bc0a286550ade08c41ec83170a9e21c431f41458a961b947c98821201504be37284c882570034310875f025600740978145091a12e20a2c0910dd504be095801d0c421d7c09784ce827300d4310834505ca15bc1398184825f188424686e501221b7c78a412b8122))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc34786908237097c34886950d262e12039c02d00e6029208bc75909b1045619588c48227008c414811b0955043e089896514e22292084c569041d040e2808ab481e72904525827281cb0a0402f872b0ebe03245208601080608ca06ec2810462076c2428a3f0c020ba4096834080f723ac1e4872b05da0b040ed913f21fe01ea06cc3b5012d034e2b484a281a3019c27a884b0ba2142441440498e120d74024808d095503360fb876710621d82064c61b0ebd01e61da8079012d030e00890a0816310041ed409f8802023e26d808f09b1025e03090a881230d3c0a4407d85da1bec160850100f9023e280836681131d7c01882ed033a44dc37d8a4b020e145c09382ed0e560b0489f82cd03160cb203cc3b50ada060403c8165164a1da428b848a80fb0c5c09b407b94960b5a022c479086220dc8488405225e0112038c0311165003684d88390019014e02b800c809f1204134885a808b09940e8404380ca009c1d9846102c2146435c8cc716ba131c2fe8b36807f120434b403980b6118401182bb07aa1aa2019c3ff0a6100be203885c801b3cac23f826902e221fa005c26906f90006006802f0002147c26b800b092a043c05883f28017000428f84d7001a00bc1d880330002151c30c851f09ae136c006802f00160a1a019c18900ba03643814001801a00bc3cd800d005e0ec450780390066010c0928039001a00bc30c854902ba146c01f810301920ec40478043009e017c1fa80110a02011402981c3001a00bc2a485010002237445789df02b23db472b81f114320ee454140538d4e3e92022cf431f2235044278044809f0ec401f800d005e1c0201fc089021200e40198043007e013c7fe8d571eaa3aac72181f120a60b14271867e809f010c25c80430212155401f83b10072013c02983b11e62050446e8f6f0d0e3db2029c3b1008600e4084803f009e15540e3800d005e18642a4815d0a020f5c04f81290ac6136426e805301a22a0c09540539fd634bc00d8e2c809f15547e08f4302822f8c4339012807f003401780430072186401985490a02042401f855500a6387c7908f971a3e3a1c4b389df05b22c640274053801a00bc02180390c3200cc2a48501021200fc2aa815d0af20d1417482d901220cbc079852d023a186427c84b9005e15942c9893113be259448f823b0896066c0ba8177063e044c08b811517fa1d2a01fcf91008a0b641a24039801a00fc038807d038e0394017805f07ea004406e80970a36010c01080d30a0600e40618323064e0cd4664824d074a1b6c0c88121019a135402988dd00f5014e6bb805320e501f601f80dd001a00bc1d88a0f012e01f40df40e5801a00fc01783b10e0100fe006802f0762283c01f40cd9aae410c755905311de390a044c00d005e087201fc04307ae022401f81c7021215540728121013e04a4099812f1aae410c7559053019a390a099c4b901a2014c728801b20e5014e2048053025716c473040d199d235dc16284e301a104867b28e791c1a344c4778f72823b355c75589671c8503967ef8e2d1a5e3a3c7f58f31019b138c387408980860642022c5431d39010e006802f0762283c02180dd012e140404480cd008a02bc006805f0762186404786e501ca1b7c76240e5801a00bc1fa801107620b8c46e89650a6635bc0898e58808b033402180dd012e0224006815d0206146c07280c90089039600683b10c32023c017805f07ea004406486e503a50336021800d005e017c1fa801101ca227406688d103e21672072c04301ba025c044800d02ba0394081c00d0656121429480f31205039602180dd012e022428d829d01931864006802f00be0fd4140811d06822a0405082e90f5a082204bc00d005e0322044c0430112003402f802f0a0203940e380d30422025c081800d0a0200bc02f83b10a661b947b38e7b1c1e34540fc84090275040e006802f00be01c41d886e502f2040c67b8eb503e2102458a86ff0dea218a081c3f500220b8c468853303e6248204bc3e1012d0396021807d03310376006802f00be0fd424a86551f9e144c118856700e6028a069c32b0cca2c2c51180dc811322740218089001a017c01783f50022033446886e503e6402a044c043011204e40df4089801a010c01780890193136c26b854907762b6c30082308113010c180807d801a00bc3108281023a0d0417f873d02060ab451f40438762010c0198521075601f434386e50dbe14d4057867b210101f61d5804301ca042404481c702961b7c372807d030a3b0203ec00d005e18642a4850101a6398a021c0e5038e0034017810901120484250849f0c3a01f425683fb0b2e109426384c50a3617ac099815f0086032426284bf098e04aa0afc00d0242127c256850107f6042407281c702da16743d280cd02770b8c22e412b80ba0ca419286c3014a1d3c09d827d010a1d0c12e41218212022407285210266048409583cd05c60c0c37281631ecd048607281c7021204cc0bc81210422057c0f886e502ce063408980d30dfa25e20c6ceb50a9a3b020b3ce530a9a397a0afc0e5021204cc044814b828223b2099c0e50212148436e86e51c5e3f843fc8e90825f00340178625013e2c9424b84908257050468740c9862e15d436484d9014e137406440e581ca06fa084c6ab0019039601f800d005e18642a4815d043e) (ReplayFast.packedGroup 6 0xb0c09741358002407c0e181711dfa0c744388be30a9e157c81740f38216019c096800b01e600047e588df05062bfc817410b825a002c033810b00023fdc01d81c500022f8c817410b8002187c1da8fcb0506194c04980fb8722181a079c0f30002407a079c05303d1019e033812c812b015c22d915a80cf1b9403340938b421982033c00101f5014e30f819f00ce12ba006c77912621fbc00682d9057a0b041618317214e05d4112400d84721dbc3ee877b107e05cc49585570a02086c26d80950a9e02b409a842f02a62e1a005c12d000203cc81a812d021603cc00681e90386024c0008ea501921cac81382c31a9a1224005400d821603cc0298093025a00040e9852d206a00047e580571a9a00344f1410b81e6014c049812d0002042c0b4814f08fe40d20b4c001022a3a920a7c12d0386000489b852d10ca20d43e58ea5027700741768a4b03020372085c0f300a60074049812d000204ec296810b206904ee00e80010462193c46e902e821711fc000877b06fe1e5412a825f15fe40c2079c12d000203cc09d810b000205a406482ed0e560b041618317029e1b94814887d1a9d053e3e7909b0dca21fc7e6413b812603cc09680530002042c00e8001039a053c29640fb8dbe40ea079c0fb025a0004079811511e903ce07d812d000244dc47a875f05da292c30082c104e60c9c0798059034503ee029801d012604b400080fb206e04ec29682310c9e2374815413b80021dec0fd8255062e206409d40fb80a60074049812d01f6076c5ff81a18a9e136c76482f681f704b40bc80010126109c14d91370a5a05cc07d4053812604b400080530342077c0e581e9038640d423f826917be14b400080711d49072e000807b1d4906860298093084e04b40d08169006222cc084d137021105a600088f48213032417686fb149629a428b83af024d014e0968001021240d4049812d021205a40e9852d0396075402941df80023fda0eac12d00021b8481c41d3800240d40b980010386156c13f8fca839b11fc448837f1f9905a6000816903b608c424282d905863fdc0af8d4d0266043c71f4169800214b481a800102d2071600a8d4c8387000481e416980020dfc81e410981d6024c096800102d204240a7810a834300040e1414f83421b94029c00100a6353a084c0630656076c2428b0b05d206e4084814e83730d3c1cd80f482d304b40008093084e0a6c89b852d02e605e40b480fb800211fc565874101f600546a741698002042e36f903281f71dcc87e86fd0dfe03ea049c12d000206e4049810b038a407a085c1d50002042c0ce875f11e9042e0e6801d021602240b4410b839a0682049c12d0002077c049810b2041024e0ef80eb03720074096800103c2024c2b6815700ca136432684dd1f962ab48178441047e074a049c00103c207a481a80931df907a60008fca83c300041ec856f0a9e15b418b88711df9077e0dc812d00020714075801d0002077c0f081e58ada019426c8aad0f9211020f0c1e1206e3be4393831d047e280443841e1901a024e439809283bf00740d0800107b215bc195854f062e21c440641d388920bca0dcc12d000206e40e9901f025a07560ea800101123a920eac00102fa3a920e9c1b9025a00040e2812d039a04b4000808911e905a60008ea11d4e05a473341cd800205f447a41b9825a00040dc901f025a000401c8ff68397000447341b9825a00040dc81c58dca40820dcc0eb000206e42b68065155a110423081c38dca3fe20dcc1b902f2000489b81c5002a33f40b981cb039a0c740e182690e822a4455884cb1891073600080391ff1072e00080391f69071600081a1038a00e477541c597c6000404981c380723fca049c7790fde2244049847515e240c20d0c001034106e600083d90ade1954118854f062e06e44388015007234ca0dcc0011019019e14180670afe29f4328861f05ca03d42e2816282fb19543d881b882ef09a43bd817d10de05da0dcc03105da15bc395810d03720c240f241b9822a0bb4018806714fa04340d181e483431b947e6419b8506194c4544199a27a1e2c7fd41939a7a013c6a1410d85da00c4139830b021906366ab90430e22412a0c4c2690f0a026404d8699067216d41b684eb03050616380870a830309cc160417b904a0b82006c7dd0019010e6aa804319c905de392869882eb07bc2c5417185ba058a068c0d1203502d634683d7016a01220b7c48104d222fc4ca416d82de0d4c66341679a7e339c0af805b08c22d7442584f50a121ab20b1c3b30c3e13a20afc5fd0791057623d886482971ef484441458ef620c440d878b209d014e00a876b21ca1dec41f87790fde014a089c4ab04b5034632a805b00461184414852502261ab45be850901a215cc25e86e8822719541d98461105214940a286ad083614642dc814302260a0c0bd41458caa118441485250d5a106c2dc913082771b9481741398062160a099c019110904be33182bc81cb00740a240dd8e5618f4520403b8c3e00ea039c07307f1017e02f8281005a0374072812f0c02186c39f82331e960c9c3f282af01ea0b941b481e4825f039406e805f050200b444c83410dee0ba423e80f506460afc1a6822e825b179438e41218c361d8a07cc77501f101a6034864280e7018424d828d00e607d208ec3ff0802354208dc11b1672)) (q (ReplayFast.packedGroup 6 0x153c413882b089213643e5909b22560894111825f047208fc06e8689002a35a2021c04f025a006c002800b0252018c02180650a02136c2a7826901de07ac2d687250dfa3b1a032c26909021e1409b867d062e20ac15f87dd213621a416180990136224c34c84b5054616d41b6818303121f1c270827080c700042b6806509b642ec28083a302a20c5c09b8042809f04b400d8063022a01b4280806b009d01b617682c109b6051c37d406b801619f44158869104e1f2c240812d003600140358063022a03240368755003a037412f869901aa203c3b887231fc101b6038801a80c70014005812d003601ac036850102aa136c2b484d700c6037c19581db090a018c585894f01220b5a036c155021603ba035c157033a19543af8154803704b489b80050016006c03d852d00d601b203dc01b043204b4002800b00f6010c01882ed0e560b0489f82c3065a03141b8845314c101ee89b806b80fa13f200dc12d226e0014005801b0a5a01ac036c0430df6140408480b5003a1bec28082ed227e0b04064807b0f9a1f5484e817b103640fa035c12d0016001489b801b00d6007403682ed0df60b0489f85010cfa209c3e5807b8276312406e406d8f16140426d854f102e03ba035c12d0016001489b801b0a5a01ac0aa81090df63f0c0818fb680d704b40058005226e0ed427e803100f60bb439586fb05821404086867d104e06143e580dc809f3f9c3728fe8808716f475f401b800a04b400d804301123a3a021c17d0971006e372801b01123a4200dc17d099d001600d800b025a0014021801d00da01ac280851109b6153c0278817209d013e096850109b6153c005801d009d01ae094801d01a2022c8278d73080201aa045c01d02520344045847b100223b2045c12901a2031a036c043003a001400d800b025a14b43bd85d5107e01b4280851109b6413c2a7808a80db00743b58f190ef620940b983b701d6000449580f705b20bd415e82c105860c5c85188710eda08f42a7858109b6136485d84dd0a76177c1df831b07fa0d5c1634043800a006c005812d0086140428884d709b6153c19e851104d201b47fe901b03d61c942d6406d8a2213d4099804f8a222ffc092404380360014096804f0252002c068833d01e6006400a8193008601b440740f38ffe031a036c54f0ba201b2068c48104d219f43c2813710560c5c3ee909b10d20afc04d8099132a224c34c82c302fe08f406887250641034625a82a31016202434583a901721384363404f800a006c005812d0a5a013c280851109ae136c2a780d1209e404c40b84f500323972068c173090209a413f88b90fa2412c13a8ffc819711ec18e866a816b3fec80a808d8ab6203a027c00b00360014296804f011a051400a8d72811b002c00d80050a5a013c046801511d902365f1913d0332217413a9046809f120413488db0cf9001600d80eb001604b40008005003a079400e804f0a02144426d854f011a3c3c0659088811b12042ea81771e2d013e00e82190f161cd401cc92b05b20af4160913f05860c5c19690a710e20dc40f7854f14c2079c00482a0800b006c075800b025a000400280650ada136c85d8aad088214041d1846102a20c5c09b8450800b006c005812d009e140428884d7000a00e40249012800b3bcc00284f50fc500e628880390ba9013e027804908a1013e24082690cfa20ac3ee909b160e224c002804f1e1602d477a401b81d6002c096801b011a0344079801d02223f9c7e98481100234ba088c32b03b612140318b0b05d20444085812481e7104c075832b03b612140318b0b05d203cc088c50109b615a44a781b9029103ce08581db05b223848278ffd09020f241ef8d570d0a390a068c12d0002023414d801b001644dc29680d1003a051428084d709b6153c08840d182e605e4079850109ae136c2a78111003200540688d5708f6157456583170e3e0afc8958ac8822305e40b9877b10e220fc18b82bf225604440ae904f09022b2c38f8ac88223415c5ff908881e705cc0758001028a006400a80d11aae11ec2ad8ac30d422b12068d0572112406c3fe8e64811b006c075800b025a0004046815700ca15b432a84db09b22ab47f3850109ba1104240844908c23f0400e84e6811b006c005812d01a2140426b84db09ba153c046801d01e6235c69740f38ade0c5c4388f0f09020d8c2008d048073000400a80391a810346096800b0036023400e80d10f163f9a068c3d90ade153c18b88710dd50236096801b0002023401c8fc0800b3bcc0028f08811b04b42b7831707b2153c000808d0dce21c400c80150dc2059a046c00101a1006e005812d0002144400d842708f6206c14d882d21fa05e404680eb0a2203ca085c1db0342203a079c001101e1b9436f854f21760e8c17b8fec811b144489b852d02e61ecc5658ac305b21be415e8459158d006e00d80af001604b428880eb000202340ab856d0caa2ab43b4844906b21b72046c6e5003a1444046878b1fd1023600e83d90ade153c18b811080cf1b948264049800200e2002c0010c9a0124307845f000a1e1c24c808d0521006e057800b025a000401c85110dca4054264878a801704b4005861f0ebe000447b812d0016019c08580f3003a187c3af8001076a04d433d902f0d0e40e4813800d0a5a353400d8e3f003e05841b984dd0ce6) (q (ReplayFast.packedGroup 6 0x401281c700da136426b85b70166015c53180950ac600dc0828517057a0b0408c82cb03760c4430140b380da135c26c85b70a9e02d43088001012200942ba85eb094a1d3c3ad835111962124080843108fe01fc3bc406d816a184400080910432008401281c709ba172c2e784a50182025439c874f0eb61b5c14a801506a2098c080806d168e2d0c5a4871b087d01b6036847f016604c46a440c1843200840e380c1057e0cb41cf80708183024401280210b2a14042e780010b96129405a86110bfa17ec10c82cf059606ec063832d01ea108415482c10d6e0b64060835107ca032c390831d2075032e00088cb04c621241f2879702021c8436f86e1029503164b3862881830004066883103ee03a43bd40b5800202440108025038e048c16780c1016e09640f78a1b056a0acc06284d909ae035c2db839d016a09ac5318517006d031689580c5073a22dc22484710c8e136c2a7831105820b640e787df107a10bc08040c18042048c16582cf0002024401281c701960e6403e859501b613648af85b70aea17a42f58cc9024e030406840db838e01f42ca83990002172c2e780db0eb2191c29d80c11992034604080090f4e149a066c3dd07be02cc1ff8973199e01b469a40cb8042048c16582cf000203d40da81c10566031c26c84d70b6e02d453188b7006e0c4408282c0816b15d48af80b4818f172c06288b7114604fa062c5950eb2191c05accc9010902be56d804a80fb0004531832900fa00da04bc025009a004c04d4091812200940108613000e023409180970586137402684fd114a026e6bc86e51aed025e340801481271b7c18f4091811a024400ac351002a0402048c025009a015401083b52152184c00381230586137427e86df0dc222946bd408d8002022e045903b0dca40e2045c6df0dc240f2044ce410dc238f203ec2eb058101ee02a90a880cf20fc4188dad10be3f42032c51101f1018e1ff8064804b0b4c012803514ee0b4c15e836f0d3e18340e3806700c501c61d083470f8101b623d847f1fe501ae12381c1054e08ba01ac035049601642fe860d037a08cc89c82bc80c7018c1964067804a0e841cf82d504ae1f02032c4011a4d018e16982bd0bfe00940b080570e0a03f41e28392804f009c2608af1013a0cda020c1b50381005e6bb80172109009e2338af1066e443c2af4017802e23a200dc041025a0f2430584f509ae13642db8001004e006c2cb81a5084617ac263857506f228ba00dc5b709ea009c1e788d908da150400d8574808304b42c8815f08c201045ae4053a0821b84822404f8b82149a026c2350255012e00090ba808f170c1c0403b8026013201cc461057500ce1cb818a80470004556401f8766025a00dc01f0d61005623d80cc801b19440ab4005800a0daa005c3130a6100161a880050c3e1d7c27e8015025a0014006801b0016008c02183b50c3e1a1c32586070cb200cc23d8039032220043b88d64807311ec36f86e5008e1dc480c403382e204940b880ae804705c40118125006606c4370867b202d00ce80d867b2105008e28880af0dca1b7c4b49081089e406200ac0050c3e1d7c27e812d000a187c3af800d02e2006c00580150032008c09584f50a72135a011c0190a2202bc40787f5046900560b8803b002a2f8c1b240158a2244f4057400d801a001430f875f09f90036096801b000a187c00583b5004600e429680150d0e012c28880330019012e025801d0992032c3ce4015802a140428884db0a9e014c019c01d009d0056019801d002a1674027d01b01963ff2019c1730432187c49582d9058244fc1a28317065a00240018a7f0eda0e6411c81530ced0036006904300663ff2025c17312561dac00682d91e320af407b885d0586429c08e804b1a6900e61da80390a02144426d854f01ca013c34386eb0ef621c418e901b02f641da027c54f009e014e4388be3063a420a01cc0390a59013e5f18f088073086401c8043803a00542d4402380360014005812d0076008c29680430a02144426b84db09ea153c02780191c86032c732404f902e03c2021c0430e5a013c89e8be300ce03c2021c3af0086013e00c8015081602346754043a27a06345f18066804700140b1860b0036086430f8023058244fc196839707320a2c10b4023825a0014021804f07420d3c1a68022809f0b9417486510c3e03d416b827b09ea009c26b8de90d6a016c23082b680870afc00d8219057a0ba41968349068e0e84011c05b004619da00dc0050c3e1d7c00d819b02aa001400d819b0016013c002801b033604b40b8800b0086014c23d8755003a200430b4053800a006c0cd812d02e20352021c0d508f6203c2a785d1049e38bc3f48fee803704b4002861f0ebe006c02181550c3e1d7c00082830ca6014c35084d7070a2b6c2dd82f880a7000426d85c12175010e00d80050c3e1d7c029815480370014005812d008614b403185010a22135c26d83850a9e2b6c2dd82f900363f4a031c06300ca035489e880f003a156c7e1406581aa44f440780190a9e156c2e88e2e80c7187c1418093076a194c07d4043800a002c0298043009f14442094043800a04b4029804300721b4a021c0150c2d006e23d83cb21f50016005812d000a006c094804f00861d7c036819d0a02019417682c1062e1d7c300872b11d603b4407881b12d2) (ReplayFast.packedGroup 6 0x1c00980570042238419587ab2186076c54b806b06ee03d2003c021004a00543098123059e0b2c02a80070496016429e88a7056603d433b8327050a2a5a009c0130511001e0128021002a184c00b8013000e1a04000801f1f921b7c0f4401f8056185c209895d0dbe019a003c021002a184c09182c3000e137400980250c2e013445284fc802b008401281c7002a016c00f80350ade092c52d863905960c9c0d5827708ae0a6200fc0130002005401281c709a600dc3aa801f0042036402d86bb0c1a048c167805500fa0e641758677109a047c28e851708b208a46638081098e161a01bc0010026009400a80950ace020c2f785970eaa239c009803709fa185c1278fe10d9a3fba01bc1c700421aec00080370026009402d860d02460b3c02a80390b3e070404380ad03de112401d8617015213f201dc5451a5d00e6010860d02460b3c03e811f00ee10b41478292805738bc3708e2a803f007c7128fc91a4a3f141c58fca802b00840128595015e147428b802b002a00d41258059059e0fd42cf80550a46137a015c0b704ce096413585a1059e049c02a84df010a1e9c40240158026008401284d30b2a02bc1da807b0a021d5400a8350803f018c298401580020354473896908f6113c4008d288027008401280150d76016c00b80130ada0b7405a812308ca059416584df10d606d2009c0150026005e01086130071004e00b81c7004a086400a80210d76016c000801f006e004c01d82c1057e0b641738105059e06d426b8055010e1374224802b0bf2271a015c855131202240264013838e008400a86bb0002007c01b8017004a016c1ca839905d6015433b82bd109a08e40dd851d0a2e08a42228081015a004c2fc818706a1004e42a85a9002644340b781f92009007e00b81c7004a086400a8001004e008400f802b0cca00ee196839f00e100ae00f80950ace020c2f7805b0d760e541cc8055117601fc160837b06ee00ac15f82c305820b64000841f015a027403a81e3007617e40f18001009a13f4022831d0282043c6ba404583c61cd42ac811a80770b0416c8001038e00ec0718045043617740e8806d01131f7c4a685a8808b0b0416c8045057e0b0c16082d9009a043c2d4407f803e02542b380830bde0e6445d839500aa016c35d8219062e0dd41b78371057a0b0c03a802b8056084a03ac0ad013a078c03f85f9011208e40438449009a13f403a81411086234484240758bf2013427e884321f207240008075021e352a044c5f914fd01fe01d85a903f2402c3729008802f0054010860d002e00e601c8006802f00843068123059e01f40128055038e005435d805b0002005c16082d905d60ddc01b80950ace020c2f7859700ee07bc08f859f015a00ec2fc8af6802f00843068123059e01f41cc802500aa071c00a805b0d7600041b78017006e213428e85170452106c04084430842139420640178042183409182cf00fa0dc400a821906ea0e640128055038e1aec02d8001004e007c04a8567010617bc2cb807703de047c2cf8087015a02742248437148a009401d85f915ee009402684fd05c6210c00b403b8b5200ec27e82e3032100ee0e787df009a13f43c7803a80ef159c306805b0002009c01086bb038201fc03b802b90ae00aa03fc05b03ea106c52384430c02190a038c32d059e01c203ec0210c1a048c16585f080eb0504087877b02f63582036ce3319ba37843668e38808b01fc4c24015804201143068123059e0b2c00a85f080ab457c08b401580420114306809100aa0054009c001004a0d4402681870bf2004c699405580420ed4048802500aa42a40578055144621ac19482c102a20b641bb854f00420244022860d020201b43b590fb212211d40e780a703de01d40e0406d804a17e404b86df03210116012809100da01f406080450176158c2b4861100aa00841da90a9141e071c332874f062e0c4404185ef18ee106c26f875b047206ec15e82d9130a29fc03fc26500fd020e0008aaa808b0094048806d00fa0304308805500420ed4854800106520b0415f82d90586011404184dd09ae14040594083800223dc04488a51a6635146a385f9149101160368025004202441ca807d01820ca415f81bb00aa21ac30882c106ee020c05e837b076a283c04e875b05b242a402284dd09ae140402684fd02021fdc4b38764808b01b4012802101220e5403e80c106520afc0dd805510d618441608377010602f41bd83b5141e02743ad8a2302a2153c16190a9009a13f40808045114a23ea060c05500420ed485480010b2a1a8405dc05500420ed4854809589b2173c025407d80da015404880210002009409182cf059601f404a81b501ea070405d85f7054e0594041868308d602d409e80d3014d02d653284da8107059402a8083018e11cc26c84b7027a029a04ac07d0042048c16582c300da01541da90a90002024401281c70732288c4358329042a054c160815103820ddc2a78075014e11d404a804d09fa040487d80cf0bf234ca059c04d018a13f204ac09509fa040428890fb0bf2064204ac3df1136040203ec02100da01541da90a90002024401280950b2901b60488021004a071c05a806d072a0e5c1cc8a2300fa165405782eb0a2e0af409381bb020e00242f9859e815f16540008095812a1a8426c40958b9e02ba036c0b50042)))) (q (q (ReplayFast.packedGroup 5 0xb040ec803c803f0124080400f80e22bd4038807d000e00a41b5802d004a0ed4061801f17c6003a00fc3b5005a030c01282ed0e560b0416183170f5e400c3c08d3a801f403c8018d3b005e3a5a005c1950679001e0038019089a01040df801f00160dac00e8be280170edc129800f076e0004003801f0016015c18988dd00a5002e1db809500260ed40218021015e016c2b0831302da11240d48351000e002c16c82c1062e04dc47c400b8f162472003c01f0066001c00581be801f170c1da80430042000401881390cb60bb401d84c1001e44dc02f859480670dac00c8289007208fc0394029876a010c00381be803f007c0038033037e0ed4014804306a100a60d38025003200a401f8fe50dbe3f8a014c025005100fe1ff90d5090215c4134882b105e1f443ee909b10d2065c04c887f007e2a8c14f833306be1d7425a8725048a1fcc3fd870d1ef61a2c16d8747017207fc0a64033804a011200fc0250066007c022d06b0dca41a200fc36b003e0c640df401f803a0ffc0228077000a0184420801f03fa01cc0bd809f04721e443ea856700a221f405682c3057e1cac18889c30145007e012801e808b15b4047403386d600740128081006641940588d5e806700cc0224081804a235c6a94045804a235c6b4403387fe00741ed4025808a184434f8041037e009423780ff00ea00cc0574045811a0dac02081bf000a2bd402284b08047008c1c2407f953a1412019c01905da1cac03f913f05822a74185832d0066049a03fc01905da00c489f8749058101f600c828880f70e8c6f8804a80eb0ca47a44073803a250c3ea817a80b3001403b879a808f0aa405f8716808700b4507403b87461474379402380021a84011401b8746063a00cc03b008e00641de81f10071006601d80190086006c0264043808600ee01d804780b2011c0df405f80be01ca009c5e30025011e02382e9064e0b0202cc059037d01ae03a860d040e186c03489fb00d6291a03ac60d00ea3f6c4fd82fa80eb081430d8074804f081c0134079955201de016800480eb3f6c32040739472149a038c041037d01b60f68004804f186c306802700d20aac0db406b8bde1c5417d40678c2600aa005c3ff0015018e0398004805f1444017405f80121f14083405980be001202bc1570ada194426d84d9012a145c28e85cb00f2044a022c8d70071007e00f8d6a808300e4429803b800e0daa01cc093013500de0ac88270e5d00d623d8831107e154c40d402b80420102013c60d041a07041588068804b00840138337016e2bc445889be800f001c096401f8dc235ba00bc30d0a7e2a9200ac2cf22b5004e2f78082800f) (ReplayFast.packedGroup 4 0xa341da843d002e0e8c025854f0022003423a90fb0201005e02e80a1056606b4037400f80160ba4003861f0ebe006c0078063000a01dc14680230155003e00780070c3e1d7c00582e905ca0afc1298241002e03d4057834700f2130200bc00f057e002c174801907420cb2007c00b05d2001c30f875f05ca009416782d301ea009c13d8957036e002400781630ca2184c27d80130ace379c87486b508660ada007c0070c3e002c17482e5059e1d7c2f682d300ce02ba005c0070c3e426415e913f068a0014004800305960b4c005839900ea0a2c02a81e7036619da005d099000a187c101865d01e9001e003800f008206fc00380c9003a0afc03d82e5003e001403b808d076a005c017800b03de220c055847508ee00e425880370041002e0038005024201dc06483b5001611dc009401d803a00be172801f00b1007617282e9000e007c002812101ea005c16882c306d612c400380c900260234005801d03de00a60d787cd0f1a008602684fd0e6e00e2007c0710c36003a005c007004a000436c800b071d007e003861b004a0004306820700d2005c03582fb007a1314005400f85820af403682cb02b5002e2cb841c800f00040458071001e0014005807d000e009400c83b50962184c00f84270cae181c1a880350efa21fc4ca83170472)) (q (ReplayFast.packedGroup 2 0x39c2fe814309de013c26d4005800e003c006800b05ca0ba416c861f0ebe00041da800500ee245c146805d087a07bc008801700f6090c15f82c3003202940f180ad09ee05ac57a808b09620404012801b005234347b68e071cea1004032401b889e151401c4019801e001c30f875f00160b940028077122e) (q (ReplayFast.packedGroup 1 0x3c0068005096600540048003005a07740eb80f50b4601fc00881b5005600f42fe8013016a11cc2b4813f056e011a008c007000229dc169869f01c2) (ReplayFast.packedGroup 0 0x12d00e2001c30f802500021d7c00582e905ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34501 : (runProg 6 (evenMask 217) (s34501,get4 s34501 0) p34501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34501 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3542,(R Z7753 u125 125),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1015,Z5069,Z1015,Z1015⟩,⟨Z1822,(R Z6230 u125 125),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z7206,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 Z295 70),Z3860,(R (R Z7847 u122 122) u125 125),(R u70 Z295 70)⟩,⟨Z1186,Z5217,Z1186,Z1186⟩,⟨Z1996,(R Z6486 u123 123),Z1996,Z1996⟩,⟨Z2781,Z7327,Z2781,Z2781⟩⟩,⟨⟨Z555,Z4785,Z555,Z555⟩,⟨(R u96 Z1440 96),Z5366,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R Z6787 u68 68),Z2189,Z2189⟩,⟨Z3018,(R Z7476 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z742,Z4966,Z742,Z742⟩,⟨(R u96 Z1608 96),Z5771,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z7049,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R Z7576 u123 123),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,(R Z7775 u125 125),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5091,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1868 u68 68),Z6312,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2617 113),(R Z7226 u125 125),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z3885,Z347,Z347⟩,⟨(R u32 Z1218 32),Z5259,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z6602,Z2022,Z2022⟩,⟨Z2821,Z7366,Z2821,Z2821⟩⟩,⟨⟨(R Z613 u68 68),Z4860,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1489 u25 25),Z5467,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2236 u123 123),(R (R Z6817 u68 68) u125 125),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3115,(R Z7499 u123 123),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4984,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),(R Z5994 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z7097,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,Z7623,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z156,Z3672,(R Z7805 u122 122),Z156⟩,⟨(R Z1116 u6 6),Z5144,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1919,Z6363,Z1919,Z1919⟩,⟨Z2676,(R Z7264 u125 125),Z2676,Z2676⟩⟩,⟨⟨(R Z404 u68 68),Z4216,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5280,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R Z6694 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2841,(R Z7394 u125 125),Z2841,Z2841⟩⟩,⟨⟨Z653,Z4923,Z653,Z653⟩,⟨(R u32 Z1534 32),Z5561,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R (R Z6846 u68 68) u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R Z7528 u122 122),Z3222,Z3222⟩⟩,⟨⟨(R Z932 u81 81),Z5013,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6132,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7146,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,(R Z7650 u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,(R (R Z7831 u122 122) u125 125),(R u65 Z233 65)⟩,⟨Z1154,Z5193,Z1154,Z1154⟩,⟨(R u70 Z1957 70),Z6414,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2754,(R (R Z7290 u122 122) u123 123),Z2754,Z2754⟩⟩,⟨⟨(R Z506 u73 73),Z4750,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1379,Z5337,Z1379,Z1379⟩,⟨Z2145,(R Z6758 u68 68),Z2145,Z2145⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7425,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R u70 Z702 70),Z4939,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 Z1576 32),Z5710,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z6870 u68 68),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7551 u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z981,Z5042,Z981,Z981⟩,⟨Z1796,Z6182,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z7178,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,(R Z7677 u125 125),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7757 u123 123),(R u65 Z24 65)⟩,⟨Z1022,Z5073,Z1022,Z1022⟩,⟨Z1834,Z6254,Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z7211,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z299 70),Z3866,(R (R Z7851 u123 123) u125 125),(R u70 Z299 70)⟩,⟨Z1190,Z5227,Z1190,Z1190⟩,⟨Z2006,Z6542,Z2006,Z2006⟩,⟨Z2785,(R Z7331 u125 125),Z2785,Z2785⟩⟩,⟨⟨(R Z560 u73 73),Z4791,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1450 96),Z5374,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,(R Z6796 u68 68),Z2203,Z2203⟩,⟨Z3067,(R Z7481 u123 123),Z3067,Z3067⟩⟩,⟨⟨Z761,Z4970,Z761,Z761⟩,⟨(R u32 Z1629 32),Z5883,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z7055,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7591,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7786 u125 125),(R u65 Z71 65)⟩,⟨Z1076,Z5104,Z1076,Z1076⟩,⟨Z1873,Z6326,Z1873,Z1873⟩,⟨Z2648,Z7233,Z2648,Z2648⟩⟩,⟨⟨Z351,Z4060,Z351,Z351⟩,⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,(R Z6622 u123 123),Z2027,Z2027⟩,⟨Z2828,(R Z7374 u122 122),Z2828,Z2828⟩⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨(R u89 Z1504 89),Z5531,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2241 u123 123),(R Z6824 u68 68),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3124 57),Z7504,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z894,Z4993,Z894,Z894⟩,⟨(R u96 Z1654 96),(R Z6010 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z7106 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3425,(R Z7627 u122 122),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R Z7809 u122 122),Z160⟩,⟨(R u70 Z1124 70),Z5151,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1924,Z6371,Z1924,Z1924⟩,⟨Z2680,Z7274,Z2680,Z2680⟩⟩,⟨⟨Z472,Z4560,Z472,Z472⟩,⟨Z1333,Z5290,Z1333,Z1333⟩,⟨(R u112 Z2076 112),(R (R Z6712 u123 123) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2867,Z7401,Z2867,Z2867⟩⟩,⟨⟨(R Z665 u73 73),Z4927,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1548 96),Z5565,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6852 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,Z7532,Z3235,Z3235⟩⟩,⟨⟨Z941,Z5018,Z941,Z941⟩,⟨Z1753,Z6146,Z1753,Z1753⟩,⟨(R u112 Z2437 112),(R Z7160 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7657 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3821,(R Z7835 u123 123),(R u70 Z281 70)⟩,⟨Z1164,Z5197,Z1164,Z1164⟩,⟨(R u70 Z1963 70),Z6434,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2763,Z7303,Z2763,Z2763⟩⟩,⟨⟨(R Z510 u73 73),Z4757,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1397 89),Z5344,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2161,(R (R Z6762 u68 68) u123 123),Z2161,Z2161⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7433 u125 125),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u70 Z714 70),Z4943,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 Z1580 32),Z5715,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,(R Z6874 u68 68),Z2334,Z2334⟩,⟨Z3318,Z7557,Z3318,Z3318⟩⟩,⟨⟨(R Z985 u81 81),Z5057,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1800,Z6194,Z1800,Z1800⟩,⟨(R u112 Z2477 112),Z7190,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3519,(R Z7684 u125 125),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,(R Z7763 u122 122),Z35⟩,⟨(R Z1038 u68 68),Z5077,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1846,Z6278,Z1846,Z1846⟩,⟨(R u113 Z2555 113),Z7215,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨Z1195,Z5234,Z1195,Z1195⟩,⟨Z2014,Z6570,Z2014,Z2014⟩,⟨Z2796,(R Z7342 u125 125),Z2796,Z2796⟩⟩,⟨⟨Z565,Z4816,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5379,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,(R (R Z6803 u68 68) u122 122),Z2209,Z2209⟩,⟨Z3078,(R Z7485 u125 125),Z3078,Z3078⟩⟩,⟨⟨Z774,Z4974,Z774,Z774⟩,⟨(R u32 Z1636 32),(R Z5958 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),Z7078,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,(R Z7595 u123 123),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R Z7790 u125 125),(R u65 Z128 65)⟩,⟨(R Z1090 u81 81),Z5127,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6340 u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2666,Z7249,Z2666,Z2666⟩⟩,⟨⟨Z360,Z4084,Z360,Z360⟩,⟨(R u96 Z1242 96),Z5267,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R Z6642 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,(R Z7385 u122 122),Z2833,Z2833⟩⟩,⟨⟨Z634,Z4907,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5543,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R (R Z6828 u68 68) u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z7510 u123 123),Z3181,Z3181⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4997,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6026 u68 68) u125 125),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),(R Z7117 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R (R Z7631 u122 122) u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3756,(R Z7814 u125 125),(R Z164 u3 3)⟩,⟨(R u70 Z1131 70),Z5160,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1946 u6 6),Z6386,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2719 113),(R Z7281 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4735,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1339 89),Z5303,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2110,(R Z6744 u68 68),Z2110,Z2110⟩,⟨Z2873,Z7407,Z2873,Z2873⟩⟩,⟨⟨(R Z670 u73 73),Z4931,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1558 96),Z5612,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R Z6857 u68 68),Z2310,Z2310⟩,⟨(R Z3261 u125 125),Z7542,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5029,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1761,(R Z6162 u123 123),Z1761,Z1761⟩,⟨(R u48 Z2459 48),(R Z7165 u123 123),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3493,(R Z7664 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3826,(R Z7839 u125 125),(R u70 Z285 70)⟩,⟨Z1173,Z5201,Z1173,Z1173⟩,⟨(R u70 Z1970 70),Z6454,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2772,Z7310,Z2772,Z2772⟩⟩,⟨⟨Z522,Z4768,Z522,Z522⟩,⟨Z1413,Z5349,Z1413,Z1413⟩,⟨Z2167,(R Z6769 u68 68),Z2167,Z2167⟩,⟨Z2962,(R Z7450 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨(R u96 Z1600 96),Z5727,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,(R (R Z6878 u68 68) u122 122),Z2343,Z2343⟩,⟨Z3322,(R Z7563 u125 125),Z3322,Z3322⟩⟩,⟨⟨Z992,Z5061,Z992,Z992⟩,⟨Z1812,Z6204,Z1812,Z1812⟩,⟨(R u112 Z2482 112),Z7195,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3525,Z7734,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7767 u122 122) u125 125),(R u1 Z43 1)⟩,⟨Z1042,Z5083,Z1042,Z1042⟩,⟨Z1858,Z6294,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z7221,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3880,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1199,Z5247,Z1199,Z1199⟩,⟨Z2018,Z6586,Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),Z7358,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z588,Z4822,Z588,Z588⟩,⟨Z1480,Z5416,Z1480,Z1480⟩,⟨Z2224,(R Z6808 u68 68),Z2224,Z2224⟩,⟨(R Z3104 u122 122),Z7489,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4978,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),(R Z5974 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z7089,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7612,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z152,Z3665,(R (R Z7794 u122 122) u123 123),Z152⟩,⟨Z1095,Z5138,Z1095,Z1095⟩,⟨Z1906,Z6350,Z1906,Z1906⟩,⟨Z2672,(R Z7255 u123 123),Z2672,Z2672⟩⟩,⟨⟨(R Z379 u6 6),Z4148,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u89 Z1281 89),Z5271,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2061 112),(R Z6666 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2837,(R Z7390 u123 123),Z2837,Z2837⟩⟩,⟨⟨Z646,Z4915,Z646,Z646⟩,⟨(R u32 Z1530 32),Z5547,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z6842 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7524,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z924,Z5002,Z924,Z924⟩,⟨Z1723,Z6114,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z7134 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,Z7645,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3761,Z7818,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1140 70),Z5183,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1953,(R Z6400 u125 125),Z1953,Z1953⟩,⟨Z2734,(R Z7286 u125 125),Z2734,Z2734⟩⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨Z1360,Z5327,Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6750 u68 68),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2890,Z7419,Z2890,Z2890⟩⟩,⟨⟨(R Z692 u6 6),Z4935,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1572,Z5665,Z1572,Z1572⟩,⟨Z2314,(R Z6863 u68 68),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7546,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z971,Z5033,Z971,Z971⟩,⟨(R (R Z1787 u3 3) u33 33),Z6175,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2466 48),(R (R Z7170 u122 122) u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,Z7668,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3831,(R Z7843 u122 122),(R u70 Z291 70)⟩,⟨Z1180,Z5206,Z1180,Z1180⟩,⟨Z1989,Z6466,Z1989,Z1989⟩,⟨Z2776,(R Z7318 u123 123),Z2776,Z2776⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4776,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5357,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2183 u122 122),(R Z6781 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3006,Z7457,Z3006,Z3006⟩⟩,⟨⟨Z738,Z4951,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R (R (R Z6882 u68 68) u122 122) u125 125),Z2348,Z2348⟩,⟨Z3326,Z7568,Z3326,Z3326⟩⟩,⟨⟨Z999,Z5065,Z999,Z999⟩,⟨Z1817,Z6218,Z1817,Z1817⟩,⟨(R u112 Z2487 112),(R Z7200 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3531,(R Z7740 u125 125),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7754,(R u65 Z19 65)⟩,⟨Z1016,Z5070,Z1016,Z1016⟩,⟨Z1825,Z6238,Z1825,Z1825⟩,⟨(R u113 Z2513 113),Z7207,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3861,(R (R Z7848 u123 123) u125 125),(R u70 Z296 70)⟩,⟨Z1187,Z5224,Z1187,Z1187⟩,⟨Z1997,(R Z6490 u125 125),Z1997,Z1997⟩,⟨Z2782,Z7328,Z2782,Z2782⟩⟩,⟨⟨Z557,Z4787,Z557,Z557⟩,⟨(R u96 Z1444 96),Z5367,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2193,(R Z6788 u68 68),Z2193,Z2193⟩,⟨Z3054,(R Z7477 u123 123),Z3054,Z3054⟩⟩,⟨⟨Z747,Z4967,Z747,Z747⟩,⟨Z1624,Z5776,Z1624,Z1624⟩,⟨(R u48 Z2359 48),(R Z7050 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R Z7577 u125 125),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3639,Z7783,(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5092,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1869 u68 68),Z6314,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2628,Z7228,Z2628,Z2628⟩⟩,⟨⟨Z348,Z3886,Z348,Z348⟩,⟨(R u32 Z1221 32),Z5260,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,Z6606,Z2024,Z2024⟩,⟨Z2822,(R Z7367 u122 122),Z2822,Z2822⟩⟩,⟨⟨Z614,Z4861,Z614,Z614⟩,⟨(R u89 Z1497 89),Z5470,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2238 u123 123),(R Z6819 u68 68),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3117 57),(R Z7500 u125 125),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4985,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),(R Z5998 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z7102,Z2401,Z2401⟩,⟨Z3420,(R Z7624 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z157,Z3675,(R Z7806 u123 123),Z157⟩,⟨(R Z1119 u6 6),Z5145,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1920,Z6364,Z1920,Z1920⟩,⟨Z2677,(R Z7270 u123 123),Z2677,Z2677⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1307,Z5286,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R Z6698 u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R (R Z7395 u122 122) u123 123),Z2864,Z2864⟩⟩,⟨⟨Z654,Z4924,Z654,Z654⟩,⟨(R u32 Z1535 32),Z5562,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R (R Z6847 u68 68) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,(R Z7529 u123 123),Z3226,Z3226⟩⟩,⟨⟨(R Z933 u81 81),Z5014,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z6134,Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z7152,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,(R Z7651 u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3800,(R (R Z7832 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z1160,Z5194,Z1160,Z1160⟩,⟨Z1958,Z6418,Z1958,Z1958⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7291 u122 122) u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z507 u73 73),Z4751,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1380,Z5339,Z1380,Z1380⟩,⟨Z2156,(R Z6759 u68 68),Z2156,Z2156⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7430,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z703,Z4940,Z703,Z703⟩,⟨(R u32 Z1577 32),Z5711,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R (R Z6871 u68 68) u122 122),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7554 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z982,Z5044,Z982,Z982⟩,⟨Z1797,Z6184,Z1797,Z1797⟩,⟨(R u112 Z2474 112),Z7184,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,(R Z7679 u122 122),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7758 u125 125),(R u65 Z27 65)⟩,⟨Z1024,Z5074,Z1024,Z1024⟩,⟨Z1843,Z6258,Z1843,Z1843⟩,⟨(R u113 Z2551 113),(R Z7212 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3868,(R (R (R Z7852 u122 122) u123 123) u125 125),Z300⟩,⟨Z1192,Z5229,Z1192,Z1192⟩,⟨Z2007,(R Z6558 u122 122),Z2007,Z2007⟩,⟨Z2786,Z7339,Z2786,Z2786⟩⟩,⟨⟨(R Z561 u73 73),Z4793,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1451 96),Z5375,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,(R Z6799 u68 68),Z2204,Z2204⟩,⟨Z3068,(R Z7482 u125 125),Z3068,Z3068⟩⟩,⟨⟨Z771,Z4971,Z771,Z771⟩,⟨(R u32 Z1632 32),Z5887,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),Z7064,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7592,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,Z7787,(R u65 Z125 65)⟩,⟨Z1077,Z5105,Z1077,Z1077⟩,⟨(R (R Z1893 u5 5) u33 33),Z6330,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7235 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z352,Z4068,Z352,Z352⟩,⟨(R u96 Z1236 96),Z5264,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,(R Z6626 u125 125),Z2028,Z2028⟩,⟨Z2829,(R Z7375 u123 123),Z2829,Z2829⟩⟩,⟨⟨Z621,Z4878,Z621,Z621⟩,⟨(R u89 Z1509 89),Z5536,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2242,(R Z6825 u68 68),Z2242,Z2242⟩,⟨Z3163,Z7505,Z3163,Z3163⟩⟩,⟨⟨(R Z904 u17 17),Z4994,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1655 96),(R Z6014 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z7108,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,(R Z7628 u123 123),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R Z7810 u123 123),Z161⟩,⟨(R u70 Z1127 70),Z5152,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1925,Z6372,Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R Z7277 u125 125),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,Z4576,Z475,Z475⟩,⟨(R u89 Z1335 89),Z5291,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,(R Z6731 u68 68),Z2083,Z2083⟩,⟨Z2869,Z7402,Z2869,Z2869⟩⟩,⟨⟨(R Z666 u73 73),Z4928,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1549 96),Z5603,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R (R Z6853 u68 68) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,(R Z7537 u123 123),Z3236,Z3236⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5019,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1756,Z6150,Z1756,Z1756⟩,⟨(R u48 Z2456 48),(R Z7161 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,(R Z7658 u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3823,(R Z7836 u125 125),(R u70 Z282 70)⟩,⟨Z1165,Z5198,Z1165,Z1165⟩,⟨(R u70 Z1966 70),(R Z6438 u122 122),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2764,(R Z7304 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z512,Z4758,Z512,Z512⟩,⟨(R u89 Z1398 89),Z5345,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2162,(R (R Z6763 u68 68) u125 125),Z2162,Z2162⟩,⟨(R u57 Z2956 57),Z7444,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u70 Z715 70),Z4944,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u32 Z1581 32),Z5720,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2336,(R (R Z6875 u68 68) u122 122),Z2336,Z2336⟩,⟨Z3319,(R Z7558 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R Z986 u81 81),Z5058,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1801,Z6196,Z1801,Z1801⟩,⟨(R u112 Z2478 112),Z7192,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3521,(R (R Z7685 u122 122) u123 123),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7764 u123 123),(R u1 Z37 1)⟩,⟨(R Z1039 u68 68),Z5078,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1847,(R Z6282 u122 122),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z7217,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3877,Z320,Z320⟩,⟨Z1196,Z5236,Z1196,Z1196⟩,⟨Z2015,Z6574,Z2015,Z2015⟩,⟨Z2797,Z7355,Z2797,Z2797⟩⟩,⟨⟨Z567,Z4818,Z567,Z567⟩,⟨(R u96 Z1458 96),Z5380,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2210,(R (R Z6804 u68 68) u123 123),Z2210,Z2210⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7486 u122 122) u123 123),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z775,Z4975,Z775,Z775⟩,⟨(R u32 Z1642 32),(R Z5962 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R Z7079 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,(R Z7596 u125 125),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R Z7791 u122 122),(R u65 Z129 65)⟩,⟨(R Z1091 u81 81),Z5128,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1899,(R Z6342 u123 123),Z1899,Z1899⟩,⟨Z2667,Z7251,Z2667,Z2667⟩⟩,⟨⟨(R Z374 u6 6),Z4092,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u96 Z1244 96),Z5268,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z6646 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2834,(R Z7386 u123 123),Z2834,Z2834⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4910,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5544,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R Z6839 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z7511 u125 125),Z3182,Z3182⟩⟩,⟨⟨Z920,Z4999,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6102,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),Z7130,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,(R (R Z7632 u123 123) u125 125),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3758,(R (R Z7815 u122 122) u123 123),(R Z165 u3 3)⟩,⟨(R u70 Z1133 70),Z5167,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1948 u6 6),(R Z6390 u122 122),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2720 113),(R Z7282 u125 125),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4737,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1341 89),Z5304,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2130 u121 121),(R (R Z6745 u68 68) u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2878,(R Z7409 u123 123),Z2878,Z2878⟩⟩,⟨⟨Z671,Z4932,Z671,Z671⟩,⟨(R u96 Z1559 96),Z5635,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R Z6858 u68 68),Z2311,Z2311⟩,⟨(R Z3262 u123 123),(R Z7543 u122 122),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z967,Z5030,Z967,Z967⟩,⟨Z1762,(R Z6166 u125 125),Z1762,Z1762⟩,⟨(R u48 Z2462 48),(R Z7166 u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,(R Z7665 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3827,(R (R Z7840 u122 122) u123 123),(R u70 Z286 70)⟩,⟨Z1175,Z5202,Z1175,Z1175⟩,⟨Z1971,Z6458,Z1971,Z1971⟩,⟨Z2773,Z7314,Z2773,Z2773⟩⟩,⟨⟨Z531,Z4770,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5351,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2169,(R (R Z6776 u68 68) u122 122),Z2169,Z2169⟩,⟨Z2965,(R Z7451 u123 123),Z2965,Z2965⟩⟩,⟨⟨Z735,Z4948,Z735,Z735⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u125 125),(R (R Z6879 u68 68) u123 123),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3323,(R (R Z7564 u122 122) u123 123),Z3323,Z3323⟩⟩,⟨⟨Z993,Z5062,Z993,Z993⟩,⟨Z1813,Z6206,Z1813,Z1813⟩,⟨(R u112 Z2483 112),Z7196,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3527,Z7737,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7768 u123 123) u125 125),(R u1 Z44 1)⟩,⟨Z1044,Z5085,Z1044,Z1044⟩,⟨Z1865,Z6296,Z1865,Z1865⟩,⟨(R u113 Z2605 113),Z7222,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3881,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1200,Z5252,Z1200,Z1200⟩,⟨Z2019,(R Z6590 u122 122),Z2019,Z2019⟩,⟨Z2816,(R Z7359 u122 122),Z2816,Z2816⟩⟩,⟨⟨Z590,Z4843,Z590,Z590⟩,⟨Z1482,Z5455,Z1482,Z1482⟩,⟨Z2226,(R Z6813 u68 68),Z2226,Z2226⟩,⟨(R u57 Z3106 57),Z7491,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4979,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),(R Z5978 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z7090,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R Z7620 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z153,Z3666,(R (R Z7795 u122 122) u125 125),Z153⟩,⟨Z1096,Z5139,Z1096,Z1096⟩,⟨Z1911,Z6354,Z1911,Z1911⟩,⟨Z2673,(R Z7256 u125 125),Z2673,Z2673⟩⟩,⟨⟨(R u70 Z382 70),Z4152,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5272,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2064 112),(R Z6670 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2838,(R Z7391 u125 125),Z2838,Z2838⟩⟩,⟨⟨Z647,Z4916,Z647,Z647⟩,⟨(R u32 Z1531 32),Z5548,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6843 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3207 u122 122) u125 125),Z7525,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z927,Z5004,Z927,Z927⟩,⟨(R Z1734 u33 33),Z6118,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2430 112),(R Z7135 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,Z7647,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3762,(R Z7820 u122 122),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1141 70),Z5184,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1954 70),Z6402,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2748,(R Z7287 u122 122),Z2748,Z2748⟩⟩,⟨⟨Z501,Z4743,Z501,Z501⟩,⟨Z1368,Z5330,Z1368,Z1368⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6751 u68 68),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2891,(R Z7420 u122 122),Z2891,Z2891⟩⟩,⟨⟨(R Z693 u6 6),Z4936,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1573 32),Z5666,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R (R Z6866 u68 68) u122 122),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7548,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z972,Z5034,Z972,Z972⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6176,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2468 48),(R (R Z7171 u122 122) u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3501,(R Z7672 u125 125),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3832,(R Z7844 u123 123),(R u70 Z292 70)⟩,⟨Z1181,Z5207,Z1181,Z1181⟩,⟨Z1990,Z6470,Z1990,Z1990⟩,⟨Z2777,(R Z7319 u125 125),Z2777,Z2777⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4778,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5358,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,(R Z6783 u68 68),Z2184,Z2184⟩,⟨Z3009,(R Z7458 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z739,Z4952,Z739,Z739⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6883 u68 68) u123 123) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z7570,Z3327,Z3327⟩⟩,⟨⟨Z1001,Z5066,Z1001,Z1001⟩,⟨Z1818,(R Z6226 u123 123),Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z7202,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,Z7744,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7755,(R u65 Z20 65)⟩,⟨Z1017,Z5071,Z1017,Z1017⟩,⟨Z1827,Z6242,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z7209,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z297 70),Z3863,(R (R Z7849 u122 122) u123 123),(R u70 Z297 70)⟩,⟨Z1188,Z5225,Z1188,Z1188⟩,⟨Z2002,Z6534,Z2002,Z2002⟩,⟨Z2783,(R Z7329 u122 122),Z2783,Z2783⟩⟩,⟨⟨Z558,Z4788,Z558,Z558⟩,⟨(R u96 Z1445 96),Z5368,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2198,(R (R Z6791 u68 68) u123 123),Z2198,Z2198⟩,⟨Z3055,(R Z7478 u125 125),Z3055,Z3055⟩⟩,⟨⟨Z748,Z4968,Z748,Z748⟩,⟨(R u32 Z1627 32),Z5785,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),(R Z7051 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7589,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7784 u122 122),(R u65 Z69 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5097,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1870 u68 68),Z6318,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2645,Z7229,Z2645,Z2645⟩⟩,⟨⟨Z349,Z4012,Z349,Z349⟩,⟨(R u96 Z1229 96),Z5261,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z6614,Z2025,Z2025⟩,⟨Z2823,(R Z7368 u123 123),Z2823,Z2823⟩⟩,⟨⟨(R Z616 u68 68),Z4862,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u89 Z1498 89),Z5511,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2239 u123 123),(R Z6820 u68 68),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3118 57),Z7502,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4991,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6002 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z7103,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3422,(R Z7625 u123 123),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z158,Z3677,(R Z7807 u125 125),Z158⟩,⟨(R Z1121 u6 6),Z5146,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1922,Z6366,Z1922,Z1922⟩,⟨Z2678,(R Z7271 u125 125),Z2678,Z2678⟩⟩,⟨⟨Z470,Z4384,Z470,Z470⟩,⟨Z1327,Z5287,Z1327,Z1327⟩,⟨(R u112 Z2073 112),(R (R Z6704 u122 122) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R (R Z7396 u122 122) u125 125),Z2865,Z2865⟩⟩,⟨⟨Z658,Z4925,Z658,Z658⟩,⟨(R u96 Z1546 96),Z5563,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6848 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3232,(R Z7530 u125 125),Z3232,Z3232⟩⟩,⟨⟨(R Z934 u81 81),Z5016,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,Z6138,Z1750,Z1750⟩,⟨(R u112 Z2435 112),Z7158,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,Z7654,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,Z7833,(R u65 Z238 65)⟩,⟨Z1161,Z5195,Z1161,Z1161⟩,⟨(R u70 Z1959 70),Z6422,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2758 u53 53),(R (R Z7292 u123 123) u125 125),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R Z508 u73 73),Z4752,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1388 89),Z5340,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2158,(R Z6760 u68 68),Z2158,Z2158⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7431 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4941,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1578 32),Z5712,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,(R (R Z6872 u68 68) u123 123),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7555 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z983 u81 81),Z5046,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1798,Z6186,Z1798,Z1798⟩,⟨(R u112 Z2475 112),Z7188,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3514,(R Z7680 u123 123),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7760 u122 122),(R u65 Z30 65)⟩,⟨Z1028,Z5075,Z1028,Z1028⟩,⟨Z1844,Z6262,Z1844,Z1844⟩,⟨(R u113 Z2552 113),(R Z7213 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨Z2009,(R Z6562 u123 123),Z2009,Z2009⟩,⟨Z2787,(R Z7340 u122 122),Z2787,Z2787⟩⟩,⟨⟨(R Z562 u73 73),Z4794,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1452 96),Z5376,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,(R Z6801 u68 68),Z2205,Z2205⟩,⟨Z3075,(R Z7483 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z772,Z4972,Z772,Z772⟩,⟨(R u32 Z1633 32),Z5895,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),(R Z7065 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7593,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R Z7788 u122 122),(R u65 Z126 65)⟩,⟨Z1083,Z5110,Z1083,Z1083⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6334,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2660,(R Z7236 u123 123),Z2660,Z2660⟩⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,⟨(R u96 Z1238 96),Z5265,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,Z6630,Z2029,Z2029⟩,⟨Z2830,Z7383,Z2830,Z2830⟩⟩,⟨⟨Z622,Z4904,Z622,Z622⟩,⟨(R Z1516 u125 125),Z5537,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2243 48),(R (R Z6826 u68 68) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3175,Z7508,Z3175,Z3175⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4995,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),(R (R Z6018 u68 68) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R Z7115 u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3430,(R Z7629 u125 125),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3716,(R Z7811 u125 125),(R Z162 u3 3)⟩,⟨Z1128,Z5154,Z1128,Z1128⟩,⟨Z1929,Z6374,Z1929,Z1929⟩,⟨(R u113 Z2713 113),Z7279,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z4733,Z478,Z478⟩,⟨(R u89 Z1336 89),Z5293,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2084,(R Z6734 u68 68),Z2084,Z2084⟩,⟨Z2870,Z7403,Z2870,Z2870⟩⟩,⟨⟨(R Z667 u73 73),Z4929,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1556 96),Z5610,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R (R Z6854 u68 68) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7539,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5020,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1759,Z6154,Z1759,Z1759⟩,⟨(R u48 Z2457 48),(R Z7162 u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R Z7659 u125 125),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3824,(R Z7837 u122 122),(R u70 Z283 70)⟩,⟨Z1167,Z5199,Z1167,Z1167⟩,⟨(R u70 Z1968 70),(R Z6442 u123 123),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2769,(R Z7305 u123 123),Z2769,Z2769⟩⟩,⟨⟨Z518,Z4760,Z518,Z518⟩,⟨(R u89 Z1400 89),Z5346,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2164,(R Z6765 u68 68),Z2164,Z2164⟩,⟨Z2958,Z7446,Z2958,Z2958⟩⟩,⟨⟨Z716,Z4945,Z716,Z716⟩,⟨(R u32 Z1582 32),Z5721,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,(R (R Z6876 u68 68) u123 123),Z2339,Z2339⟩,⟨Z3320,(R Z7559 u123 123),Z3320,Z3320⟩⟩,⟨⟨(R Z988 u81 81),Z5059,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1809,Z6198,Z1809,Z1809⟩,⟨(R u112 Z2480 112),Z7193,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3522,(R (R Z7686 u122 122) u125 125),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7765 u125 125),(R u1 Z38 1)⟩,⟨(R Z1040 u68 68),Z5080,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1850,(R Z6286 u123 123),Z1850,Z1850⟩,⟨(R Z2574 u122 122),Z7219,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3878,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1197,Z5237,Z1197,Z1197⟩,⟨Z2016,Z6578,Z2016,Z2016⟩,⟨Z2807,Z7356,Z2807,Z2807⟩⟩,⟨⟨Z573,Z4820,Z573,Z573⟩,⟨Z1463,Z5381,Z1463,Z1463⟩,⟨Z2217,(R (R Z6805 u68 68) u125 125),Z2217,Z2217⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R Z7487 u122 122) u125 125),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z777,Z4976,Z777,Z777⟩,⟨(R u96 Z1643 96),(R Z5966 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R Z7080 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R Z7609 u122 122),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7792 u123 123),(R u65 Z130 65)⟩,⟨(R Z1093 u81 81),Z5132,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1900,(R Z6344 u123 123),Z1900,Z1900⟩,⟨Z2670,Z7253,Z2670,Z2670⟩⟩,⟨⟨(R Z377 u6 6),Z4100,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1245 96),Z5269,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6650 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2835,(R Z7387 u125 125),Z2835,Z2835⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4911,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5545,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R Z6840 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,Z7522,Z3184,Z3184⟩⟩,⟨⟨Z922,Z5000,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),Z7131,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3443,Z7643,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3759,(R (R Z7816 u122 122) u125 125),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1137 70),Z5173,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1950 u6 6),(R Z6394 u123 123),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2726 113),(R Z7284 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z497,Z4739,Z497,Z497⟩,⟨Z1350,Z5305,Z1350,Z1350⟩,⟨(R Z2131 u73 73),(R (R Z6746 u68 68) u123 123),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2879,(R Z7410 u125 125),Z2879,Z2879⟩⟩,⟨⟨Z677,Z4933,Z677,Z677⟩,⟨(R u96 Z1560 96),Z5638,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R Z6859 u68 68),Z2312,Z2312⟩,⟨Z3264,(R Z7544 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z968,Z5031,Z968,Z968⟩,⟨Z1763,Z6170,Z1763,Z1763⟩,⟨(R u48 Z2463 48),(R Z7168 u123 123),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3496,(R Z7666 u125 125),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3829,(R (R Z7841 u122 122) u125 125),(R u70 Z287 70)⟩,⟨Z1177,Z5203,Z1177,Z1177⟩,⟨Z1977,Z6462,Z1977,Z1977⟩,⟨Z2774,Z7315,Z2774,Z2774⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4773,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5353,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R (R Z6777 u68 68) u123 123),Z2171,Z2171⟩,⟨(R u57 Z3000 57),(R Z7452 u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z736,Z4949,Z736,Z736⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),(R (R Z6880 u68 68) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3324,(R (R Z7565 u122 122) u125 125),Z3324,Z3324⟩⟩,⟨⟨Z995,Z5063,Z995,Z995⟩,⟨Z1814,Z6210,Z1814,Z1814⟩,⟨(R u112 Z2484 112),Z7197,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3528,(R Z7738 u122 122),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3632,Z7770,(R u1 Z45 1)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5086,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1866 u68 68),Z6298,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2613 113),Z7223,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,⟨(R u32 Z1209 32),Z5253,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2020,(R Z6594 u123 123),Z2020,Z2020⟩,⟨Z2817,(R Z7360 u123 123),Z2817,Z2817⟩⟩,⟨⟨Z591,Z4853,Z591,Z591⟩,⟨Z1486,Z5459,Z1486,Z1486⟩,⟨Z2228,(R Z6814 u68 68),Z2228,Z2228⟩,⟨Z3108,Z7493,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4981,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),(R Z5982 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),(R Z7093 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R Z7621 u123 123),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z154,Z3668,(R (R Z7796 u123 123) u125 125),Z154⟩,⟨Z1100,Z5140,Z1100,Z1100⟩,⟨Z1912,Z6356,Z1912,Z1912⟩,⟨Z2674,(R Z7262 u122 122),Z2674,Z2674⟩⟩,⟨⟨(R u70 Z383 70),Z4192,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5274,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6674,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2839,(R Z7392 u122 122),Z2839,Z2839⟩⟩,⟨⟨Z648,Z4921,Z648,Z648⟩,⟨(R u32 Z1532 32),Z5549,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6844 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3208 u125 125),Z7526,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z930 u81 81),Z5006,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6122,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7136 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7648,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3763,(R Z7824 u122 122),(R u65 Z231 65)⟩,⟨Z1143,Z5185,Z1143,Z1143⟩,⟨Z1955,Z6404,Z1955,Z1955⟩,⟨Z2749,(R Z7288 u123 123),Z2749,Z2749⟩⟩,⟨⟨Z502,Z4745,Z502,Z502⟩,⟨Z1370,Z5332,Z1370,Z1370⟩,⟨Z2136,(R Z6754 u68 68),Z2136,Z2136⟩,⟨Z2892,(R Z7421 u123 123),Z2892,Z2892⟩⟩,⟨⟨(R Z695 u6 6),Z4937,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1574 32),Z5667,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,(R (R Z6868 u68 68) u125 125),Z2316,Z2316⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7549 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z979,Z5035,Z979,Z979⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6178,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z7172 u123 123) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,(R Z7675 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3854,(R Z7845 u125 125),(R u70 Z293 70)⟩,⟨Z1184,Z5211,Z1184,Z1184⟩,⟨Z1992,Z6478,Z1992,Z1992⟩,⟨Z2779,Z7320,Z2779,Z2779⟩⟩,⟨⟨Z546,Z4779,Z546,Z546⟩,⟨(R u32 Z1431 32),Z5363,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2185 u122 122),(R Z6784 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3011 57),(R Z7459 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z740,Z4956,Z740,Z740⟩,⟨(R u96 Z1606 96),Z5764,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z7039,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7571,Z3328,Z3328⟩⟩,⟨⟨Z1005,Z5067,Z1005,Z1005⟩,⟨Z1820,(R Z6227 u123 123),Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z7203,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3534,(R Z7746 u123 123),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7756 u122 122),(R u65 Z23 65)⟩,⟨Z1019,Z5072,Z1019,Z1019⟩,⟨Z1828,Z6246,Z1828,Z1828⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7210,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R u70 Z298 70),Z3864,(R (R Z7850 u122 122) u125 125),(R u70 Z298 70)⟩,⟨Z1189,Z5226,Z1189,Z1189⟩,⟨Z2004,Z6538,Z2004,Z2004⟩,⟨Z2784,(R Z7330 u123 123),Z2784,Z2784⟩⟩,⟨⟨(R Z559 u73 73),Z4789,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1446 96),Z5373,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2202,(R Z6793 u68 68),Z2202,Z2202⟩,⟨Z3056,(R Z7480 u122 122),Z3056,Z3056⟩⟩,⟨⟨Z749,Z4969,Z749,Z749⟩,⟨(R u32 Z1628 32),Z5787,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R Z7052 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7590,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7785 u123 123),(R u65 Z70 65)⟩,⟨Z1070,Z5100,Z1070,Z1070⟩,⟨Z1871,Z6322,Z1871,Z1871⟩,⟨Z2646,Z7230,Z2646,Z2646⟩⟩,⟨⟨Z350,Z4056,Z350,Z350⟩,⟨(R u96 Z1232 96),Z5262,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,(R Z6618 u122 122),Z2026,Z2026⟩,⟨Z2827,(R Z7369 u125 125),Z2827,Z2827⟩⟩,⟨⟨(R Z617 u68 68),Z4863,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u89 Z1503 89),Z5524,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2240 u123 123),(R Z6823 u68 68),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3121,Z7503,Z3121,Z3121⟩⟩,⟨⟨Z883,Z4992,Z883,Z883⟩,⟨(R u96 Z1653 96),(R Z6006 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z7105 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,(R Z7626 u125 125),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z7808,Z159⟩,⟨Z1122,Z5147,Z1122,Z1122⟩,⟨Z1923,Z6370,Z1923,Z1923⟩,⟨Z2679,Z7272,Z2679,Z2679⟩⟩,⟨⟨Z471,Z4536,Z471,Z471⟩,⟨(R Z1328 u25 25),Z5289,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2074 112),(R (R Z6708 u122 122) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,(R (R Z7397 u123 123) u125 125),Z2866,Z2866⟩⟩,⟨⟨Z660,Z4926,Z660,Z660⟩,⟨(R u96 Z1547 96),Z5564,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6851 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z7531,Z3234,Z3234⟩⟩,⟨⟨Z936,Z5017,Z936,Z936⟩,⟨Z1752,Z6142,Z1752,Z1752⟩,⟨(R u112 Z2436 112),Z7159,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,Z7655,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3820,(R Z7834 u122 122),(R u65 Z239 65)⟩,⟨Z1162,Z5196,Z1162,Z1162⟩,⟨(R u70 Z1960 70),Z6426,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7298,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z509 u73 73),Z4754,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1389 89),Z5342,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2159,(R (R Z6761 u68 68) u122 122),Z2159,Z2159⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7432 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z707,Z4942,Z707,Z707⟩,⟨(R u32 Z1579 32),Z5714,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R (R Z6873 u68 68) u125 125),Z2332,Z2332⟩,⟨Z3317,(R Z7556 u125 125),Z3317,Z3317⟩⟩,⟨⟨(R Z984 u81 81),Z5055,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1799,Z6188,Z1799,Z1799⟩,⟨(R u112 Z2476 112),Z7189,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3517,(R Z7683 u123 123),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3614,(R Z7761 u123 123),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z1036 u68 68),Z5076,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1845,Z6266,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R Z7214 u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨Z1194,Z5231,Z1194,Z1194⟩,⟨Z2010,(R Z6566 u125 125),Z2010,Z2010⟩,⟨Z2795,(R Z7341 u123 123),Z2795,Z2795⟩⟩,⟨⟨(R Z564 u73 73),Z4798,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1456 96),Z5377,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,(R Z6802 u68 68),Z2208,Z2208⟩,⟨Z3077,(R Z7484 u123 123),Z3077,Z3077⟩⟩,⟨⟨Z773,Z4973,Z773,Z773⟩,⟨(R u32 Z1635 32),(R Z5943 u122 122),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2375 112),(R Z7066 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,(R Z7594 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R Z7789 u123 123),(R u65 Z127 65)⟩,⟨(R Z1089 u81 81),Z5116,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6338 u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2664,(R Z7237 u125 125),Z2664,Z2664⟩⟩,⟨⟨Z359,Z4076,Z359,Z359⟩,⟨(R u96 Z1241 96),Z5266,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6638,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2832,Z7384,Z2832,Z2832⟩⟩,⟨⟨Z628,Z4905,Z628,Z628⟩,⟨Z1519,Z5542,Z1519,Z1519⟩,⟨(R u48 Z2248 48),(R (R Z6827 u68 68) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,(R Z7509 u122 122),Z3176,Z3176⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4996,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6022 u68 68) u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7116 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R (R Z7630 u122 122) u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3733,(R Z7813 u123 123),(R Z163 u3 3)⟩,⟨(R u70 Z1129 70),Z5156,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1930,Z6378,Z1930,Z1930⟩,⟨(R u113 Z2714 113),(R Z7280 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z480 u9 9),Z4734,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u89 Z1338 89),Z5298,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u57 Z2095 57),(R Z6738 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2872,Z7404,Z2872,Z2872⟩⟩,⟨⟨(R Z669 u73 73),Z4930,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1557 96),Z5611,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z6855 u68 68) u125 125),Z2295,Z2295⟩,⟨(R (R Z3260 u123 123) u125 125),Z7541,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5021,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1760,(R Z6158 u122 122),Z1760,Z1760⟩,⟨(R u48 Z2458 48),(R Z7164 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3491,Z7662,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3825,(R Z7838 u123 123),(R u70 Z284 70)⟩,⟨Z1170,Z5200,Z1170,Z1170⟩,⟨(R u70 Z1969 70),(R Z6446 u125 125),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2770,(R Z7306 u125 125),Z2770,Z2770⟩⟩,⟨⟨Z519,Z4763,Z519,Z519⟩,⟨(R Z1411 u123 123),Z5347,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2166,(R Z6767 u68 68),Z2166,Z2166⟩,⟨Z2959,Z7449,Z2959,Z2959⟩⟩,⟨⟨Z720,Z4946,Z720,Z720⟩,⟨(R u96 Z1599 96),Z5723,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u125 125),(R (R Z6877 u68 68) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,(R Z7562 u123 123),Z3321,Z3321⟩⟩,⟨⟨Z989,Z5060,Z989,Z989⟩,⟨Z1811,Z6202,Z1811,Z1811⟩,⟨(R u112 Z2481 112),Z7194,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3524,(R (R Z7687 u123 123) u125 125),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3618,(R (R Z7766 u122 122) u123 123),(R u1 Z39 1)⟩,⟨(R Z1041 u68 68),Z5082,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1852,(R Z6290 u125 125),Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7220,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3879,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1198,Z5242,Z1198,Z1198⟩,⟨Z2017,Z6582,Z2017,Z2017⟩,⟨(R (R Z2810 u51 51) u53 53),Z7357,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z574,Z4821,Z574,Z574⟩,⟨Z1466,Z5391,Z1466,Z1466⟩,⟨Z2219,(R Z6806 u68 68),Z2219,Z2219⟩,⟨(R Z3103 u123 123),(R (R Z7488 u123 123) u125 125),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4977,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),(R Z5970 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z7085,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R Z7610 u123 123),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3663,(R Z7793 u125 125),(R Z139 u68 68)⟩,⟨(R Z1094 u81 81),Z5133,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1905,(R Z6346 u125 125),Z1905,Z1905⟩,⟨Z2671,(R Z7254 u122 122),Z2671,Z2671⟩⟩,⟨⟨Z378,Z4128,Z378,Z378⟩,⟨(R u96 Z1247 96),Z5270,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6662 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2836,(R Z7389 u122 122),Z2836,Z2836⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4913,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5546,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6841 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3205 u122 122) u125 125),Z7523,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z923,Z5001,Z923,Z923⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z7133,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,Z7644,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3760,(R (R Z7817 u123 123) u125 125),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1138 70),Z5178,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1951,(R Z6398 u125 125),Z1951,Z1951⟩,⟨(R Z2731 u125 125),(R Z7285 u123 123),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z498,Z4740,Z498,Z498⟩,⟨(R Z1359 u122 122),Z5306,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6747 u68 68) u125 125),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2887,Z7411,Z2887,Z2887⟩⟩,⟨⟨Z678,Z4934,Z678,Z678⟩,⟨(R u96 Z1561 96),Z5658,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R (R Z6861 u68 68) u123 123),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7545 u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z970,Z5032,Z970,Z970⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨(R u48 Z2465 48),(R Z7169 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,Z7667,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3830,(R (R Z7842 u123 123) u125 125),(R u70 Z289 70)⟩,⟨Z1178,Z5205,Z1178,Z1178⟩,⟨Z1984,Z6464,Z1984,Z1984⟩,⟨Z2775,(R Z7317 u122 122),Z2775,Z2775⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4774,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5356,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2180,(R (R Z6778 u68 68) u125 125),Z2180,Z2180⟩,⟨Z3005,Z7455,Z3005,Z3005⟩⟩,⟨⟨Z737,Z4950,Z737,Z737⟩,⟨(R u96 Z1603 96),Z5744,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u125 125),(R (R (R Z6881 u68 68) u122 122) u123 123),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3325,(R (R Z7566 u123 123) u125 125),Z3325,Z3325⟩⟩,⟨⟨Z997,Z5064,Z997,Z997⟩,⟨Z1815,Z6216,Z1815,Z1815⟩,⟨(R u112 Z2485 112),Z7198,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3530,(R Z7739 u123 123),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,(R Z7774 u123 123),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5087,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1867 u68 68),Z6310,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2614 113),(R Z7225 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,(R Z6598 u125 125),Z2021,Z2021⟩,⟨Z2820,(R Z7361 u125 125),Z2820,Z2820⟩⟩,⟨⟨(R Z612 u68 68),Z4854,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1488 u25 25),Z5466,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2230,(R (R Z6816 u68 68) u123 123),Z2230,Z2230⟩,⟨Z3109,Z7494,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4983,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),(R Z5990 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),(R Z7094 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7622 u125 125),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z155,Z3670,Z7804,Z155⟩,⟨Z1102,Z5143,Z1102,Z1102⟩,⟨Z1918,Z6362,Z1918,Z1918⟩,⟨Z2675,(R Z7263 u123 123),Z2675,Z2675⟩⟩,⟨⟨(R u70 Z395 70),Z4212,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5275,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6686 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,(R Z7393 u123 123),Z2840,Z2840⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u32 Z1533 32),Z5550,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R (R Z6845 u68 68) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3210 u122 122),Z7527,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z931 u81 81),Z5007,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6130,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7139,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,(R Z7649 u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3764,(R (R Z7830 u122 122) u123 123),(R u65 Z232 65)⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z1956,Z6410,Z1956,Z1956⟩,⟨Z2750,(R Z7289 u125 125),Z2750,Z2750⟩⟩,⟨⟨Z504,Z4746,Z504,Z504⟩,⟨Z1377,Z5333,Z1377,Z1377⟩,⟨Z2144,(R Z6756 u68 68),Z2144,Z2144⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7422 u125 125),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z697 u6 6),Z4938,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1575 32),Z5693,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,(R Z6869 u68 68),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7550 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z980,Z5036,Z980,Z980⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6180,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z7174,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,(R Z7676 u123 123),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z3859,(R (R Z7846 u122 122) u123 123),(R u70 Z294 70)⟩,⟨Z1185,Z5212,Z1185,Z1185⟩,⟨Z1993,(R Z6482 u122 122),Z1993,Z1993⟩,⟨Z2780,Z7322,Z2780,Z2780⟩⟩,⟨⟨Z548,Z4783,Z548,Z548⟩,⟨(R u32 Z1432 32),Z5364,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2188 u122 122),(R Z6785 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3012 57),(R Z7460 u125 125),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z741,Z4958,Z741,Z741⟩,⟨(R u96 Z1607 96),Z5767,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z7043,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7573,Z3331,Z3331⟩⟩,⟨⟨Z1009,Z5068,Z1009,Z1009⟩,⟨Z1821,(R Z6228 u123 123),Z1821,Z1821⟩,⟨(R u113 Z2509 113),Z7205,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R Z7751 u122 122),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34501 ok34501)
