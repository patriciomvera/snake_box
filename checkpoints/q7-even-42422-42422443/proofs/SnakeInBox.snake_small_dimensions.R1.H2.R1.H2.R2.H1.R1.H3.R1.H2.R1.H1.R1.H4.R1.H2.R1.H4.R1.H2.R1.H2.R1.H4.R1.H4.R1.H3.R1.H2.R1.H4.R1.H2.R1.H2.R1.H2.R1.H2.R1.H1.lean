import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s34714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105597) (lf 9002857878166480322602) (lf 57349)) (node (lf 103914654638221) (lf 1008913529384468508) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687948871) (lf 8855446045267516456984) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 846758098034458644) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609030) (lf 3195179) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 127005875298439) (lf 981891932828155950) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197967) (lf 102266258800686) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 1004418179181199434) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187981) (lf 3539287) (lf 1187981) (lf 1187981)) (node (lf 64325255864371) (lf 1008923977362178134) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101255881) (lf 1080962874132037676) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8707908112678497615880) (lf 16712114405) (lf 16712114405))) (node (node (lf 7896026202252887867526) (lf 131952334995523) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 7379508356586416799760) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 8265123239698251857992) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 129753513033766) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1044936275599589432) (lf 1335431)) (node (lf 221207) (lf 13087752250) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 900805692213264412) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 778308) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624500363) (lf 3424565) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1080962877555081268) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646737) (lf 138550545711156) (lf 1646737) (lf 1646737)) (node (lf 1657395039200723048) (lf 7305541231908302716936) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013756563) (lf 3195235) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 1135030262339436640) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133398278171) (lf 981897974504865836) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130775) (lf 134149814779916) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 927848735286345744) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486385306) (lf 8265123208911926280208) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843361) (lf 9298167937122211463254) (lf 1843361) (lf 1843361)) (node (lf 139105067245789) (lf 111062620389426) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 8560181066288524214332) (lf 10000343173)) (node (lf 1237135) (lf 16644595832) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 7600959364060951412764) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 1004400584578973734) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973575) (lf 3195205) (lf 1140973575) (lf 1140973575)) (node (lf 11745419407) (lf 927843788759089210) (lf 11745419407) (lf 11745419407)) (node (lf 16309248211) (lf 117661166649416) (lf 16309248211) (lf 16309248211)) (node (lf 8255332435) (lf 127552476479496) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182836931263069331460) (lf 3482023) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957911) (lf 6862891436130552741904) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 9150512897748741242926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 8707908114877520871436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 878297595049787416) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665309) (lf 100065759117336) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892547) (lf 9127583752) (lf 1892547) (lf 1892547)) (node (lf 9445872510601273245884) (lf 115461338054716) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 1062977062656868420) (lf 13355901063)) (node (lf 1319057) (lf 119857706909740) (lf 1319057) (lf 1319057)) (node (lf 1663117) (lf 9150666010240467468316) (lf 1663117) (lf 1663117)) (node (lf 13429734148749317144620) (lf 1062972119954849848) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7600842263877932630150) (lf 3293515) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878454323) (lf 1080973872671359048) (lf 63225878454323) (lf 63225878454323)) (node (lf 12617996332616565440534) (lf 123159932829786) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867061) (lf 7748479262460251439112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910035) (lf 3391869) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 131951059927056) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 8855446060660679245876) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 6936804515414115024916) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 1134996726496591896) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750106329248) (lf 1116976278525018136) (lf 140750106329248) (lf 140750106329248)) (node (lf 16443580645) (lf 1004400582834143244) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 129756465823826) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548869) (lf 2105569) (lf 846774591044419634) (lf 548869)) (node (lf 121508719730829) (lf 1135014318951071772) (lf 121508719730829) (lf 121508719730829)) (node (lf 98530627489893313900199942) (lf 98966515908636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 909808494965243924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3391789) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981061849222) (lf 1135014320159031342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 131953073193006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3244381) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1135024766928781398) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711868569) (lf 1008906378532012076) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 6936642381429482881036) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619751945) (lf 878287698908119056) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648923) (lf 8264952072126085890064) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 9150593976835685220424) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 103365502009386) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8707854095871248138296) (lf 1597579)) (node (lf 516119) (lf 13826023502) (lf 516119) (lf 516119)) (node (lf 57729259970569) (lf 6641611578635998052380) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465800) (lf 13556768842) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 15944059559941) (lf 3178809) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 900827140072210486) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079569) (lf 123157516910646) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 6936642379230459625480) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 1135039058432458864) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 67626072694811) (lf 1008923970718318636) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577781975) (lf 828739301813977100) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 1008895936393117712) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504349) (lf 9298275985030361579536) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 9298239996915272777818) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 129754318340146) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 8560280145480326545468) (lf 1006706695)) (node (lf 2214830105) (lf 98966985670700) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 9298059818845317169180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1004423674323501094) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3342661) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971407) (lf 981886984287633466) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007251) (lf 136352864600136) (lf 2007251) (lf 2007251)) (node (lf 16846332147) (lf 765686708007419912) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 3277173) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 8264843985735028801552) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 8855274923874838855732) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130793) (lf 101165002326036) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 878304192119652376) (lf 12550643867) (lf 12550643867)) (node (lf 16980091061) (lf 117657945423896) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 1004403881100640264) (lf 1925283) (lf 1925283)) (node (lf 1056863) (lf 134153036005436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 8560235114981610897478) (lf 13745036271623)) (node (lf 352291) (lf 131952334995500) (lf 352291) (lf 352291)) (node (lf 1810573) (lf 12080021548) (lf 1810573) (lf 1810573)) (node (lf 139104396091621) (lf 115455096930372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035172900632860393480) (lf 3457359) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619602099) (lf 963883580894396494) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650899) (lf 131956428636256) (lf 16577650899) (lf 16577650899)) (node (lf 13724936103172250681396) (lf 9002857859474782650376) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838659603) (lf 3539325) (lf 5838659603) (lf 5838659603)) (node (lf 12416639157) (lf 819734300642869264) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 8265042167208377647162) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 7748479269057321205780) (lf 8255332443) (lf 8255332443))) (node (node (lf 85835946946058649289785356) (lf 107212853051420) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 7379508360984463310872) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 909804096918732812) (lf 7047274567) (lf 7047274567)) (node (lf 1958111) (lf 129757942218856) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1044932977064706098) (lf 77978150488493595035746308)) (node (lf 8117414157133615939724) (lf 1597484) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 113260167282716) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 1062972117538930708) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3506479) (lf 9597722763) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 900818892459933748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695889) (lf 102266661453876) (lf 1695889) (lf 1695889)) (node (lf 8855513644349823500462) (lf 1099000918718709842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (node (lf 11363716797751741530132) (lf 1080983770423492698) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2040009) (lf 927851479636181036) (lf 2040009) (lf 2040009)) (node (lf 8121147507) (lf 101164465455116) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428896601853558792) (lf 107212047745040) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 9297996761853464100880) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 9298276015816687157320) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 120957688315946) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3293449) (lf 9003074058645175894072) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 14631329882) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 8043591149838238384156) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 14764728412) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3391803) (lf 86321394720907) (lf 86321394720907)) (node (lf 1351139265865949196) (lf 981891933365026870) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 50033618214931) (lf 109963645616186) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 8559955857719852957704) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944596496389) (lf 3178861) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675319574676) (lf 83572547584016) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003542139083) (lf 1080987063388209196) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 7453331359479384997900) (lf 2039929) (lf 2039929))) (node (node (lf 10805780617) (lf 1116999919636250640) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860061) (lf 7379400274593406222360) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 9298276029010826690656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 108863999754296) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 909835981346619460) (lf 4765048839)) (node (lf 6509830169) (lf 102265520603180) (lf 6509830169) (lf 6509830169)) (node (lf 14698537163) (lf 9298122869240100470812) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 1099000916034355242) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3293511) (lf 9731956875) (lf 9731956875)) (node (lf 1974447) (lf 1080971125435793466) (lf 1974447) (lf 1974447)) (node (lf 16443400341) (lf 123159127523406) (lf 16443400341) (lf 16443400341)) (node (lf 16577880243) (lf 7305712368694143107080) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 3424633) (lf 10268876933) (lf 10268876933)) (node (lf 828762948696850582) (lf 98965710602256) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1567320846489067610) (lf 9298059832039456702516) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956283577) (lf 111060607123476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627467) (lf 963859940656201752) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 136349643374616) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1004423672310235144) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 15570108484) (lf 974959) (lf 974959)))) (node (node (node (lf 40133852274697) (lf 3490079) (lf 8707854105766852788298) (lf 40133852274697)) (node (lf 1466531) (lf 138549404860460) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 13825065004) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 129749620613188) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971768328) (lf 3195219) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 6863008549520194945170) (lf 1008919579315667022) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 138554572243056) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 7453376393276635529224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893319) (lf 3441023) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 963849490866208784) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 8855419042361449857082) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 8560181044298291658772) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 837759151358033948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 9297969744653746339864) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1062926485121916940) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 8707691956389057855526) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8560136028093227171896) (lf 1335429)) (node (lf 270359) (lf 13087703092) (lf 270359) (lf 270359)) (node (lf 7896134315035445444742) (lf 131951865233436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 14966669354) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3227955) (lf 11476787339) (lf 11476787339)) (node (lf 129204361715851) (lf 963877534721294388) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190289) (lf 119858847760436) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 76974940848136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 1080987066810892384) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711753881) (lf 1080973869248479276) (lf 16711753881) (lf 16711753881)) (node (lf 7986798647) (lf 115458116829196) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462613) (lf 837759150552727568) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260044443) (lf 8265069165716397735952) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 9298167932724164952142) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658288700) (lf 101167015591986) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 990895278289092668) (lf 1409392645)) (node (lf 1826977) (lf 16107462768) (lf 1826977) (lf 1826977)) (node (lf 1646729) (lf 7896026204447548293148) (lf 1646729) (lf 1646729)) (node (lf 8255266859) (lf 15838576735) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537246853) (lf 3522875) (lf 10537246853) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 1135007172595253302) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 131953878499386) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105585) (lf 103363220307976) (lf 2105585) (lf 2105585))) (node (node (lf 10182728842672787832836) (lf 3375473) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 8264825971336519286800) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 1135039055815114796) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515496) (lf 9002857861673805905932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 10939990040) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 9297861658262689251352) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 122609640030271) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 127555697705016) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 1098987168514752580) (lf 13355786375)) (node (lf 1319069) (lf 113260637044780) (lf 1319069) (lf 1319069)) (node (lf 14698504331) (lf 9298140883638609985564) (lf 14698504331) (lf 14698504331)) (node (lf 62129722662957) (lf 122607895085112) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892706443) (lf 3162443) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 927851485340483656) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 123159664394326) (lf 134155184259220) (lf 134155184259220)) (node (lf 9224480056519836713138) (lf 8560117987306438590472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 3539321) (lf 12147990677) (lf 12147990677)) (node (lf 1107986125593821334) (lf 113259361976336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 8855401024664405458996) (lf 15101305051) (lf 15101305051)) (node (lf 141303956185273) (lf 134150351650836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 927825091356885016) (lf 1548449) (lf 1548449)) (node (lf 7852630117) (lf 9396019212) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 129755660517446) (lf 2105591) (lf 2105591)))) (node (node (node (lf 684626317392527492) (lf 3260711) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144912192639614982) (lf 878304193596047406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 16107044908) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960527) (lf 1004423676470984774) (lf 7449960527) (lf 7449960527))) (node (node (lf 88520417976457) (lf 3359063) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 1117005970372755534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843415) (lf 1135002771930857516) (lf 1843415) (lf 1843415)) (node (lf 16443662517) (lf 9002902895471056437256) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429642899) (lf 107212584542232) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 1134986279256424464) (lf 16711622809) (lf 16711622809)) (node (lf 1810589) (lf 7896134315027861192776) (lf 1810589) (lf 1810589)) (node (lf 16846315739) (lf 101166210285606) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 963877533110681628) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940559313576148996) (lf 8043708241229526974488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 747678908379611156) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 8560118005998136262698) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 90117) (lf 17249018097) (lf 891806189405896746) (lf 90117)) (node (lf 103914386137229) (lf 1080953531236483100) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834057990151) (lf 9298167903037351002136) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 81370236354580) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609028) (lf 3244331) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 819750800901554310) (lf 1008913530592428078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 109962840309806) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 990902975072010314) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 33538661834773) (lf 1080981569252753494) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711950551) (lf 1135006070465789996) (lf 16711950551) (lf 16711950551)) (node (lf 136905641205941) (lf 9003056017858387312648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1253401) (lf 138551552344099) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 7600869285471334072336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 9150566955237920948296) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 134151559610406) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1062950674377506872) (lf 1597575)) (node (lf 221199) (lf 13423108168) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 981870486713892892) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 1826884) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 1080971125033140276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1974497) (lf 109963377180726) (lf 1974497) (lf 1974497)) (node (lf 1657395039200706664) (lf 8117197971152999383048) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161240211) (lf 3309923) (lf 14161240211) (lf 14161240211)) (node (lf 134702859493557) (lf 1135030264486920288) (lf 134702859493557) (lf 134702859493557)) (node (lf 67626206978123) (lf 1008919572671741996) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130743) (lf 6789149493632830849036) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 963877532305375248) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 9298140877041540218896) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 8855446081551400173658) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 115460666966066) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000375941) (lf 3490065) (lf 8117477222917199183932) (lf 10000375941)) (node (lf 1826967) (lf 16912769148) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 8043681221830785957916) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3227973) (lf 3154255887) (lf 3154255887)) (node (lf 16040452263) (lf 927848738104918074) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 119860189937736) (lf 14698569875) (lf 14698569875)) (node (lf 8255332403) (lf 129751499767816) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190675) (lf 3506545) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 7600761199080276983824) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 8265105211006091182126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710125199416) (lf 91269397528596) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85232590957988797898440714) (lf 878300893584719896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021045) (lf 102264782405656) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892515) (lf 14966390792) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 120958896275516) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 1099005860212703300) (lf 13356032135)) (node (lf 1843361) (lf 119859854393388) (lf 1843361) (lf 1843361)) (node (lf 14832722061) (lf 9298239962830412316700) (lf 14832722061) (lf 14832722061)) (node (lf 13429788191944845590572) (lf 1099000916973879352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 1080973874818842696) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 131956025983066) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306044981) (lf 8117414143935113560072) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1677910023) (lf 3416479) (lf 1677910023) (lf 1677910023)) (node (lf 66524279119897) (lf 136349106503696) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853149) (lf 9298167918430513791028) (lf 14832853149) (lf 14832853149)) (node (lf 8389615731) (lf 8117396136133673811988) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 1135014318682636312) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 1134990677302935576) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1004403881369075724) (lf 16443613413) (lf 16443613413)) (node (lf 2056415) (lf 127558113624156) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 8707709977384637136946) (lf 90119)) (node (lf 6936696433977169445004) (lf 360483) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 100066027552796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 990873288258060308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885804043) (lf 3457325) (lf 2885804043) (lf 2885804043)) (node (lf 8486322024707295297670) (lf 878301994975412276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695945) (lf 136351119769646) (lf 1695945) (lf 1695945)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3277149) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 1008926174237950042) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843401) (lf 1135007169977434156) (lf 1843401) (lf 1843401)) (node (lf 16443547829) (lf 91268860657676) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759285257) (lf 10939924496) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 8855247882485865283600) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 9298167929425630068808) (lf 1827035) (lf 1827035)) (node (lf 70926889558109) (lf 11409063978) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335443) (lf 3211529) (lf 9003002001051137835064) (lf 1335443)) (node (lf 778263) (lf 14362632278) (lf 778263) (lf 778263)) (node (lf 1477237857281687560) (lf 7379481341585722294300) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1117024664621449416) (lf 14966931530) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 24740957921293) (lf 3309881) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 927841589735833654) (lf 59927477723149) (lf 59927477723149)) (node (lf 1080987069697294480) (lf 131953610063926) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194345) (lf 666607516205088776) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944596496403) (lf 3309929) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675520925874) (lf 1135039060579942512) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 104576584825608357357961242) (lf 1135024762163740716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876937) (lf 1008913528579162128) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860085) (lf 85772107743256) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 9298276025712291807322) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 134152364916786) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 8707908141265799938108) (lf 1543577607)) (node (lf 2214830097) (lf 107214463729708) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 8043708243428550230044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 1044926379995160614) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 3162439) (lf 3154239495) (lf 3154239495)) (node (lf 131403384938639) (lf 981891933633462330) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728661) (lf 138551887888456) (lf 1728661) (lf 1728661)) (node (lf 16443662547) (lf 7305676339897124077576) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925139) (lf 3309941) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 9150287701274697891856) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 9297996781644673400884) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 103364025614356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 900827138058944536) (lf 14698127515) (lf 14698127515)) (node (lf 16980091037) (lf 119856968712216) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 122604673859592) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 13288128580) (lf 1007735) (lf 1007735)))) (node (node (node (lf 40133315338247) (lf 3359007) (lf 8560280150977884684358) (lf 40133315338247)) (node (lf 417827) (lf 131954482479148) (lf 417827) (lf 417827)) (node (lf 1941645) (lf 12214255660) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 122609640030276) (lf 16980517101) (lf 16980517101))) (node (node (lf 1224988445433233416) (lf 3490127) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617462112403) (lf 963883583041880142) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 136354475212896) (lf 16577650887) (lf 16577650887)) (node (lf 13724918087124272316468) (lf 990866690986770440) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659591) (lf 3359103) (lf 5838659591) (lf 5838659591)) (node (lf 101717107974297) (lf 837748699420786704) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843421) (lf 9150485882748046737466) (lf 1843421) (lf 1843421)) (node (lf 8255332411) (lf 8117414150532183326740) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127537679366701088780) (lf 878297595318222876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 8043591147639215128600) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 945832893937762316) (lf 7047274535) (lf 7047274535)) (node (lf 1153058960071049438) (lf 134155988795496) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 8560181060790966075442) (lf 1106053)) (node (lf 8117414155484147122316) (lf 11678277678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 117658213859356) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 1099000914557960212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403029131) (lf 3522863) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 900827139937992756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174932169) (lf 109963242962996) (lf 16174932169) (lf 16174932169)) (node (lf 1974385) (lf 1062970465587028060) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3408225) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966136852) (lf 1117012567442522202) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1646745) (lf 963880277192015916) (lf 1646745) (lf 1646745)) (node (lf 8121147495) (lf 103363488743436) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598984) (lf 810737552788455440) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 7600959357463881646096) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922204) (lf 8265105228598277226574) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68726792364093) (lf 127554758180906) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3326217) (lf 891816085010546748) (lf 872488965)) (node (lf 1319067) (lf 15033720928) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 8264952078723155656732) (lf 15638012103) (lf 15638012103)) (node (lf 7449960523) (lf 14967079004) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246859) (lf 3440955) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 1008906383028650038) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 113262180548666) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952557) (lf 93467615510536) (lf 17248952557) (lf 17248952557))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675520925844) (lf 684626311150501904) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 138003542139035) (lf 1117015860944044076) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440393833) (lf 7748479264659274694668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416458905) (lf 1134996725959720976) (lf 12416458905) (lf 12416458905)) (node (lf 33538661785629) (lf 8043483061248158040088) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 9298276037806919712880) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 111063023042616) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 945864778902454340) (lf 9597689991)) (node (lf 6509830161) (lf 107214866432044) (lf 6509830161) (lf 6509830161)) (node (lf 15772278987) (lf 8265123215508996046876) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1004403883919212594) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3375433) (lf 9731956871) (lf 9731956871)) (node (lf 16174669969) (lf 1116999922454822970) (lf 16174669969) (lf 16174669969)) (node (lf 2007261) (lf 131955220676686) (lf 2007261) (lf 2007261)) (node (lf 16846315731) (lf 8560090965708674318344) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147957909) (lf 3449251) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675685277862) (lf 100065222246416) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1567305453124927516) (lf 8043708256622689763380) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16712114409) (lf 120956211920916) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 963877532842246168) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 138548666662936) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1044909887320743944) (lf 7315726437) (lf 7315726437)) (node (lf 909407) (lf 15838576708) (lf 909407) (lf 909407)))) (node (node (node (lf 79791760533807327459983364) (lf 3522847) (lf 9003074085033454960744) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 138551552344108) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 14362001452) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 134155384815684) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956877) (lf 3227987) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273753084066) (lf 1080977171206242382) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 138555109113976) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 7748524298456525225992) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 981863889644126224) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304989) (lf 9298140900131284402234) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 8117513229723985657876) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 878304192388087836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259681833026) (lf 8043618169236979400728) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040927463) (lf 1099000914021089292) (lf 16040927463) (lf 16040927463)) (node (lf 8658067553) (lf 846767993974652966) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8707709980683172020280) (lf 1597573)) (node (lf 270351) (lf 12215148598) (lf 270351) (lf 270351)) (node (lf 8486430125394151096454) (lf 136349911810076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 14966734898) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624270987) (lf 3277107) (lf 13624270987) (lf 13624270987)) (node (lf 837765199679471754) (lf 981891933230809140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932113) (lf 123157382692916) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 6789032397843495747592) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 1080987068958376032) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867253129368) (lf 1117002666804314156) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7986667575) (lf 120955675049996) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 878304191582781456) (lf 10268893333) (lf 10268893333)) (node (lf 846779546229620890) (lf 9298086833846011674640) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585337444088922144) (lf 9298276019115222040654) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672121417788) (lf 103366038880306) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 1044938474622844988) (lf 4630618117)) (node (lf 1269911) (lf 16107044931) (lf 1269911) (lf 1269911)) (node (lf 15638012041) (lf 7379535384781250838556) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 15839518828) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3350935) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 1135014320695902262) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 136351925076026) (lf 14698602707) (lf 14698602707)) (node (lf 1990771) (lf 9127362568) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931263069331474) (lf 3408241) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407855638) (lf 85771570872336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1135043453861691436) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445950943288) (lf 891789696731480076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 13087473688) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 10200907800) (lf 12685107381) (lf 12685107381)) (node (lf 1876131) (lf 630578720997998600) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 129754720993336) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 1098989367538040900) (lf 11208351879)) (node (lf 15100813469) (lf 113262784528428) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 8855446047466539712540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1004411580903374904) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3195211) (lf 11745222791) (lf 11745222791)) (node (lf 32439284441139) (lf 963880284506996808) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 131955757547606) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 3187075) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 117657408552976) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8265123228703135580212) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018041) (lf 6936741465019331723284) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537051025429) (lf 1080953530968047640) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105533) (lf 963853888912719896) (lf 2105533) (lf 2105533)) (node (lf 7315693637) (lf 14966423564) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 134153707094086) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7379382255801213173892) (lf 3309863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 900827139535339566) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 16643981356) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927727) (lf 1062958370959122502) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3424599) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1135020368882270286) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 900818886352863276) (lf 1761481) (lf 1761481)) (node (lf 139104933028069) (lf 8560199052099731406856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 10939293740) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628740248) (lf 6641611572038928285712) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980353181) (lf 8043708267617806041160) (lf 16980353181) (lf 16980353181)) (node (lf 16846315707) (lf 103365233573926) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 981874339434151964) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221259480481796) (lf 8265123213309972791320) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 1004400583371014164) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 846770192997908522) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 155653) (lf 2105593) (lf 1044928579018194986) (lf 155653)) (node (lf 121506572181645) (lf 1080971123422527516) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 10469343260) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266164902) (lf 122605479165972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3260715) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652258) (lf 1080971124630487086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893165199) (lf 113261375242286) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 1004423676739420234) (lf 16175194287) (lf 16175194287))) (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (node (lf 64325524299827) (lf 1080981571400237142) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101255833) (lf 900819985864507436) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 81373255860236) (lf 16712114357) (lf 16712114357))) (node (node (lf 13745439023113) (lf 878285499884830736) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 7896017190651223769104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 9298140907827865796680) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 97867943788586) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8560181064089500958776) (lf 1204363)) (node (lf 778267) (lf 13423370312) (lf 778267) (lf 778267)) (node (lf 40136939708425) (lf 1008892084880769052) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 13288333382) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 1135006073083625524) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843345) (lf 117659958689846) (lf 1843345) (lf 1843345)) (node (lf 132507192107241) (lf 8559919828922833928200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3342691) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 1117024659922944112) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398212635) (lf 1135020364117164076) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880279) (lf 6936777489418304241676) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349909) (lf 981874338628845584) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 9298167898639304491024) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 9150593986731289870426) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 120958225186866) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 81373256810629) (lf 3522833) (lf 8117513251714218213436) (lf 81373256810629)) (node (lf 999887088542466190) (lf 16913031292) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 58829174300683) (lf 8265042150715703230492) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726059) (lf 1004413778718703654) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3260741) (lf 5301739535) (lf 5301739535)) (node (lf 16040452239) (lf 963872585778118714) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 123158724870216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 134149546344456) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876947) (lf 3539313) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 7895909104260166680592) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 6863008549512073887796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130805) (lf 93468420816916) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361555) (lf 878301993096364056) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 109961363914776) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 747672311309844488) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 127555966140476) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 1099008059235991620) (lf 7305658333200028598407)) (node (lf 1335331) (lf 123156241842220) (lf 1335331) (lf 1335331)) (node (lf 15906463885) (lf 9298275991627431346204) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 1062952873400983612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 3359055) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 1117002671837872200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 136354072559706) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329300533) (lf 8560136001704948105224) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691192343) (lf 3441021) (lf 3691192343) (lf 3691192343)) (node (lf 1405154423445291032) (lf 138548129792016) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16980353243) (lf 9298239976024551850036) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 7305757411287486660628) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 10940022812) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 7379481339386699038744) (lf 565315) (lf 565315)) (node (lf 134156258181349) (lf 846753702135431180) (lf 134156258181349) (lf 134156258181349)) (node (lf 2023663) (lf 129757136912476) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 891810587452407858) (lf 155655)) (node (lf 8117288054694580748428) (lf 1335340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 102265050841116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1044916484390510612) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033385995) (lf 3359023) (lf 5033385995) (lf 5033385995)) (node (lf 1400875) (lf 837768497676632116) (lf 1400875) (lf 1400875)) (node (lf 1843407) (lf 138550143057966) (lf 1843407) (lf 1843407)) (node (lf 16040911023) (lf 1062964968028889170) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3342685) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 1008926176385433690) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040033) (lf 900822184887795756) (lf 2040033) (lf 2040033)) (node (lf 9298276040563618513076) (lf 93467883945996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330320810210796666888) (lf 13087408144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 9297969740255699828752) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 9150666034429723279432) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 108863060230186) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3227913) (lf 8707908139066776682552) (lf 1597587)) (node (lf 516111) (lf 14362894422) (lf 516111) (lf 516111)) (node (lf 1646791) (lf 6715425576528734748700) (lf 1646791) (lf 1646791)) (node (lf 1925227) (lf 14093639762) (lf 1925227) (lf 1925227))) (node (node (lf 9887580933094851559428) (lf 3326265) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351139265865949226) (lf 927848737836482614) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1728595) (lf 136351656640566) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 7305577260705321746440) (lf 1974511) (lf 1974511))) (node (node (lf 29138736029715) (lf 3342697) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 1135043458626453624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357895706) (lf 1008926169741606956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 8560117989505461846028) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1080953530431176720) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 702645107706527768) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 9150666047623862812768) (lf 942187) (lf 942187)) (node (lf 141304224653501) (lf 103366441533496) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 9003056046445689634876) (lf 2617319431)) (node (lf 6509830173) (lf 100066497314860) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 8265069172313467502620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1062940778773078054) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3211591) (lf 5301723143) (lf 5301723143)) (node (lf 1071952929991475342) (lf 1008908582051905594) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482323) (lf 117661569302606) (lf 16443482323) (lf 16443482323)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537345173) (lf 3252619) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418967) (lf 9297861653864642740240) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605853) (lf 8043681235024925491252) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130745) (lf 9932668948) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627475) (lf 927831143637172248) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971869) (lf 123155503644696) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990819) (lf 1004413776705437704) (lf 1990819) (lf 1990819)) (node (lf 1007727) (lf 13556596804) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271621) (lf 3440927) (lf 8707908146763358076998) (lf 13745036271621)) (node (lf 1368227) (lf 136350381572140) (lf 1368227) (lf 1368227)) (node (lf 15906611341) (lf 12482723884) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 120952655151172) (lf 16980484325) (lf 16980484325))) (node (node (lf 1224996691971784716) (lf 3539279) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816485367955) (lf 981897981551394894) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430036119) (lf 138553498501216) (lf 14430036119) (lf 14430036119)) (node (lf 13724936101522781798452) (lf 1062924286098440200) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 3383707) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 900799095143497744) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980386013) (lf 9298059835337991585850) (lf 16980386013) (lf 16980386013)) (node (lf 8255266907) (lf 891794094777991188) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736280084) (lf 878300893853155356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 8264952076524132401176) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 990868890211549196) (lf 7449927719) (lf 7449927719)) (node (lf 2105473) (lf 134156257230956) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 846777889579302968) (lf 1138821)) (node (lf 8117414157133615890572) (lf 13087653934) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 119857237147676) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004680) (lf 11140849702) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476770955) (lf 3162419) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 927840490224205876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893181585) (lf 113261777895476) (lf 13893181585) (lf 13893181585)) (node (lf 62129856946281) (lf 1099000919389798492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 1135026963804553306) (lf 103916265447603) (lf 103916265447603)) (node (lf 2039961) (lf 981894675969933356) (lf 2039961) (lf 2039961)) (node (lf 8121147479) (lf 9395798028) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345582600) (lf 878300893047848976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109995) (lf 8265042144118633463824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348640) (lf 8265123242996786741326) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792889672658419804) (lf 129753781469226) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 909830483788464188) (lf 1409359877)) (node (lf 1319063) (lf 15033983072) (lf 1319063) (lf 1319063)) (node (lf 13490512009) (lf 8855247889082935050268) (lf 13490512009) (lf 13490512009)) (node (lf 7449960491) (lf 15570108511) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321394720901) (lf 3473723) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 1008913531129298998) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470404365078690807826) (lf 117660227125306) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974509) (lf 97865662087176) (lf 1974509) (lf 1974509))) (node (node (lf 29138736029701) (lf 3309933) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 6641512492847125954576) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 1135030259721961516) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926621122665) (lf 8117414146134136815628) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393353) (lf 1135014318145765392) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810925) (lf 8264843990133075312664) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 1826879) (lf 1925349) (lf 1925349)) (node (lf 139104664395965) (lf 115461069619256) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 990900775847247940) (lf 10134560903)) (node (lf 10805813401) (lf 109962102112300) (lf 10805813401) (lf 10805813401)) (node (lf 13893197963) (lf 8855419025868775440412) (lf 13893197963) (lf 13893197963)) (node (lf 68726792478765) (lf 122607492431922) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892722831) (lf 3457353) (lf 13892722831) (lf 13892722831)) (node (lf 1974417) (lf 1135009371618508858) (lf 1974417) (lf 1974417)) (node (lf 1810581) (lf 136353267253326) (lf 1810581) (lf 1810581)) (node (lf 16846315699) (lf 828737102790721544) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626117) (lf 3473785) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685277846) (lf 102264245534736) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1567320846287716380) (lf 8855364995867386429492) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16712114361) (lf 127553281785876) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373275) (lf 981891931351760920) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 810731499300421656) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1099000913752653832) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 16375513156) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 878300895061114926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 14630469676) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3277139) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 1080977173353726030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 900815587817930796) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 8117459179931387346952) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429659287) (lf 3539327) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1008885487811002384) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 9298167921729048674362) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 93469628776486) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 900827138327379996) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459205866317692932) (lf 8043681219631762702360) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577798375) (lf 9932890132) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 8707709970787567370278) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 9002857885863061717048) (lf 1138823)) (node (lf 516129) (lf 13087719478) (lf 516129) (lf 516129)) (node (lf 8486466154191170060422) (lf 138548935098396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 14966784056) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 3309875) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422562) (lf 1008905283517022260) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843401) (lf 131953475846196) (lf 1843401) (lf 1843401)) (node (lf 1657386792662171752) (lf 6936606350433440595976) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 3539297) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 1117015863829921888) (lf 134702859460787) (lf 134702859460787)) (node (lf 1794139) (lf 1135017065582231596) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 127552744914956) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462601) (lf 900827137522073616) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126003273486450858) (lf 8265105194513416765456) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843421) (lf 8265123247394833252438) (lf 1843421) (lf 1843421)) (node (lf 114852675792886373586534460) (lf 11945934898) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 1062952873400762428) (lf 4630683653)) (node (lf 1269903) (lf 16107724912) (lf 1269903) (lf 1269903)) (node (lf 15638012041) (lf 9150422815860589019164) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261412394) (lf 16375513183) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 11745452175) (lf 900822190994817082) (lf 11745452175) (lf 11745452175)) (node (lf 16309215443) (lf 138550948364346) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 108860778528776) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836929063844724740) (lf 3441009) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 6420169578360718196752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 8265042160611307880494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515448) (lf 1044912086343778316) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107144219) (lf 89620398571544) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 95667712540696) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 666607518017028104) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 134152767569976) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3244315) (lf 1044956066809086020) (lf 13355835527)) (node (lf 10805780625) (lf 117658683621420) (lf 10805780625) (lf 10805780625)) (node (lf 1810635) (lf 9150593952646429409308) (lf 1810635) (lf 1810635)) (node (lf 68726792429613) (lf 1004418177973239864) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892706439) (lf 3244363) (lf 13892706439) (lf 13892706439)) (node (lf 63225610018867) (lf 981894683016511560) (lf 63225610018867) (lf 63225610018867)) (node (lf 65426781003847) (lf 136353804124246) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 846751501300236296) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 119856431841296) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 8855419039062914973748) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712016057) (lf 8117333085738890510356) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237069837) (lf 1080971123154092056) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 981868287690637336) (lf 1515681) (lf 1515681)) (node (lf 7852564549) (lf 765688908842614796) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 127556905664586) (lf 2105567) (lf 2105567)))) (node (node (node (lf 900799099506311300) (lf 3326247) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875364007) (lf 927848737299611694) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 16912449580) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 1099000917913403462) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3473751) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286643) (lf 981902379597906006) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040023) (lf 927840484519739436) (lf 2040023) (lf 2040023)) (node (lf 16980582645) (lf 8560235080896750436360) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 107214463729699) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 6715425569931664982032) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 8043744296414825070664) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 11140628518) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 981891931620196380) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 8855419023669752184856) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 828743699524943892) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 7453331375972059414570) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 2105585) (lf 8560181056392919564330) (lf 286725)) (node (lf 121508719730837) (lf 1116999920441557020) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768226848834) (lf 95667980976156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 891794096455729172) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3309867) (lf 2885787659) (lf 2885787659)) (node (lf 1035923583015338118) (lf 1116999921649516590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714383) (lf 123156980039726) (lf 16040714383) (lf 16040714383)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 1117010368419266646) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430052505) (lf 963870381587218476) (lf 14430052505) (lf 14430052505)) (node (lf 16980549861) (lf 6789068428839538032652) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301653) (lf 734172510832263184) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648939) (lf 8043591143241168617488) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 8855446071655795523656) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 101166478721066) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8560280143281303289912) (lf 1335435)) (node (lf 188431) (lf 13825761358) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 1134992876326191132) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 14966898758) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 15944059559947) (lf 3506487) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723179) (lf 837769597188259894) (lf 59927477723179) (lf 59927477723179)) (node (lf 1974417) (lf 119858981978166) (lf 1974417) (lf 1974417)) (node (lf 16175194349) (lf 81372987424776) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 1117024662070427760) (lf 134702859460757) (lf 134702859460757)) (node (lf 50033349713947) (lf 981902372551442476) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 6936804511016068513804) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780629) (lf 981891930814890000) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 9298239956233342550032) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 9298167939321234718810) (lf 942181) (lf 942181)) (node (lf 139105067049149) (lf 127555295051826) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1105927) (lf 3178773) (lf 8560235109484052758588) (lf 1105927)) (node (lf 1318945) (lf 107214061027372) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 9150485866255372320796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1004418176765280294) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3293509) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 963877535123947578) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810643) (lf 131954818023496) (lf 1810643) (lf 1810643)) (node (lf 16577896691) (lf 6789167505832317108232) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 3178869) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 8043483056850111528976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 8264979113515059462196) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 97866467393556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 837759151089598488) (lf 10537361547) (lf 10537361547)) (node (lf 12685058205) (lf 113259898847256) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1004400582565707784) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 129754989428796) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1122313) (lf 3490077) (lf 8560199086184591867974) (lf 1122313)) (node (lf 319523) (lf 123158389325868) (lf 319523) (lf 319523)) (node (lf 1941725) (lf 11677319212) (lf 1941725) (lf 1941725)) (node (lf 16980484331) (lf 111057050353732) (lf 16980484331) (lf 16980484331))) (node (node (lf 18143082815497) (lf 3440975) (lf 18143082815497) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 1135017070347386952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134471) (lf 138553095848026) (lf 14430134471) (lf 14430134471)) (node (lf 13724936103172250681444) (lf 8707709954294892953608) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 3473789) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058262892568) (lf 810727101253910544) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 14832853149) (lf 8043681238323460374586) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 7453331363877431509012) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 13087506460) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 6862999526919656341528) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 76972189843468) (lf 1892455) (lf 1892455)) (node (lf 2023647) (lf 134155183489116) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 945853783786160178) (lf 155659)) (node (lf 8117414157133615939732) (lf 548908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 109961632350236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820872) (lf 1062930883168428052) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033517067) (lf 3408175) (lf 5033517067) (lf 5033517067)) (node (lf 32438747504683) (lf 878304193998700596) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974479) (lf 100067638165556) (lf 1974479) (lf 1974479)) (node (lf 16040714415) (lf 1062972121699680338) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (node (lf 64325524299797) (lf 1080983768276009050) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843353) (lf 1008908577555300396) (lf 1843353) (lf 1843353)) (node (lf 2023543) (lf 97865930522636) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598996) (lf 89619861700624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 7600896307069098344464) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 9298239987019668127816) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 115460130095146) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 9003056044246666379320) (lf 7158066364012550996100)) (node (lf 778255) (lf 14631067738) (lf 778255) (lf 778255)) (node (lf 15638012103) (lf 7896017197248293535772) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 14966997074) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997285959254020) (lf 3359035) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 963877534855512118) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 63228026216531) (lf 138550679928886) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177961) (lf 8117233999950018412552) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004465171) (lf 3506539) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296319124) (lf 5756068777307456864272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825607806998102042) (lf 1135026961187029036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9150697582724241866934) (lf 846753700323491852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715631349897) (lf 1080971122617221136) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860077) (lf 6641530511643681980440) (lf 68723570860077) (lf 68723570860077)) (node (lf 876579) (lf 9298240000213807661152) (lf 876579) (lf 876579)) (node (lf 141304224522429) (lf 12348588088) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764803079) (lf 3326229) (lf 9003074060844199149628) (lf 4764803079)) (node (lf 2214797329) (lf 107214597963820) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 9298086840443081441308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1099000915765919782) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3260743) (lf 5301985295) (lf 5301985295)) (node (lf 1433745) (lf 1080966176089964602) (lf 1433745) (lf 1433745)) (node (lf 14832787605) (lf 119860592590926) (lf 14832787605) (lf 14832787605)) (node (lf 16577880275) (lf 801715505026449416) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 3375481) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 9664036880) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 8265042163909842763828) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 108861583835156) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 927848735823216664) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429913244) (lf 131951596797976) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8929278100447367282850) (lf 1004418174752014344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007711) (lf 14764703812) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133315338245) (lf 3473695) (lf 9003056051943247773766) (lf 40133315338245)) (node (lf 1400995) (lf 136352529055788) (lf 1400995) (lf 1400995)) (node (lf 129757137682572) (lf 13422362668) (lf 129757137682572) (lf 129757137682572)) (node (lf 1135039063399416036) (lf 122610311200836) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1224996691971784712) (lf 3162451) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 133603213615283) (lf 1008919577168183374) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650839) (lf 136355548954736) (lf 16577650839) (lf 16577650839)) (node (lf 13724936103172250566708) (lf 1098953083654275080) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 927820693310373904) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 8265105217603160948794) (lf 15101304989) (lf 15101304989)) (node (lf 8255135803) (lf 1044916484390289428) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 878301993364799516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 8855247886883911794712) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1044912086343999500) (lf 7986798663) (lf 7986798663)) (node (lf 8658067577) (lf 7305739406784581795878) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 8117414170323392626744) (lf 1204357)) (node (lf 270363) (lf 12080930868) (lf 270363) (lf 270363)) (node (lf 8486466157489772093634) (lf 123155772080156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 14966636582) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3195187) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 927848737702264884) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079631) (lf 117659824472116) (lf 16175079631) (lf 16175079631)) (node (lf 70926084186217) (lf 5460866824533992112136) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3473761) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1135026965952036954) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950537) (lf 1008916274136809516) (lf 16711950537) (lf 16711950537)) (node (lf 8121147447) (lf 108861046964236) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 878301992559493136) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109979) (lf 9150485859658302554128) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 9298140911126400680014) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 134151828045866) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 945859281344299068) (lf 4630585349)) (node (lf 1319055) (lf 16107044899) (lf 1319055) (lf 1319055)) (node (lf 1908937) (lf 9297969746852769595420) (lf 1908937) (lf 1908937)) (node (lf 8255266891) (lf 15571083368) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3506491) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 1080971125167358006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 123157785346106) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1974505) (lf 101164197019656) (lf 1974505) (lf 1974505))) (node (node (lf 29139004465157) (lf 3285391) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796967) (lf 7379382255796850196496) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 1117024657037197356) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 8560136003903971360780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 878287699444989976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570810909) (lf 8855139800492854706200) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 122609103093823) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 120958627840056) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 1062958370958917700) (lf 11208302727)) (node (lf 10805813393) (lf 109964249595948) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 9150566931048665137180) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 1099000916571226162) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222795) (lf 3490121) (lf 11745222795) (lf 11745222795)) (node (lf 16107552912) (lf 1135014320964337722) (lf 16107552912) (lf 16107552912)) (node (lf 2007189) (lf 138552290541646) (lf 2007189) (lf 2007189)) (node (lf 16309182643) (lf 7305739390291907379208) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 3506553) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685179542) (lf 109960827043856) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1567320846489067548) (lf 9298086853637220974644) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249018089) (lf 129752305074196) (lf 17249018089) (lf 17249018089))) (node (node (lf 8043618171440365453450) (lf 1008895936929988632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 900803493190008856) (lf 1548473) (lf 1548473)) (node (lf 7047258181) (lf 666609717040283660) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 127556637229126) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9740205143286557491204) (lf 3211559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 878301994572759086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197523471) (lf 15033172012) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187983) (lf 3293523) (lf 1187983) (lf 1187983)) (node (lf 8929061900174174208146) (lf 1117005968225271886) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 1008901980485435436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 8707754990291166740488) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159251) (lf 89619861889040) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 1116971880478507024) (lf 16711622837) (lf 16711622837)) (node (lf 2072797) (lf 9298276008120105762874) (lf 2072797) (lf 2072797)) (node (lf 16980598971) (lf 97867675353126) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 927848736091652124) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940559313576148996) (lf 9150485864056349065240) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 14966489108) (lf 15638257863) (lf 15638257863)) (node (lf 8658034785) (lf 828755794488393770) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 891813885987291192) (lf 1204359)) (node (lf 778273) (lf 12483584058) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 810733698323677212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 14966816828) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624369291) (lf 3391797) (lf 13624369291) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1008913530995081268) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1974473) (lf 136351522422836) (lf 1974473) (lf 1974473)) (node (lf 1657395039200723052) (lf 630578719186059272) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161207443) (lf 3162467) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 1117015865977405536) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278219) (lf 963883575726948396) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 129751768203276) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 927831143100301328) (lf 10268893321) (lf 10268893321)) (node (lf 1126003273486450842) (lf 9298122862643030704144) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 2105569) (lf 8855446079352376918102) (lf 2105569) (lf 2105569)) (node (lf 139105067245805) (lf 108863597101106) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3440913) (lf 1098981670956597308) (lf 9463472261)) (node (lf 1826971) (lf 16644333688) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 9297996768450533867548) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 16376389748) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973579) (lf 3178821) (lf 1140973579) (lf 1140973579)) (node (lf 16040452267) (lf 900827140340645946) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 113263120072776) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 120955406614536) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931262867980292) (lf 3457393) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 6641530507245635469328) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 9150485876150976970798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872496543863466164280) (lf 8560181039900245147660) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 107212584615960) (lf 3959644171) (lf 3959644171)) (node (lf 16980091067) (lf 98966247473176) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 1004384089891045384) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 12617023548) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 1062970465587003460) (lf 11208417415)) (node (lf 1319065) (lf 117660831105068) (lf 1319065) (lf 1319065)) (node (lf 1941707) (lf 9298167905236374257692) (lf 1941707) (lf 1941707)) (node (lf 13429788193594314408036) (lf 1004423675531460664) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892968591) (lf 3260747) (lf 13892968591) (lf 13892968591)) (node (lf 32439150206995) (lf 1008916280780783688) (lf 32439150206995) (lf 32439150206995)) (node (lf 47834326425623) (lf 138552827412566) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329415221) (lf 7305757404690416893960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 123154966773776) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 9298140896832749518900) (lf 1810651) (lf 1810651)) (node (lf 9445854497302812360888) (lf 8117369114535909539860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521677) (lf 1116999920173121560) (lf 51129505521677) (lf 51129505521677)) (node (lf 2105529) (lf 1008889885857513496) (lf 2105529) (lf 2105529)) (node (lf 15906709733) (lf 801717705861644300) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 127557442535506) (lf 2056439) (lf 2056439)))) (node (node (node (lf 900803497552822404) (lf 3162411) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 127005338427527) (lf 963877534318641198) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714443) (lf 98967723868206) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 945866978798223434) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 3490135) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 1008923975214694486) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761433) (lf 1008905279020367916) (lf 1761433) (lf 1761433)) (node (lf 139104933028021) (lf 8560280116893024223240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 123156241842243) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 6862999522521609830416) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 120957419880486) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 1008895937198424092) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 9298140881439586730008) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1004403881905946644) (lf 16577781959) (lf 16577781959)) (node (lf 17249050849) (lf 8707709972986590625834) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p34714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f20d1c0930345233646c895b117d068e00e8015012203f403d81978346065c12248a98bba00f41fd489b8daa1e0417b487d821a04fa43bc24d0462165c435896d1221212e49b884a90eb23644ad883490471d0440dc8591236255a408c43d01011f063ba85408107025405d40818106004c04047bf886e1884158c7490eae1faa08ac09505760a7a04bc15d004a01bc07f80ba80df045c08a82448003000484b80370561002644d88748003025c061806f00da031407180bd212e002400045ed8b1e1a3c24442dd854e3e42004c5d3006e00d401880090006388c7a6846108d23f347e7862f0896236446d880d1022249c498894710ee233445488231efa3f2c13683ed00c6180c84082dd03ea07f4059892884eb1efc3eb87c0800f01840174001806e3f4435b80351e9a388c018827500023df413685f90c4a122c5148c11178e07d40fe80b310f9000613a803708c23f342f688db102221dc7e886b7000e000449082771f96179c297c42f0c4909d601b84611f9a18bc7e886b7006a3d342e885e104ea3df416b82bb1f16206c7df8203181e122c6084275806e3f442f085d10b7616e42da84611f9a17b446d881110ee18bc01a8f4d1c4600c4003800104e6248413a8fcb066a10bc615828d012a0a8429781c903fa0914846811500c242440c04c2b806e00d47a68f8b10363efc1018c2b18821a3c16645ed8012000c2f6505b82e60dac0db4929a122091243ed08d0489207e40f887c9243002400380010be209dc205887b11a3243c46848f585760b5a470c96d1271232e4ad88d8915b203446548a9800e00042f582769137256c493433792b621fa04bd097006e025c158c46b1fa5025e01b80971efa425c15881d900de031407180bd006a00c400480030ba611842348fcd1f9e18bc22588d911b6203440889271262251c46688231f960fb4031860321020b7616e8fd5113600dc01a8f4d1c4600c47df80bb064e0094049815d02ea0f6412242dd8ba61e3433180bb05ba009415383370e6e426a44dc7930cc60a9c16e489782ea0912413c81f1159206e004800700060a9c148887f110e203440d893111c2198c225878f20b5209640b88f49047002400088218bd2102a3c4c6150ed7204449443378c2a16ac37342b1812e030c03680c501c602f484b81d9006e00d40188009000e000c3c480bb05ba18ec00e8025004e024c158844b11b22384406881b1152221c14a83ad066e3df47118f4d1fa23efc2fc8289066a0f641b2824505f605cc0ae4639902e226a31ac8111199025e0ec80e3012e14ba2f6c62f089514be01b8031212e0b7605d80951f15025e04b81d9018603140719097056300dc0188009000e000c3c4863b0522112c44b8886845b257443b4097818601bc117822d0446086c0198035000e000416e80970bd609dc43a8877101a20444838927110223c449082b10b4a16b431886350c7218ec30986150fea1a7c49c893b127e209c4108825120625ac43089170faa07a40f587150772208c2cd852f0aa10ac6061822d0446086c01980350012001c0018295075a07a442f8865104e2094457888b07060ac43b585d30b61025e0ec80c3018a038c01b80310012001c00180010bda09dc43b881111b6425c05d80971f9a18ec2255097806e220e0198f148bdb076406180c501c600dc01980310012001c00185a90bda0eb414a88871036238484b45ed8bda16a42d182dd03b2088c10d8033006a07a442f886110ca209c4108825115e24ec44588830561225e40d88e09107030c06280e3045a088c01b80330062002400380031e2a02ec04b8fcd08962364470880d103624c4443829507061f0c3b386a10cbd0cde7d783d71f7d0b7616e80c3000e000419b827710ee204444b837f110542663fa873c912f225c4408007000a000c17385ad0529220e19b8009018a0004061800704ee21dc40888db03b2038c111821b006e00cc01a8031000607a4432882511160ac43189096866f0b740618223043600cc01a8883066e0dfc15881e91116250443243378186076406280e3006e00cc01a8031000e0004153909911b6204443b8275066e3c5405d80252137426c7a68faf06423efa84dcf4d1f5e06b40ae50998b5200dc01990989133256c43a48838b5616a4003800500060b9c14a8899129a220a16ec223043600cc01a83b303d22194412888b056218c416e80010186001c13a88771022236c01981d9018a038c01b909980620024001909788961e2478a48a18bd61852411c009000a12da3c4c0bb012e3f3216ec033076600d4111821b03d22194412888b056218c4431882311422184410893b10be209c4b580c3000e000c0008339066e0b7416d8313052a176443f8881101a2044498894710ee09dc2f585ed0f12197c35087f50dcd1e26117822d0f121e1c3ea509581e2424e48b884192822102848c17902fa00ba847c17b02ee00ba846c17102de00ba845c0c301dd42260318288a10f08b41118767070a1e6c842c8af12da257a841c31702320bd2163c26d058e0a6a840c41d0916107a83fc2350476084283ec7dd0fb60fb41f78488a0f7175439b86e6a0f308dc11e8210a0ef41dc83c907b1f9141de83b830b05fa3eaa83dc3011f3541e67d690779f7a0c147cc43f587ca0fd283ad07520ee00cc78250779d4e41d601a80391d31) (ReplayFast.packedGroup 6 0x43ba4a6c773214d252613690dc87f70f941fd494187ca431a49fc03d21c5246e2c190ae90430f9c41040f9807e03e2487c03d214904561378114856f0f5415b429584d20a52148c2690521113e1f4844e880f0f9c203440d87ce103219ec3d3067909e6133827884ef099c13b42b987aa0ae215ac3d50569112e1f4844a87030f441c042e784d60b9a475c3ed210122f601e83f4896f0fac25b440987ce1022205c3e70815103e1f3840e89670fac25944b587d612d2296c5830a5911e62c3847890c322f443048b9917a22e2449c8bd1125216e45e885a908b22f44224231923608c2433c91b10cd235e48d88ea9087246c42148bb9236235a42cc91b10b1004645d8010907322ec41c4833917620ca40cc90f103123de48788f6926f250449f48e9928223a246ac94111a9222e4a0888a91f7254c47d492f92c62582482c963120922c64b188b0913f258c44f488992c62222438c96d10e120764b6881c920725b448148f992da23e2472c96d11c922be4b688ae914725b44514925926e2522485c9371215070e4a681c29213253448448dd929a237241bc94d106d16c64ad85b09017256c40548ef92b623ba3eac9750fa9248e4b787d4923f25cc3ea487392e21f52438c96b0fa918f6497863c8b63247c2d8486f924a16c2436c9230b6108c6438823090d721bc118486190e608c242ec86d046120764358230838721740e14011903a004240cc8190021205640a80109027204c008480f901e0042405c80b0021166612685810b32244c4b18861037607b44b087670f3224444b688af060e0e0e1e88382870b0f441c2452b8b0614aa271c58509c513862c284e089cb1614272447b8b0e11ea224c3e9089111361f4844c888f0fa422344b987d612e22cbc5810b2d164e2c085928b2b16042ca513f84de44fa3e0c58b0f814436136910ca23709bc88d48e186ea238286bc2532199036e06d90d687ef1b5c1fb48a987ca22a244dc271113542ae1e890aa92bb0f9c4ae44898b1e122214dc26f05350a7e137829e853b09bc14e453d8b1614f222dc3ef08b5420e1389082851309b4144428584da0a12145c26d05150a8613782a0858f026416342f184e20bc217ac27105e913161f884c4850709b4141441d87da107227bc58d09ed0be613882f885e709c417942f784e20bda151c26f0545107e1f6841e88370fb420d441787da105a20cc3ed083115162c585448a83162c2a0453f8b1614fa2a1c58b0a8544e61f69138a1ef09bc87b421584e20852888c041222205728aac18f22a7245442ac95310a90a1e3018286a2a300f41fc514f827e453687083f8a297043488e484d921e213409e51498b7e1c3247fc91b11fd22964a988a4a28f072410551458dd60fe48a1c8c712954506085911ca27f0af404c829ea27b18042fc875ea277199433485ce85971fac1658244a273018c301841ea26f09c43bb877105f144d606d80d7005d0fe61f283f8a267170401190b4a26305cc1aa512f837607b2896c5df0c4d44ae126891d03da21a645e8868a25309740db51278eee0e722cdc5810b3544962fc86269d5f1a0433f85ce9d5305cc1a84ea3922a25464a989509d2f3aa475181e503ce3a5a751ceaf03c23a8a754cea91d3a078c771512380ae010403c5121912a22fa88fc7d90fbe1eda88ec3e5007a04f487083f8a2370fbc32785cea233010c0415117846608ec0db5115a212095411d820ea227006c0118078a223007c03c510f85f200bc14b81d10741443602b8288a21718042fe87ea85cb09ac172510984aa06da883c777073d425e3188269054e425a853c7fd214d441640083e09063243c4185103854e0aac7cb80951e41440602081ab00fd43fe1f684330bee106a87ec26d0bf20a12470c25f07920f82446c8e1111943ee3bb83a0a1f3072410850f78c9e028415050f58fde1b843cc50f38bae1852878c68d0d12173a149c269010e0a4a406c2a9101943be21485d707f143b623f845aa1d71fc43cc50e980760fee2ed83fa901b176c31883e504d2021c01d880c918f243c46350e7921e2132872c5e30f661c32871c3e503c622a485290e19192213e45d884ea1bf16f42df8782a113180c84450dd8bbe17e485b50db8fc21f7c13e835921b3090416650d78fc209fc16650d59012098c1f050d390021ef2868c67707aa030c15b50cf8cee196c34f50cd8b021fe42cc4759a16e1fec3f5474b8e961d643f5489592b62252865cfd30bb23f521fbc12509890cee1e9833a80e700dc1fb8073219320ac46050c7806e0fda143c26d00c60b0c14350c58b1a424401781c50489430e4b6888ca18316042cc81eb217f244c85ec96310c142ee35090b991c2239285bc7730ee2173a85ac26d050d42261369088a167088c07650b18eea15a43de50af837a14b2856c6770d41246648d8918a1571dbc0e08382a1531dfc853c67f0fd5085636b812505e9084e10982330429425e2d890970cc54296183810b027d25762f88051081920ae4ae882aa1471ddc3f550a18ffa1eda84fc8f912da214284ec78d0cc5426e45688be87e70f941f950979262256c48f4f7d8f1a1bb2620c62f0cc130ae1f283fa926702ec0fa81fd048924a64618921929a24ca43fc69305ad03e610080f90175205e40b89490dd92036149887f101a22fc1fd48db8e5a05fc1aa48d98206)) (q (ReplayFast.packedGroup 6 0x47e2955c22301dd48f690a8794a14b15243b287f3049a42941db923ca49b094c062924d0b3523a605b825704211f1e06288fd11f223a4488847b0f8e4a52954c04d006e01dc86483f4800f091408f8006a54f059c3fb92a584a24a8e0c78855122a166a950c1d50f02150291fc7f3247d034e06880d3005d4a7e0dd929d8ece0e0a94dc72b06b14a663f985490b2d4a5e129920aa52b094c2cd52938a9e07ba948c1670e2a138a947c2d90db60cc2946d15f0f390bae847802f05d60d5293fc6750d3d462612681bd0a9646242cb50b3849a42ca613c36124fd0cf61b081650e2e0cf2611cc231a5e152c6134c238a92153c611528b8c1a33ca944c65b0f394a1e0bf84f6977315245dc52858eca458a941c25103254a0638a873c9a0f05940b38d06a4ff059493d411f8246047c122527d842243e40e382a0887710ec314527b8fee472e12891ca9ae31d9c3b28d70a4f30dd40db52778392091293ac1c9074149ce0e584570a85481e0389206a49315e48e49249005d49c63fc865b0eca15243cd519581b2465291ac16d246949be04a926ca43b48741fc526d8c8a0a7a935c8af070948a62ba825b21f125a691981d512d20e82900c76f218142ce0dd876f0a960e1491481ee8c5721c490046298c5216cc31548678496210c43390b2a4d303141259267a14a499684980eca18b1fe412990c485c305140a8802e85bf0b8416f8815104a12e2435c86b01d9470612991c101dd498e01f80baa2d345a40f451598b02059c8ac859aa4a349440e782f0a4c3178c386525f809a09e292ec0710325494610a925105e5496e32682a0a4b304cc12481eca4af093485252558eca1e6a929d22903d9494636a8540a49f010403d524d88f2492e4748916a49307140a4820ca48f088c1c1524585b642aa921c11905e14906497888ea47f165c91ed15f0f3148ee26284d8a473093c86251638fe6458a91bc3f107de14fa913c1cb0af20524261820d08c214fa860c28f21a2489c1c241718af208ec0b8816f232e472486052358e360cea919c45903a6150a918c01f02b945fe8bf81e8a45f1fc4125865b23ab02ac87648e7a3aa239a916c86111d948ae43481eea453219c45b52279162223a42ec85510b9464632d9190a44b010c05d45998a9e1662911c24106ad488641c88c890332064443521f86ba473290ec61524371dac46052198082455c0175217a2ae01e290ad15f0b2d484e2ff841ca3331dd48cc4969853e0a6c3278968a42302f440e520f91f62452906d09323c524164828912a417031407650c58cea0314876416391f224442cd40b5816a43120b0c16302c20b9431c8814a3b706ec8ed5209838a071c01751db8762476a903c165032548160e58210a40709141a482cc90d72104435520192721a7a8ffc1c50292083a8f7c6770186244448b90c3108224dc86891ef01d947f64728478a3f71c943f551f98cfa11e28fbc77b073e47d636887eaa3e719f415b51f184b243e28f7c2a90d3d47b648c859aa3d700ec05751e98efe0e828f3c0c30cee43b28f2d17101d919ee1d8867aa3c7030c07651e18fbe434a8efc7e5059947763f98596a3b71d9c1c251d98c8a0a7244bc58d112d235646a8916a3af0a3c1c251d591f613928e9c07101dd47460e59198a2fb45f434f51cf8ca611ba8e6c25300e2472e2cd91530325472605c8157041945863fc916121ad471e05591bea38b1dd48d051c380e203c48e0d0930b3546fe061828f01da43448ded0c3107546ee12081b6a373423c1ab51b7819e11ea8dac65b21d946ce2a7918a8a8b1e042a2518b849a02ac86b918b122e088c42080eca3630ffc38cc71b02da139233dc76703760f442a787f3049a16044888913115e42f44978385070607b40f7879b0f3225c404386310d7e042c3308931066e22542d8829105ca1c6433d8870a30f19d48c3496983aa150a434c86912d146be0e0876f070946b60f7886501d946ae0b98356a353015c85a51a788a214fa8d2c1b50101468e0e58542a34312ec29e519f8cea11e28cec6030839466e3b2852ca33311442a1518b849a462a8cbc255029a08328c7c675231e11e28cac455014546463f8919121ad45e63b389630cee0a3c49c90c3115e45e415b50878ece1e6c843895f21860ada8c9c4510d4707543c085428d3b1a8c3e3869ca323244c48b892f126e1e6c3e6869ea31f10fc237518d8cda1c1c3db518ba1ae462685f81eea30f031423c5185908203ba8c1c5e10c4d460633a83ff08f545fe85e8852a2fb45cc2cd517b87fe10aa8bcc223070945de8ab807ca2eb165c8b9c919128545c6472883aa2df040c040516d8cfa0ae2886c5f9221945ae87186a0a2d303c4432c84110c9459e41288c4a2cb1d9429551638b2e45863cd915f925e244a8aed0d7212603ba8adc8711221456640e8910a2af014c02a8244a28b2064436510f8bbe188a859d0b303dd425684a90d6a1df08c448f50ed81da1a7c871c8451289437601f80bb219f007403c50c78bba4512860c0b3005d42be3b2891aa14f031407750a58fe642762a78596a10324dc34f4f7d917224724bac28d070925ce09286d705ed25c63cc85d90f3525be138910e812f010c04b4933808624ca4b6c3ef21d921de2c0887692d70934860407387ca01ca4b1c7f1219d25862ec8f7c92b7176484e4953806e) (ReplayFast.packedGroup 6 0x12c49a880c9010e18f26bfc5890b1a4ca46bf9383885a39d29a8c58d0b1e12c49a880111cea013489c8e448c7b029431e440b8cf21db401d85d71856231449285ad0a921b9c399873510e2247c48893830436166a0b4d37b105a3a1c26f8e23007638dc2eb8c2b117e23bc45685af0b5a0f9405281690eda1e2c73a842308164ca425893510192021c31ec67908de194c31e538391ae11e2994c5ad0b524ca29a8c4b10806202a205c78b1cea102c7228bf9887206ac3ee85890b1a1f9c28d8e6f0ebd1e2e2c6858f26a105a60d580670076175c61588c5121624944648839117e23bc2c4858b0b1e12cc25c800f020e05a43c58d9517f209440c6843910a221546bd88f9122a108c2cd87c509c920b69bd882d1c7d4d161b192ea9d0b175c7424e9581121e2e2c4858d00ce01040d58e950dce1bac3c582fb02ba07640568553210303148e0482d8b5a137c711803b1c6e175c61588bf11de147c25c8111096605a408388cb01121124462890b124a232441c857f105a01040d590810dce1bac3c582fb02ba07640568553018a094c2cd89111b6a2072840c1ab0b12163474ac731270d20b6711803b1c6e175c61588c10ed616242c6882d1b8610a474a87310e6e3a2c28d4e958b521852416c4df1c4600ec71b85d7185622fc47788c10ed616a4210882d0c293a2e0d68e1c905b38dc39a87330b5a36d46e186330afe18dc48f88ff1232108428f80890b12162c2c784b3097200340b4811109ca20b42cd84751b2920b60ef80e7105a02b240ac3e926ee044c40a45258a4a148c8774e6f808206a472fc05700fd393e2c6858f1c9e44e473e4e498b1a162c9a24dd182320bda26fc4df09963a2a26fd37b1c6e3a549c18e6f0baa30ac460876b1c92137c39885111cbe3744742c4290c29397e73785890b1e397c3498e79820612aa72fce490c1e108c73c80592201137e9bd8e371d2a4e0c73785d5185623043b585890b1a4e2439b8e5f035a146c21c85890b1a4dec71b8e95270639bc2ea8c2b11821dac9c487371cbe06b428d8735270a10b471b937b1d2a17547248e851cde30ac460876b0c2637444648833117e22b40528e79009e4c74206847309be4bd403b80e7031e11bc42b865321014e2671b8e6f270a39242ea8614a70f10e428d53858b12163421084290a3606ac6e85383807639ba724c58d0b1e17ac2f48e49227239e29c0c6450cdd4dfe3fc917ca6fb45cc34f463d88f2235c31e537b89ae37da9bcc51109554dde28f86c4a6eb1b3408c831f05ed4dce961922107f54b3601f92cca6e31ce49b7c95110e501e607e8078905b20b403a440b80a217c42054815904a205298fc81311ba4c7a9b6cea30e814dae0b382510fe645542cb40038c5e23cc41288dd118a113400183fa902f205c462495b8552256a9b4c5c509894d9e98b88c8a6cb162c2c793638142193c22d53618d9a0bda23ac4df09ba11d423990ee819b007405d40c981920334405535f8d6a19ba9aec58d0b160fda9adc58d0b16163c20b84190b7a007422d535986b20dea5ffc3c7041d2ece5d9935917f6153c5ff53598a96153460153578a2612aa8f9c0cf23e54d561fb84d8a6a719ac2555351886a4d029a7d0e1027120de0de896a905b20dc416534d8ff2435c9a5d1730d4148e6464883324724b929a4c92b118e0fca9a3c10300f14d1608d84c487ef0fc41fb53438206448a91cc8c10ed6232441988bf115a17a498e804f0c2648e403a534180b2106299fc7f30f394cf63c081d507414c2e2ed930a8d871b0c3b382e6a33b018c8ce4bb99d461cf21e1c3c3220d2ece5d98bb91769428e3fe90a2a677175c255869307e64ce690d8612a66f014413b53358dd61cc4313530381124c0a999ceb5060e3a9a998c5ad09714cbe2fb841aa65b1714150532b90fa12e44778846913b1b1447b889ca65312dc006840ca64f1dd429e526d857649b2992c5bf05114c8e14f93218b7a42d20d9c1b30342091298fc08926354c762f48427009e102a98dc62f08950a4e31882a905254c663bb87b890df17ac92f481f903e21ba98bc84f02794c563969286a4530f149145313a2ce30aa362c1130d8a12e26b9d2d7123d30fe6b98d750a9630fa987d30f027d4c4628f84b8a61f212c4628c2aa61b207c464530b985624a433053098d6e1882983c7370dd54c1600b801f258d256e318895aa607147c2265301884e4b9297fc5e90c254bf602b92eca5f7043409e52f98b8a0a8a97bc7530c414bd601b83f9219201d2467c817119d4bce01b88c9118220cc3b5807706c243ca145c29d05160a6a978c11905f14bbe07e92ed808206ac21c807aa5d7059c94092e99036063a973c7050ebd4b960278076a5c71cdc64f52e18b8a1c32960c76b25814b7e027818b00ed4b764638940a5b723fc48f52d98c6216c28f6c63b0895229e8f688a6a5af161c0678230851716f400e828aa5ab1e1437644078bd2101a969c05908394b46047863b08994b3e04480aea59b03f403d52cb867a059412492c9914e21640c752c7820601ea092c1250dae0be2962c6cd05e54b0e04380aea583108c2f490f2a57f17dc20e4beb97d615245f852bd924a1baa95dd09325294ae602b8282a56f19dc34f52b587a21d9c43851f58daa47d2959c7670f354ac637b870721e14abe38a8738a55b183434e51f9819e))) (q (q (ReplayFast.packedGroup 6 0x3329e9cfaf27a63ada9eec36318d14f6e1838f76a7b307e405d53c180864f024aec25126d9234643d88d112b94f5e241806308354ece00a93b2a7ab013c97a48d387fe45ec27288f911a54f4e2128fb091ab23542cd53d1806a3aea064c0c9128d4f3e1c682a0a79b0ffc27253cb831e08840f453c982320bd29e3cc6b18f60d845dd53c580de057282bc4270852415a9e1c50d26f1456e3b7915aa783080c0ae802501754efe08f84c4a6db4db42cd53bd8e2e1d02864d0c912814eee751859aa773254449e53b7922e4ed649b8698a767007403d53b182ce472a9d7c05908354eb635f810b05cd4eae44c8276a6734ce41fc53a98b524c369868276a74f042c17253a5803a0a7a9d1c09d053d20561358814a2b309448ac51c3849e470a4b6c64712d94c1e2ea93068edb17643b653a1807a30aa942c54925094a263f89288a52709349495207849e481a4b4c78112d105c611a8170a2f30ebc8bc4599875616629c3c121270d274e12689d2a5e7152c979539f81f6498a6dbc5e31b6d448e2eb9122a73b00ec61552d787aa4b5a93cc25f24f147262bc91c8a31b15dc8c651b3877246ca148c2a905214a1e3969286a53f0ec494f52738ace49ca8ccc565233147462b391d0a1d30f9487448e1900223822d4c5d70b510a4604386310521440602c843522014e6e2f08753087a44929ccc5f30bea1faa9cbc71706754e562cb924b08f54e4e1868ec4a72317042dc8620a71f018420c538d847608d4106538b8bf6106a9c4c05d04894e1e11f9385a3ea0bda9c1c58f01aa09129bbc26d07da180c85b528789924a1a4e9c54b0b2d27464e889d30b9d4dd628f93770aaa242447953518d0e173a9a3c65b0fe21a7a99dc0c50cea11ea998c09505414ca63ed87e10f6d4c4612c83e0a5e706f496d52df849a07b296dc24d03dd4b663fb9280a45b3a1c9b28e5085cb1afc172521b8b12162c6c08c430a9e36120b1c7f704a2058c9485151860e386a891c42322a1390e08693108d8323bc25b45298d9a1c320b4c1691c451376870813e82d34dec0b491231c86077c21185d7081600f408683f911922304427876b0c2a137409c8363027d13762698ddb03c638ca206c5e30c8a36da0b4ce431bb638740ef84230816175c303800f00720fe4460876b0c2a184c3fa8731119220cc45f88ef115a448c08686db0afe36d40b48dc3009e4c74972840d25ea19d40c2818909ba4a04062894f12b2218443885290d8212e2721ce432247132471750958bc643943d985c50cdd3a562358e3a80f300fc03c4e818fee4622721ce8109ae37dc01e81df0846175c1fc88c9109e043470b84d307ae3a5418c8e429d2b3a3c09f8e919c66079470f4e8f9c360c0c70f4e438fc608fc366833f05ea0bcc1eb801f1c8501e602b80789d03077c21185d7081616242c784d71bee00f41fc88c910663874080933b08724b7c6e14e75812a0aec14d4e5b870e0f3a723c51f26624c0a722c025002e02ea721c28305760e826e7c03525bd37369b287e30fba08fc2c5858f0f7a0e8432182f7004a116a0efc58d0b1e077a6dcc579041936de3d9866e9aff080c9124d7b807e03ec03e4bf98b1a163c72d91391c85256e44c8828881716342c7840a92a7025414f49298b1a163c9a041a9835203ec891480d84a64252331c2690ba64b6231ec63d18c5003e007845f0cc51cce0f380ae8cc737dc71d800f1c6e4d9470c845d1c66388c31882a9010e174c1f2803b0e6638fc2658e2f21d2203445f88c911860df4477883912424dd405786631c361534362482da43643ca3b6c78d0dcd1cce1f2895b125243a233cc02502b918f66d4854b1b5d18de08c815c8b5b486c1fc45a98852250213bc5eb009a09da292c041268d148621492f2801f003c26fc4d51bed11ce32282a0881717ac2f481df9c2e44e471341698b12163421c8111836a146a087c0ab1a45003e6fb84df26f6388c0078e2b007638dc2eb83e5099616342bf858f0112102c6dc8e9102d210a44a9810f117e232446088ad1132232c41988390ed6113422581df0a46044473b91391c8e17ac026886f04ee4aa430a86130e2e19dc0b287350a4904462f4804f08e60442205c03b260607764668c2a82d3132c6e781ab009710e48b7400f89be4dec711803b1c6e175c1f284cb0b52003c7408e91011218bc31986371d1e30ac45f88c9118a20e4492890b0096373c3c58e77084605a40288bf91c8d05a6265878b1cee22b474080891d2216bc2d6880b1042041c2208e94809700ec2eb8c2b11821dac4648833117e22b42658db90b1215fc2c784290096038c35a84ab085a39dc0278111881a185403b87330e6a4b6c948404b821e00ec2eb8c2b119220e40ef842911821dac6dc857f015a077474292f50e661cd402590ee821f10a42eb80490ed9003e2d684df26f6388c01d8e370bae15fc61588bf119222b44778839105a36dc74381691b9a10a420584b9001e003408781110a4219e40ef863d0edb039497a463da45a11e20efc03b03be039c05645218b16163c98e93831af5102e2148db70076175c61588c10ed622fc44c88ad0b5216342bf858f0eda1484205931d1cea44e4722804d10de09dc954861525ea184c38b867702ca1cd407280e721dd102e3b684291b6e00ec2eb8c2b117e23bc45688c90b5e0f942bf840b1afe) (ReplayFast.packedGroup 6 0x3a92837c429084a41baa70c60d0fea239a8f6c08f23d9537e7c582a51e29537613083c92209536e1528eb2a9b301448a2511d821a177488e54d78bba3faaa6ac5db0bae3fa2a69c5fd216953462fe82c32169533e01b90c6a99b22fc465844ca9971af437648cd919a112aa64c5f3298f177c31254c5807a431aa61c5db219553063fc934aa97f492c8fc54bd82a6445a6b3c1bd0376359aa32c36128c952ee3fc825122f952e614791f2a96f504c306934a9203183435048b991722402a5ac1bd0a964b7aa59d41122e745cc34e4f3f884a3cfaa58c1590665517e37f875ea20f449ca2f9106897f12fc28d54af8eca06f42a6852aa88f511c3cd4f7da4ae3df48ed54ad8bc614a2084c7f702114eee3fb93bb25b152ae11d8241014642329cbd39704420e0aa54c1cb232d01a61b1871502ce01a2a53c973262909e60288278a94b061440e54a382b2084aa50c15928ad42763f7909c91a701c4306871502ce234aa4fc5850e2a43baa4ec129031d526e1b1945ca10b42148ed492d909e24b2a4cc3b710d1525e4978794a6db1fdc38a936c8f0f21c43c38738a8f70ba4a3d839ea8070144a015495807e01ea5f9c7650ece2fca9cac7f32729524e1298bb8a923105403253cb849204cc9e552158422135410548d58a9e48523f4c7e9023a501a215c8d50855523e1e8915aa6a304cc9a8548d9eae0c1c7d44d518d9a0bd26a7c36324a535366a88d4f0a923532a45c5fb082d52262d99488a69309349a454898b6a1a42835c60d1dfe4176835842520b9521e049809104895216009801501c1520e02e841aa81f1c541ff940f09c95206324829ea8ff0274122547da2e65042a3dc23b06a951e62af853ca10b42149595477803a106a8adc58122b6274a434c7650a9a06f443454758a9606f443b542987e24a8458b52938a9e50a49495473a7721cfaa38c649053951be52b8a550b9d4f5e2fd93d6a8d70ffca35859aa8db17cc312546ba49646daa34c0210835519e2df85c50d2121a60f6886921e951960b2871725d1518e0dd92d6a8c30d541a9817b21694e8e1ce93a3073d517e0e8829ea8bb1fcc099854f26a1341e6838876a4a71fbc126925289831304228853ca8b7010c0ae54598c7e19ba1e0c1c907820ba41cf54578af2084aa29c26d04e20d4a9f8cea30e7d494e1db9252a6a309242cb89151226215485e93f1031d494e2a786e128a6165a8a9d29f076206ec929509f8d164d42833c24f213d0bbe177839e94bf454c0c646d782fe1b5c98a416d82da4f32473c8e728391b5e36b8358949f0fc41f68a5f262a293a537c9bd137e173a536ca6d14de173a533ca6514ce173a7ebcfd7084a3f42473c71511f2253c3a047c5818a239a3a1c60d18f101d6128943b122a23ec42a871502ce139493d818f080600d403a473f8e861f1439f5051877631b2778cef120ce10a4828545581c209129dec5650a85086638b93bd05b64db44a7821911464e5aa29c91512262544497873d0f9643d2a28c099053d513e11d84f6a89b09440b29154a897033c473c16d11cd51263b281bd0f32511e43481ec87031d9c1c05215a42a4acaa12c6e12849239e1ff871b11cd511628d84bb2629510e2be87bca88315a48d1509f80e2427a974d2e90e7950fe1c3829ca87b210c45b543b8fee166aa1cc025003e03828aad1550b2950de0bf8358a86b131c237543382660edc92b854f122a244c42a90bd031a088496f533f84921fbc2a79215267d4a363fb86e1251950c6a118f03084e04d2944c3b325114a362a79257076e4a32944c6e1251150be69983611a1144ae8958596994b05940b38ca4a85b0dc43af542b84a2093c5af5429a17e165aa13c7f719dd508e7aa94231fd550963cb87cb0e79508e1838fa6a2f70efc1e482f691cf239c23d509f82ce507445dd09f03251a663fa860d0d3222ec8bd53b784a24edaa10c12909b1507e0b291caa83b059ca0b541b85d20f0aa0cc23b06b120ae0b29396901f01d4415880e914f1fdc453541787fe505638a84e4914f094445354138ff2166aa08c7f90b2545fe124917f031d503e113847a914f229c19e4fcb8852109c7e5540d80de0602a05c71706c21d029dbc7f9276e166a42ec85d031d502638585e4a80f0484122502b8f261e3c81554058f0e21c2a01c5f1081d500608684b69037064c40d873ca7ff05fc1ab53fd803e01ea45dc8bb128541b67809061084a41b29fdc3c50f794fe6129859b212603a299bc5f1266d4f9e09093e6a7ef15e48cb53f5837a48ac92a53f38eba18a20f9d3eb0a8507c61c3832e832b07c410b81f28323065410c8190a7e308840f652898a9e495c8af9288a693153c92b90bf03e516663f98598a1e74d2487953ef8af211ba9f6c51b098e13da9eccfe91d8610a47e9533386f2020295ac3071e893c0e7ed8f4f060e3e7a77cc09327b13bbe5e28133181d2ee63fb936c904715943db481380c642d2309c7171046481a0e1c5eb04ee00243094135a6663b12084c6e11772166a046cef91e06108c77740698dc21fbc0628587049e1cf44ab894f10b2235c11892b510e2063c0c98479021202343b28133026a01a40e18812a7d707540e583cea7d30184276841ca7cf0e2417b521f82ca487a4aec60d0e2e25729f2c7ef0dc21cf29f1c71702ca43ba9f0c7f727bf09442cd40cd8026)) (q (ReplayFast.packedGroup 6 0x303c2cc8cb0aba3303460e90b11815573e65890b119955736126854b2255572e2a7824d22c554163fd9504ab93027c22d55c78bfe1c8496945358a6a1362a76c68329d95546aa88fd4a9ab18fc32087eaa50705941b09282a8ab521ca2a52e18b6a4b827e8d4d51fa6174c7e855c58de21bec2e755c399de0d8c64e55c18e421cb41bd531990024c62adfc29f053656f6326839eab77080ca2d55b99eaa0c0c7d355b78bae17ac99c55b59e3a078c7aa514f807a453a26ec10b09b922ee0b388bb282950ee129943aa29b453409d55b398de2d3c0388bbaa86f1cb4a1b482d885220b42d455b184be411a10cc60d043156be23e90028c9f0284327829eab5b1adc31455ab803a005446c43738e460dca0f7c1bb076207baabec8052af9529ea5388daa88720041e594428e67022439951fb8b1a47ea261d1f505f1073e0e784c30a7d56a616090b4a65713d420f532187120be210dc5a7265503c615d9321022903ae075821b01e108663fc8218a4530f4c0b28860920b1ddc3ff9229078a11ac3de452d8b2e241429655a784e6568a177c77b05dd56963bb90d2ab3f543c887558185360a74012959ea74b0a1414185bd274951061da9190a72f45cc86b52418cb61d9c147879724824342858c3ab272d15a6402958088cb072ca20856921621194108547f85360264a3f55a386d24ffaad0c67726971fe49a59536a3df1fe48f79536a38f092c8e3559f8b7a171417b946095332a4c64f8a97283a2a62a06d40d048956761558f10a0e7176c2eb85dd20e5535e2eb94d6ab3716f42da8622aa4309bca90540782ee501caccc72306a953bea778fd2a3071d4c8c1559782e61fac8d5835906d60e5c9c3544b8cfa512a983c3f322864c1a910d22107e9565613480871015536613394d8ab271adc25555918bbe1ac4337558f979e30640998c9ca72f0d7c16d87170ece4e5c4a793e4a72f228c4579396ab1b153c126923e8d371e5c3e6869aab171c0437985ceab131a343f55587863a236aac2c5f7082d55e60e99578aadb1de4ab68542ab0712ec29f410f821e2e62915d22b0f3156061b89310aaff07543c0839eaafb0de412f83e0aaf70d6c1f0556d87de178cab65579839e00baa3cc45728f1184e1b086128a8b07542a247798ef21df42e755778bba4e72abac2bb102555ce0f188df2ae3242c2a9556f8c82190c29e556d8c86173aab5c4c71d2555a635487ea889f161c2c1808f0c76113aab3c5850b0235bc69483af1b41497e18693069cd3557c92f95609b3b558c7344d7d8b0616142c08d7d0a1636726bcc5870b0a16046bc850b1b2555762c385832ab9133e2678deaaacb0acc16b55638d7a160c2c284b2aac3160c2c0878d0aa1557e2c385830c5e111a203c5870b0a101aaaec0890891459e8b39558aab7078c2a955598b06161408684b4aaab112492fc8cb120d1136317844c8a4317ac02688bf0a42226492f520fa826483c27250058e461faa801c0632aa9186e1e682748c2f186c30b85ce9faf1c843af4fcba00640142138ec89d7b3af47e58fd6aaaf2d440388bbeaaab180c20d4ebd9d823aec2118ebcaaa7347467d86e11a35496e1c7925aaaa33d341838f9caa9f16f42da8626aa9b47d417946d38da61b3c3f547258e4a1fac36984f6aa971b2436387eaaa93092c1dc80ab03dd13063bc84c0a3ab092c8ea55478292055c89a516d819e45b2aa2c60d2a8724043e88740aa83177c310553f8e3e1c742e7553d900a0ddca9d513b900644ec38e86f10ebd0dce1b991aa925b24b409f541582ce5052a9dc3c726214976127925caa6b1864a9a553990020ddca2f55378ff24a52a9ac61d216d54ce3fd87b6aa6310c4a85552f8fea4a5448a891712a224dc39c87d10d4154b678283071e1d4ad695a8f84aa5713cc030841caa53105ca4595278bfe1faaa92d3990c41548e3068c9caa4309b4166551f8422071c22d551da1ee0b32a39c60d28e624028efd1df06b1546e02e8418a773183433b93b9255d223633b82b9111a24063fa8900aa33295c53d8abf22f22b9aa8ac6750fea1834350893d128623eca8a504782e606da770d037208e10a4770551788d609d2a8ac8d7281d544e33b8870a8d3170ca3446998cea1a62a88c14d041d295652a8a57005d543e2d985bd0cdd54361538fc4a7734ee4350550b80b201f29fac24b077202ac9fa55098c8219baa83c3c706ea4c42a82c6fd0ebd540e37e95018af609d2a5bc7f5296d53fe384827482d3186c30b90b6828305a471b413b8282001409d54fd8bbe16f4320874b0c45403e086810b201d4bde2f992f6a9f7368c6d7854d18b553e6676854d182d530e32994c290570d8441546d78e5a1b5a8dbc67d236d51063ba9440a7ff1cb49ff48138c06204a939c77d24e548e6213923888eb161c23a400787da001a16fc3eb05bd05860b28160a9835304a09538b89064e2aa64c6a5299153de27b851aa9eb1fdc2cb4a5f84a2297aa79cf0d1f8d53be78a82a91f153c3678694eea9e30aa47c94f0d85560a9c78654efa9ce3c4aa76c0592715534e02b94d29213242446154eb9e160a947ba54118fea4baa9bec7f926fa50422fec5fd050945d63fc91750d3d53a66358c771776309c63d54e785520aac7c454e59d320aa4759515584a24552a71ce9b08523ca2752c24d04a22eaa750cea10846) (q (ReplayFast.packedGroup 6 0x171c2e08a6f14c609443b28597247e244448b83a51082084c05282510b0202dc4c881291e62291c5ff83d5018606e4a5280e88227134c08995e702b2227470086c29eb7579c2a48a629c03579c01485c71c0215247988a81078e2ffc0e48acb051e0a7c7ad4e01878e3daa44ed5e70fe61b6c01485c7113a0ebc798829f17fe072456589c90eca15241288f5d0b2e0a9c569d49712252276af386c394c615247a941138db6164417d83f109ae2b4c1d2831d064638047998f731ebe044c7b28765113a1b0a7b2d58d247e09444db4e018fe60fb41f783f1246e14f411d87df0ec213dc1aa958d13f227bc4db8a0702ce1c541b0825125d12b4e3f9859107da0fbc1f88ad31ece3d947008f691ed6153cb0089b7246e14f412881b9047608f43ef87610fc213dc24489f908ea27da569c6db0b222b4c7998f5295a71fcc1f683ef07e2151491b853d046608ec3ef87d709ee2b4c1d889b7140e55ec4fc4ad38fe62b4c4e48ac72af71c540b382512af64ba2b37c3b9075e27cab36c35b2c1159ae4da849515f5473e05291ceacd3035424447958f2a599e3b38765159559961ea965eacc719d433b966195e257cc5414a7d9e6229f2b2fcf31150559762b78a06acb715e42bb8a08acb30dd486a565786de0bd2b2acf311381594e1ea8f3114e9438687083f4aca30b4c03e564f847e1faab26c72306a5592e46588bf273959260e4839aac8f57f4a9b56458046006c46c4835906a232c981563d818a58f454b95f314e9590e286870ca6bf16e42e3935e86e70dcc7989132ac83226c29e563f8fe651d2b1ec0c3019e265424a8a96ac773cc453d5639945a0ffc5145637abe62a1a864d0c900ed58d628f92d084f317c413c54cd811e18eca6656338fbe1ee2b18cabb262a2c2279ac5470a9e152479a4a5b94b6033c523562f948a285451e8963142158b65228a19143a29041af9252ac570f4c1ea8a76ac53030cb13c25301d9499612992650b2d3cceb008f331411526e5958aa314d62c6c59389dd140a0ee4a4d562586c62902798c2cf1e61588e1f780b72c3b15f42374f319e6258742bc89e6ac3f094c8ba561d9e62587450882d12c3d58864ea85451391587e4c680ab0496151caf983ef07e2587c57a8b2b018a03b441e90bd2a9207bc0de8ad10a8a2c42b0fc98d2be628a4b018a44ac3b3cc4168856d131a151caf98a35142202ac51e90d7122e210494b8a2890cb2194979561b87da0fc40b281672c332ad4b0bd31516014ace32d92b2ac2b265c98a89a2ac1f08cc1f04f319e62263279ac9892bce269a798d5f31e620b449e182d12be63cd428793569e6b3cd4168960906b60f2caf9960f2c2a11ac13a86db147a2904514867528e62892b0ac0a50a1613ec23582750db6585c51a82530b36245448b895110824a5c52092d915d5583e79a82d12c120d6c1e595f307da0fc410994a306f64c54b0796150a16585eb0b8b1f0ff22c9ab0bc7f50fee2c6ab0aca410fea2bd44ee8ae320ce2c12b07c12909ae09d4329960f0a165852b07ca3504a6166c48b89372c2e583c5205617939e49fc4ee560fa54e28b279ac2d11e6a57ccb07850b0a1a13e42879615945228f452089bb145a234c512561396562bec59689e31612234c573560fa786584c1ef85b92bce172c1f884d90e1a541cb075613abce0534b074f35abe60b4479a90d50956144c86a95e72c1f584c127960f1479584e4e789bf13c627644ee86750cb6094c9bf560f945229145188a11146a19d432d854922e93cd616885cb0b720fc41e3960f0e1a13641018f34ac2319bc237560fabe64de628682d126f1582612c83cb22093cc6014801b01763cc2799cf33164557ae4f7931513f13cc61688f30a1db02ac9344f319e623cd6af585b90b8e19ba799c54b162d3cc6af586532be619acb03960913ce43b41f783f11462286450883b301563cd4799851f1e6143b61258a29142228f40628675015643b486287f5146a2904b06c37721a95826b03866b0ca61ecc1e4960913cd582e7f38fa506023edab04c24b2c1202ac78d8a3d0156092cb05849d2c1a431451a560d95e2152c576560b8046006c03e8e9914520314076883b108623944a1933b0d3a109c51256098b9600b42dc85c70b82006c1f88a5b14d6298c33a96090a96299c26c850f02b9582653585cb004616e42e385c100360fb48ba8a67093a01f43128ebd14ad581e1f783f1264d581633a937eac07031433a922eac0358042a6854f16195806500854913f957fe10184d8abfb245c4209296abf7056426c455d8aba579aafcc3b125653bf628f8efcabef0fbc1f887750aca14f2afac5672bcd57ce34795f28f8f0ffc3e391b0abe70fb41f780df091157c611d8235041d57be1f683ef0d061222af6cfc305bb0b747f255eb87de11baaf4c28f2bc9579e0e59236a0ab109c82a55e5a52e46f48f9431f87861ddc18f87ba8bdb037c2f654d186e21c8c1aa8353048605eca6887eaa27b1c8c1a9913d28c1578e0dd824d0fee274c48a89111226254445790bd215607b417f83072501051e0e28147041d2ffe12c8bfe83e307c419955e184aa49daaefc017002a07ec0eb55ddabba3d641828f46abbb0c0c1878faaa10b0ec484255dba7d60e4486f55d9890a5212aebc4e709b14b4e2ff872d25a557561b78ea888571fe4306842aaba7) (ReplayFast.packedGroup 6 0xfb41f78ef0880b01c4062824f02ce505c8c288fc83b705ac1f889e3165a28240ac856f09b21b6c28584f915ce2c240ed84a31655076e38a87f50c1a1ce44ab895511fe24dca0e8afb2be642b4544416b800605ac59184a5136a128c24e848d09f2584a0b5c00302d6276458f840513563cc4541849115e2033c33e81da880b061c0ed96631636123c578867d2cbd076e3f782492c3659941f683ef07e2076c586855f246e14f40dc823b0fbe1d8427b949f1601076e3f782492c3659941f683f10b061d940de823127c6247c55a87152c2d061e06280c32cc105ae0ec8029003605ac25280ba82d716e42e3816b094619ba0b5c3ef019715ac23740c787de0fc4b10400382d6031c0658003030e076c51841ed876244ba0edc54f0fe609342cb8913217a0fb41f783f10a8a157c26c92370a7a04a40dc823304761f7c3eb81ed09ee0e941d88ac707c20d6c9b54187837a153c3f9824d0b2e244c85e8f3103b60e941dd81872a9210120c3c54f0fe609342cb87651e6224642c0860b030e11da305c54f0fe609342cb8913125e1d943cd81bd2526244445792710552476c4cd84a715a1076e79881bd0eca153c3f9824d0b2e244c49780290b8e076c1dc829f2526539c3cd41db9e62153c3b287f3037a11dc202854f0fe609342cb89190b02076a295c3ed07e22ab498a8aea896f0fb41f8961483b73cc40c3c991030e076a23bc5cb0b72171c2e08a6c880b09342cb891d0b02291c1ea80c310ee48a40b38a4e83b70b545354187948e0f5433b8f35123d05ae06380cb0a9e1fcc1268597122642f4488890300060bec0ed89d50eca06f485781870a5626140b58405296905ae4ef816b080b0ee44df416b8a9e1fcc1268597122624bc949879b007202240b584a70cb627720edc3ef07e215142af89c909b20ec40dd812903d905ae4bc854f0fe609342cb8913125e07641f1810d03c204f47b2879b12e2211c42486dd0c5e23bc2d8880b124212dc389816b080a483c62041878a9e1fcc1268597122642f40de9549137d044e42a891527c1032e00189e707e205642bc84d8818f031cb2d83ef07e2032c0de81bb162e151456b40cb93c6094459687f7018e151c2cb891512a2229442a891100060bec1f683f1019604ac0c384db262a13ec55d8ae706c220ac941940b0c16044c35f842708521bb482986c1128d061e4f186c304a216442c0851b030e3cc4544418787aa207406180cf2cd5032e12887f70a8e165c48990bd122a2154361818f25be0d6c1b083a51576135419682e914e60eb456b40c793c61b0c59687f704a2260c00185910b020f8c1f683f109b204a40ac8a0927c22454489885511f642f40c381db03d611dc0c7818d06c200cc7988abb15124c541ea8b090a3651d49488421018e030c06584b1101d1b0e1f683f102ce0594b184477830e0fb41f783f1162e50a491b853d15ae08ec11e87df0ec21f841e884f709123cc45848afb0f2a2a220edca09030e4f8448a88fb12221fdc2c8858107da0fbc1f8854b1e6650a491b853d15ae08ec11e87df0ec21f841e884f709122c2457d8715282a456423b8870830f06e40de9237162d000e0018a4482271fdc1f683f10e7a4b6438b963080073cc408986c309a61d8c2c883ef07e2296c29e8f3307e20fbc29e87630fe61b6c2c08003074a294c3ec8807030e277c4ea89b7138227743b289d307620f5433b891110e21c5438b8a7f1389061e40383a507e20fbc29e87f30b02172c2dc85c70b8209442cb891115a60ec40ed8a6d04a2165c48a8951100e1f640c392d90e7e1cf438b8a7f155e2adc27d860d155129fe1f683f1262a0da4a3d8ac694ef0fb41f88a77262a29fa0c3c7d906b60d840c38d0714f251ec53b4d078fb20f5443b80bd019e41f4561947b15592b4e50389eb13fa281468383d50eca544a529c76313d21d8c36d8003137e0e943f983b103b6294c8898ad3131a285406183d510ed294e01485c704c20f8414f8a5306320e72569c1851d7d296e2c88ad3246e3ccc4df86db0ec23d941d287e10fae172c2dc85c70b8227a40ed8a6d0fe61b6c79a8a5b07aa285279ac7150e2e293a700c3ed07e228b498a8a1c94b709442cb891512a20fb41f7873d06b6061c1f08877046e122452d4d0787da0fc438a87172bd52b4e3f087610fbe1fcc2c083ed07de0fc40dc823b047a13dc2448ad30a9e26dc50389eb13f227dc12883d50f2b059c38a879495a70fb43f083ef047a12243ef83f1047613dc11981b90fae1d8436d8f65074a1fcc1f083692c56172c2dc85c70b8227a45378a5b1a0d1d8e36d8ad30ec535ce1cd839d04661f5c1f04ad38fe616442c083ed07de0fc42a79601136e281c2a292370a7a09444f981b9047608f43ef87610fc20f4424484f713ee27e40b387150f2a2b2e79889ea8f2b19f46b947638fe600a42e383ef07e23cc414f800307720b74b3789b70ca6151412889fd0b2e1d94569400387de0fc47b287610ece1d943b1853d15962c4c4fe89d507764cfc09590392086411400184b88d87044c36d857902521b0c7ad95e70a921fcc7988a81078e2ffc109823d0392029405b8acb1e6a0ebc14792412bca2c44af78aec8d8704a43f986c30b26579c3f980290b8e244c4978f31053e2ffc0e487950ca6599c16e8798913b07245ff46c3abce04a43f985cb0b72))))) (q (q (q (ReplayFast.packedGroup 6 0xef4b2440038006291223cc25323dd031e33b867d1546126c54b40038006182c06385cb0b721c3401685c70b82006c1f8847902ba13643608a4b137e29b44f48d4f049204cc53388690ab2298a360c5cb0b72000c38683f10036031c016847902ba1364305879506b621dc2b586c1163e327ca2e8a068d83172c2dc80030e1a0fc400d80c7005a11e40ae84d90c161e542b5855f0052171c798829f0d8227b454d8a9f1d020294233889c8d831fbc3ca835b0b9616e4001870d07e2006c063802d08f2057426c85470c161b842ce88490ca61e744b2895127ca1f2c7b286c0909311e4014801b0006182c2e38f31053e1e5444e80bb07ae0b544248fc6913b0f5ca7948778b9616e4001870d07e2006c063802d08f2057426c89df138626dc929856b13b121262e585b900061c341f8801b018e00b40ae84d90cb615aca4d481b8cb6511a3cac0c70b72000c2e5870d1376203c3ca8a40901f589450c47959f7a1b8450c46a781563a02313c7f32311149e35a94f288f300a42e38f31053e000c30585b90b961c3401695f504b211e429383e121aa1fb43eb880724ea0bdc83b8a4b14ea2a6c5478a9f15460a3c2a486770cb6421a293c5b90006031c2e5870d0a4e0f6c31383ef27dd11e61ad83d708f1189e2e585b900061c342e395f5077a1e0c12c8f31004600a41f8866f0af2128c24784d903ee127c35384a70a3603842c6824509de1faa293c3f1041257fa23cc0031432189c2dc80030c16031c2e5870d1f921b84afa8b1313be0fc405b8579136213640948527163e128c28584f9091a11e457c45279e622a1c061824f0b060fbc1f887f30a92165c822904326d6247429392291c01189e2dc80030c1600a42e38f31053e07642e5870d0b824d7ca798a4b14da3c4c370903f2002413c01d93728c17172c01680290b8e0e94798829f0c16292c1d783b9151e27b40e4927504b20e6c3eb87e305ea4c441a09277242a008c07994550abb123c16b40c78006031c2ae860b876a28422aec0290b8e3cc414f83a50b9600b452583af07722a3c4f681c924ea0e6c3eb82f506de4c42063c80f0c163cc400185cb0b721c3428785130c4e206c3ca84d50aba0fbc1f89133148246ac3ef8a19146a14f437080c69037189c2e5802d07da0d6c1b781ad05ea290450c943115be494c4fa460b8006172c2dc870d005a05342898627101e1e541b782f514320fb430547958b9600b41f695b105ea1e52407c5132c89189e2dc85c10c4d1e5650c860ba86228922aec9e72c5a28d2063ca3113ce1d94ac640038006143c063416d851e3df2063c0c7148905ae33e946a818f28d400184ff02a61fcc06382552bea28b45208a310e2a1d942a4851302d62894516871504aa05b42ae89110b2515765128a2d0046006c47288f9092228a4b1c940f236e19d450a9651147905b62c083ed07de416c50e859307a6245448888fb10e205b43389669145105ae51287f30b02008c00d83ed07de01f44c6905b252a287448883d30f8e21c451486710912090493c40c793ce031c1dc8a10818f28440018153146a031c0b58a310a9e1fcc1268597122624bc85e80290b8e06f48c492552a920294329860b1e620a7c1dd94f282d70fc42af84d8818f153c12683ef07e21b6c269923f0ec21d9429e8a308007000c0638b1f02d628042ae8b1b02b22c8c3f783f10af2136436d87948fab201ca9d4795963e1b044ec961b07da0fc4253849f13562b7c28d824f00e24c5440d83611569157600180c702d6280434985790ab91b061f683f10e2a1c5cb0c455d8006031c0b58a0102b2157458d966316462c7c3f7966513b20fc4af384d909f62c3436d8b0107821d9438a88730faa2544449873d06b60d847988ab515062ffca9d823b047a1f6483e835715e209cc8b6455d9636598c5918b1f0fde59941f683f115be18342bc95e709b2146c58686db262a160c3b293710e2e2ad2063c4a50a1605ac27c8795018e26dc4fa898913f210140edc48d13ed031e27c81db09461b041f8855d02b215bc23c84d9018e1e6c127848d13411e6e24689ce8f2b13e40ed816b09461b041f8965d13be281c4d88159049e031c26c46c18fe21fbc59340c78aba11e41f683ef17fe08f4063867109122bd433b8a7c818f1574063879b078211e436d8795101e1b049b88849135e18344ce484981863cc4542860d14f5203e4d88af9018658da3cac55d018e2ffc0dc879b07821e544078213014a1b044ef8ae5160e26c40b38071103a03a641d80e88d83008c00d807b2722172c2dc85c70b820fbc38a89d113462c1456d87630d81203e2dc85c707de07e4b08479b87a20f54798889d14f10f062c2858315f9031e3b087670eca599c1e080c715ba269c5888b131562184e30686128f2b157423c8bff037243bc24689cf02ce2baa23cc023003601ec9c8858708ee272c5728ae315b6267456e81670fde1c5433a80c5049e1d943ca891f21de23fc46b92910a4e11e23cac3d52c7511de1f683f108ee1d8c1ff87950f36212403889af101e26c2424c3ed07e2277c4ee880f8c1a41ac28f90688f370fb41f88ef50a3e3bca3cac9a7162227544698b128ec7172c2dc85c70b820fb41f889d1160e268c5828afd00e2183477e906a88ef172c2dc85c70b820fbc23b83ff13a22c1c4d18b050d8301c43068efa88ef) (ReplayFast.packedGroup 6 0x2a2453989b507aa030c055881d10be07a2064c249000606f42a6925910be42f448991dd01921434b0d40c98006143406444a985aa29145188a3d142215343b281bd0fe2206a24bc3bb1431125650e835d143111de1de93108803000c4028f310052171c3bb83bf07c208cc14f83a087c7097c40083bf07c10f0e01b90c8863f1fdc2c943138fbe1eea188c58107da0fc48ac92292bd5061e3fa8612822719d433b852b2be629da063ceeb1dea108c77f4075880212c48a24003948201d400184ff1459000e0638a350006044c0c389bb09f60c4425393e1122a25441f683f1262a1fdc189816506c24a9409487170e7a1b6c1f14313955201c44cb43118006031c51a83ed07e2044c98a81871376309c253848f132e1fdc1f78aad0aee19ac23780c5014a4fe20c3c18707da0fc40899315018e28d43fb8a1d1376289451e836112b9061e27d8113818e28d403a80030b9616e42e385c113a2044c28d8b0504a21fdc9f08917108224dc1f785770942122c4d18aeb018a03b48e7927e8227031c24f851a818f128c2e385c100ea143c2dc85cb09f227442858adb160a183406380230036129403d40c78006143c285856d09f22b6c9c895f7094a0fbc4d1876300e23bea03ac0750a1e28d40c384210fee031c00180750a1e57dc014801b07de0c4c18f8253252a245c42085770622044c05d846f0cd612acaf984770156478c1e18a7488ef281423c89ea8227000c03a831f04a6044a1e1c25301560ecc8f18f311d022a0218fc0c713190c4e06389910fee061c94a8917126e000c1f78577063e0c4c237431f8ca619ac9568a6a8627094c0638029003602ec00180750227044c36d966d27750c461f8870902a613620c3c0c7000600b401180290036061c4ce857714aa50ec48b884104a60fbc7988a7b23c611e4052879d15c5061e2898074818f031c03a850f1469031e03a8003030e031c189411387e205342bd84d8818f1fdc03a825d0e2a000cafb8f31063e12541888113153627b45478a75018e456a089c4950fee1c542c283c313fa27a44f989eb03821dbc1d3828f070a22c449186710cfa044c4fb43c38fee09341e18405150205ac2488aec880b0ea42a595e28787093453c816b09222b0a18fc5cb005a171c1df91072cae4412189c1870a260974afb85cb005a00a42e385c115262b7418889f50a963cc44008a57053e0eccaf18abf0aee12441df910721f638cc253910505ea0d0c19f86912b2d0c460a6857b03b70f2c0808212830f0fc4384815307c5044e1f683ef2cd101d626d8003095201d40c389d90226128428d4113936e261408985cb0b72171c2e0831282272614afb89d5136e044c48b8841049a478cb2a418789b601d4001856d08ed044e3fb89d280eb000c03a95f7146103265009665135606f40c3881c80eb01d406484a909b6000c0ed88510226182c38481670b0a136cafb802d004600a41f88f3110020f2451a85890ada098c86a84d90f760da43bb962b03ae2884a0681c12421076e03a800301921c240b384a907e2076c30583c9146a15b486a84d906b652720edc07509b6044e08984a50a35044e2858a3480eb000c064870902ce076c38a84db0f0a0fc42c887f704a20c7c071851b0842044c1e18193031e04a426c854729ea245447d89512522505439e8741095e013c2ea83110dda252c418807487870d6ca6e431f819212a400182510fee1c240b3858507da0fbc202812927c2058c951891512220f0c1ad885511f6240c0de854b12d644ac798818d282a0e944009105046608dc26a87bb063e1d843f0891b09121254a3a847501ca268224ac3d107aa29e21e1c915114a24444c484950786207406280c313ee57cc4f543c3837207044f983c328360b6441589ee892b0f5456544058e120fc41f1c57709b10c462ea88cf104103260b384a903b6136c00195f7005a006cb29815d13da032454d899506222a7c28d87f72c7a51d2064c1db0952006c016815d13da1c540b382490622136c28d8a9f02c61fdc4be965300061e141f18495152e203c424879b27764db4098812b0ac21af42ea8a9b0dda0324a3a431180060fc42b684d90a161b6c5498311094a2652188c405152e57cc24b8a7506222a8a254c1db00061e544e1966d02ce000c3ca857b09b61e6c54f850b1526214c92e89950952126455194e1152d214e549885110ae216447c893712ae2a6424b8aa30fea55123cdc16707e21fdc12893bb25461b6ca1047958af60fc438495fa83b7076c4dd44778a16272cb03802300361294251807b272211dc3cd4313815629ba0edc2fb0006172c01681db04b215ec1e58795041e57c410981c905ee0f2cb048f310626214c8f047958006076c1e5857b1e62135c13a879510a719ac05b82d68f2b000c17d81db0af6135c798880107961eec3bb85cb005a0bdc3ef960920fe0c4e899935886231fd49dc41db82ce0d8c17d8715000600b400d815d0f2a2124188824903b62802188c71506c6059c17d801b005a057442485c70b721e142e585c107e2063c428885311f2227c948857709b21b6c97587f51ea60c4453384a314d50c461f7831106263d441d9937490930fc43fb825125d2063c36d885509b224542a394f48f3b19ac23741db8a1612944fa898920ce076a3cac13313cd1b0636d84d88c17092412789888ab3)) (q (ReplayFast.packedGroup 6 0x19dc3f8865b101e06441ea827104da39947fa900b067228bc4f288710a9a257c92a48319062233c50d483191fe16ec2e4852705aa19bc4458ab9149a20c432d881a9117222c506485384e209b4429488b948616ec2e4852705aa19bc47f82710cb6206c445889f075e0da4194815913e1206e0c8826f10363ffa47fc52711fb0b5451c48cf84e209b4137839d07361f7ca0c487f86a60d443ec8869846a0f8242bc2592409149e0c882b30a4e0b5a429c3712c992126138826d2ba920c655c83af154d206e1478a1e8a4f28344c58191103628cc138802704de006429380a50176156450f828f2bca123c5134527948609bc40785269037064415984a305ad203e138826f141a0ee41d78a1f0ab2279230dc191056621fa0c8c1910c3628ca3cac25f2209186e50982cf1426186c3ca83a5101e212450f8a17074e283230dc61b0f2b2834509879505a2289c4c58a3910ae19d412995370ff245f448b86531082214c434461b94260b443ca802704de00641d2880f1036186c05d8a0d1e1a289c4c58a391062279240dca43141a0ebc50f461b874a284c400857d2c12206c30d846b20f2084ca908325092d206eb048a130afa096446783a506f6206c108820f11a7135ca8b48cf94261e540c882d126ad227e1d883b914a1212613883771091186e136826f0afa5824a21861b0fc20c94166823d17fd222e4458a49151a0ebc552488b91160eac1da8a50911729c41d38ad490ef1fe433a916b252d21a6062825304de2274b0489e50156462c0768547107623948c74857941a19d406285bb0b92290c337865b268e464486289430a8e215a42ccf5705fe3ea242bc0a511ae463a429c0a5252d2126382832a906302ac8624191894a12744188a13144615cc25185bb0b861274312850f00420064963898b04b61e54a34884906b606445134849901209c42dd85c921aa5824a9d866f0f36285c50689b9286201c49e08820832306441eb89b900e23ada0c8c9b9049e01c4853883f10aa481c0c88129041e206c50d48319316127450984a314461e5450689e5049602ac51c8a270cea0314076883b108623944a19181120228ac2818a3e904309bc26d481b84e209b4137823b047a477a407c27104de0e6c1ce823d0fc254823cdc5cd0b76590a3cac0df0d1e54823bfc7750f751d8e3f8865b0f2d1b0e3f892b28d2309c4338c153065d00a60ea80288c2f0da4a9d4613849a427223dc7df0fb20eecb07839e87ff0ffc47288f908f61f449e645c78032008403d45c18e2e059442a88a512a2063c415873d02524a3a2dcc3cb21a50abe0e0876f070a0abc44588b48adb0e7c1cd852b8c9a254a0d1c7450e9e1faa02ad2ef01fa068c02a8053126512de6c58c450a9a36021f7d19d078b4b4c8d543c1878a083a1b9c71f0c09044e01e810d269e0fe2016c0030ef61dfc30b402984e209bc3c083a2804705fc39693ec8037006c76e84272075006e21284231dc9000e50880030a22044c001801b06ee286200dc0290a5609440169413122e24dc798801b0ada1a4c08986911431006e01481830782008c00d83730c2601fc75b4373805214ac01687f902260f04001837706e2507c5454029822626ec7988a19005a1a4c00182d72afa0de401485c7053e16e42e085190c4a0f0447083bb0cde5464080810329de0dcc75b43118bba0fe2089c0030a2a044a114c3792c11044e4dd8a11005a0f04798852b04a2504c48a89111226245c48e8855218642f449b87f907de089c110822902ca059c0898a7708f2258c15b917d096e1b0c15382a90ca64f2cb11831087df09441e092a30266472c00183ef0a2215b21f7c251020228540169413122e24dc50883ef0cee258c8be86532cb611ba295c52b1469172e12991e689371fe495243ed884e407a169c257242900b61698023005a006c51e8a1d05aa263424d807d144a000c2e589bb06f20fb22e5c3c102ca49741278857108203bc85380bd2bde28a224dc49f14790b4e0018515000614442e582d3094e2b8a169c003005a28f424d82d31452287450a944b09fa28b22e5c56d137500b60018371005915b6512807113190fb61e083ed1daa3b5c21186b71db10fc676b84231db10dce1e083ed019310942149024805b000c4028f3106e61c8c1f683f1262a172c01685c107de44cca3084a9046a0f841d2917b147a0b5435b875f063a26ec5168a4505ee28642c2854508ee28c406489e686e70dcc0014495891212aa1e0c3c11376145400143c18a560f041ad80030b9600b42e0856d05ee12543918f3128c115b63388693146a0944a098917126e15b41ad8f310d235374b1746718ada0b5451e456d8ada184e28880028c171feca2f456d80520f042e38f310546008c00d818300f60fb416b8a21131a289450a8a1100e20a3c7658ec908461adc766452b8a1a000a26dd4e51d85125e3f087ba880310a480343c186b6000c798880507820f841308497080226340618a14892f000c40283e1046a44cc254440186b63cc42008003100a11dc1e083f107de151486a89e72c56125c0b28a3507e20fbc2a28a452c7e28c224bc497156912a63918356892f000c55d8ab12c7e13f40b38aae87830d6c001880508ee279c1f883ef0a8a0fb4798835b0802000c40284770776125498a83c1074a092424b8133095228c40de80c90d86) (q (ReplayFast.packedGroup 6 0xefc58a41bf94a200a4530412f84a616040c880c304620e941ea81bd0a9606fc5288a5912f60efc1dd867d14e2292492b87f3250a1d949ca90a51222277cae6862f10e21b9409741bf84a608c41d28191015621948f1413781da01a40108231074a06441ea8987133e25dc4d48999049a161c067867d005226940de854b131e0efc1dd89b31326495c3f992850eca4e54852891113be573432e865510e204be36f8989088604dc09785ef29b103b60768069004208c41d28191130e267c4d4898f049a06ec14791f31122223c48c88b123ae1f0c2cd40ed80d200840c880ed15de29944ff828f049602ac8f991bd23c503b60348a27141a064414795e501562792034c2310796290c11883c7077a00ac0108191074a0f54138826504da13dc0768aef12fe29945668a9d0cfa0a3c8f9888f11620e0416d8ab3286e21244298aff13ae01a458e40ed84620f1c1de8a1f0fe6094c0c880c304620e943b3833914b22a54147849f15b216ec574859b122a244448b88fb218622bc42082b7056a0e141c080ed01de1f4411081c1037e00cc02682df09c516ee3f9827104da50dc55590b1243e2bdc28489cc867306442dd8891067247ca2ddc7f300f513de11883a50322267c4d4898f13321fcc3b3828f23e6224444789191162475c10b859a805700844d6802b140606445798b19046213dc59487f3077a29a4567828f23e6224403dc919252900ae4d6802116322bcc0158b29046206441df8a69159e02acaf4402ba4d202ac53440218042128c579802b165226b4501824b032208c41d2807b0b762c3c0148acf0ece06ec53480ab23ae50f48f145bb935a280c0de87650a9a08c41d28191077629a456780ab23ae219c45b407b935a2a8459481910cfa26041ea82650a1a143c27c8b2513b601a4581402b894626b40108a0304962bcc118819114d202ac8f1883b218647cc14783bf159d00860158607094629a44d6850f13b608c413880210b7617242e1826f00320f2c1e3866f0f362a8424e841b15c201eca1880710406136a015c231004216ec2e480190a1e128c4ed89ad14d200ac1e5866f093a4b1c5708071104100ae01580a5046206442e389ad15e60ef4567828f2bca47cc58c88910a1e210c4ed824f23c5171e052802b046206441de83cb0b8e26cc8bc89988b8f08c41e583bd0322171c129824f10ee143c5909179159921de0c889e122f2271a2e3c19123c646fc4218ad51286258a015c231040607e410480a504e200ac0108027003229a44c78a5910ee29945ff83cb0a1e1274524879b137a171c52a8071026927d62ef866e93e701849c449f18a9a4fd24d0c9a104190f060e483c093df09cc88585f9028127b67e483071f35119612c8801079611924f5c0dd005d27a613d91de93cf15dc13a49e38ac6072c29349df837a093429649dd84a645724ecc7750f71118e95084630a892756a53900327fd27463f287db0ebd03a6062816700e20ffc07448d191a209e24e7c5fb2a4d272e1da90f48007000cae249c98006562a4e2c0032ad91de600187789387000cabc49c18006551a05ac003016926fe00192089377000ca9a4169800605a24dcc003227526de001953e936b000c8dc49b1800652aa4d7c003213d26ae00192b081a7000c06942eb80060baa170c00305c1269e00192489347000c8784171800605c24d0c003243126760018eae92df000c4b74949800625223acc0030eb1266e00190b6932f000c8474995800642324c8c003212100be001802e8b9f000c2e7498d8c1a4aba4c5d52d1e412626138826d27b526162a7934c80e7176c03949839e160aa47ba497d87ae08c24bcc03b07e9222e126888a8d870ebc361495f900a5342411c775104525762f092f692ab17fc995492382424c82482c775277915ce2b98904923f0dbcad844c18abe130248dc0030566064489a48d58fde509216fc26b05bd227e126912a91171fcc46a48318a9a51222e6c24d2865058613581608a470edca2e44f7879608c644f819104620ce61478a0c846308c444542d583824802118c91b067209c413782d5224e294441882310afa23a40e58a610ede129453287f90b0202dc109907f032219dc1ea85cd0b76009c2e485c30922128452c946908b651bc06785230ca61a7c31589430e1e235c8c08a5d099613da291c8312c3a0b5219cc339074e06441478231106209bc05b94df09221284a348831016e09bc7c681031d661094a508a908673064448d8677046220c4138826f05aa449c1ea826d016e12942be88e91e1a53ac56681cb092212842c087f915922b0455e869f019e250c49c88d7218647e48c091f3158a0a94a1b8f0f1e362a9c29183390c55246e51c84a70463262c16a88312c120d6c46787fd04b2119444f819107aa030c5068a2f051e0e9c2c181c1142e541c30b89b91436093c0b28231103a224442891f3240e289c2498a228b971fe42e548ffa7c20d842e08914906320c450648cfaaca0642418c83103220a3c44f4831941a20c444fc27104de0b548938a1e906320c44f2488b84de3e22418c26f075a3e2240dc8310a9e206a418c9fb0a9227fa40dc54d1615203e0e58563232d149e12a951085ab283447f85bb0b92149c16a866f1062290c32d880f103520c641888ff0b76172429382d50cde290c138826f073a1d842ac80290322) (ReplayFast.packedGroup 6 0x10dc219436da6ba0db418682ff1cad0db69ae85890b1a162c1b68107021613146e38e570d7610940c585dd1152453446281d9124a4b545d9436d90360db442388bf027a22a40c58dd49037371c72b818b10d10db644a836d0ed31afc3b493a686db3754212818b06d91da62ee88a910d223141b092bc89bb1374711803d1bed197e32f803d006e36fa32fce05006a372a26ece230cbe1d4c26485890b1a38bc6fb810d0ed2146c0c1813d1096231426e476980fe3874210843d07ea370c464818b262d197e3b487530bc201fc17d8e1d1bee0bfc70d85290f0a1ecc71d85db0c5e0fec46189210cbe1a4c3f1c4370c511da611c87dd00fe0f82331ce2f25f637da26ec51307f638ec3578628888b23dc713437f807a0db69b388bc84d7040c408411180820572078c5f90c4901fe03f811104e603c421b814081e30f5c078807f0a8e13642568631086e37dc71b935d0842137211fd36908b503c626b807f086e003c2358e23022201fc250849f09ae10dc47a82731c6e077c1f38535081610841f988bf1c7e260470c86631c75023e358910e80ff04442a385890b1a08e411f858b06fe023c02b81b51cde146c03f9305259a37dc26c91c9098a12b42df863105120db46ed81e31811023e088857f1c6e09cc0ef87691c46370c2bf8e370bae0fcc460876b081604441bf85890b1a023c6fb81ad0a361cc4742408f8a8e04a426c935d1c3638dc088827303be175c1f988bf115a4c7401b804f07ce102c2c6858b04d6042c4058433088a16c435d84c5003e023c743922d010e11846f9408f811e022472880f11be51116042858b0b1e18b4222845b1d0d10ce1f988c5124a232442783070d7e243c37681d90f0a10ca3b4c4270846372a2bfc6b727e50dfe13987e30fba27bc8c18140822316242c6837f0afe1da43aa81108ed3370c70b857f06fe16242c687550a36388c0c195ad10a638da2bfc57f0e6210dc71b840b0842388c2eb90f28aff10dc4bf8df707ae25dc70b82671c6e10841bf835b0a8e16342c5857f0bc6388c74885d707e6231448587691d1e0fdc36685290f0a373440d85548ed31084436935d09b915fe2a38239047e083c6fb8e370816108436d849f1fa21f8c3ee85470f7a16242c6857f0b16163c6da8e231c3e3a4471d83e507e61e4c31788bf18be31446278c5918ca318c2d887f925b21c5433a876926dd25fe26b837e92f7152460a497786fe0bec19284c910d913762a38e231c363a442eb83f3007a13724b0c03d229921b621085471bee388c7178e91021a205e01e90e1027d10ce2c4858b096e486c2a5854918910dfe219837f0d62151c3f187dd0eba0f5c88787bb2a1d1bd666f92a717a518c62c5858d0dea0fdc71744338c620dfc1ad8e3f1c2e38ec6fb85d91302099c31784331c5625841f4886d0b62231c4a3876d0e62388c2c4858d07e6108440b851a91ef16342c785f711ed10ce71f8e3b0f1a26042ec93651c3225dc2198e2692ef0f9c2f8909712f518c61bf8e3f1c2e38ec2ec82670c5e23443188e2b0866389c1f385f110da231c4548e22886710cc9ad46319c7e23441338e3b12c218c2468c6bd0d7e234471749618b1a163c2f385f11c4e23de21784168c630fa43178e3f0bb221b42d888f7128e390c4b08e2f26ba1b92317c62f0c6238ac9b28e189263151c26c437f9c2e003c1338e370a6a102c71f8e2307ca25dc6fb898106fe080c70f879108d638ec84b8e1926ca38ac31785b1117e24c44a383f30cbe1834373437f9c6e385c00789771bee099c29a840b12f638fc4bf85470fc61f741d287bb06fd260635d86bd1c9238ba1bfc0431c460f9471f89811c5e06b41bf8e1b062e18da1bfc6bd1c3e1f8c2c4823f0b160b64182839f299630fc4a3837f0b62386431693309303387c3f18589047e162c9ae8e491c360e7c2e28c3f26620dfc70c497f8f2225ee1eb8e1e92ef388c71f854702521364447935d1192386c427890f07ae3a42007c5471c7e388c6ed800f025224fc26c88d1a6ba386a467cb4d168e15245a448b18c1a306a447c5d7274121de6e385a91ca921a6454803d26cd219e21b851a90cb1ac4acf485388524aa2424ce37028220d629085a89043031433a91b4903738ac28f8e2e902f3a2c6fb479d82b22ffa3cdc04d03bd1e0600e807c8e07059c95246f59bee1b968a88e3e8dbf013402781de856b0ad46b146a199da1b8467545358baa38fa074c24f01d114c629885348cbb53ac7bd46558fe6473230dc3232b0d11ee1b4847b28f60d543eb88688bdf201443495988b931accab445c78cce19b44db45bb86ee53722a2c7030dea173a27bc63b106a1cca221c0d901ba0b8219cc1192b750c562ee878d102e0fea16fc2f905ea0c5499e42b783aa1e0499e839f0c9e08542a242b5986615346ad4265856e1f348eb42198156499a0dfcf8505523ea209bc2a91fd90086467848f004104be1af821881db1fe4350406981862772014c24b2931008630d8020804f05940b388d0804304dc0768069004208c40c8802714ca2b344ff80ab00520efc12591e316162c8441e81bd103600ae85e9548804f009c0348019017604dc076802b13ca094c0c8812f037e02ac8f1883b107a210447290bd122e495c1328ac115aa2b248fc843f056a151c3ce42b58eea08c41d292db03724ef2132c2310052)))) (q (q (ReplayFast.packedGroup 6 0x5632429c25903920ef4105484b848a26fc3ee48498bbe2524a84400f801e27ca417c00f242d206e00789ce8fd7003c4d045c9801e172202ac00f00a9068e00781a28fcf003caa647dd801e4f123dfc00f28a91e6e00794d48f17003caf0476d801e5032158c00f056106ce00781b28ed3003ca3f44c3801e130a3acc00f2b111d2e00794068e4b003c3924735801e4e12372c00f2a491b7e00794868da7003c3694663801e552a32fc00f2a5118c600791768c5f003ca7e4623801e40120cbc00f032d16be00793988b1f003c851458d801e47d2003c00f000d162e0079276823f003c08f4589801e480a26fc00f23ed137600791568597003c16544cd801e24ca263c00f129912e6007910a88eb003c3a54445801e1d6221ec00f21510db600787be80df003c0374097801e025a133c00f0fd5091600782448487003c36993be8473003c0fa93c48283003c4f9841a80ff003c136879f0f52199c88585ce80a300e47a4400f8486388c11c84211c6e163c2c6807f2682108c2eb81411bee00f40338051001e38cc26984c7111e39f473b88bf1192231435e810d11de213c492925f10d2500443e858b0dd5090e11c842100fe16242c786b71cf108e611c843900fd08e611c807f0b12163428d81ab001e38cc26984c7030637dc711805104ce38fa11cc51522de01fa0efc5bf0b6e189203fcdc303be01fc21e818b0e62014471184cd1c6e23dc3a98e271c7e109446894c480ff003c71984df1b86077c1ad8051001e38cc12185890b1a08e4094818b036e01fc28d8e3f098e10847118267a23a38ba0efce231b86387402881df0e621d743aa8e371c7e10a446894ce83bf370c2228ddb03be38dc47b8e27084a05046fb8051001e38cc2c4858d09a6131c71f8e2f0bba0db48a541df828237dc1f280331b6a01440078e330dbe10a42eb84cd0312134c26383f91c7e38bc45f88c9118a234408688cb11de213c49294c5280212e4376813f2b2a1cd40de87651c324d947158089101616bc133844b08ea077a266c051001e38cc71185d70852452c71784cd26ba38fc26e8e1a8be306f4ae645b18b6e188a26ec5dd09b9162e12488ba888b003c2348e3280a311141eb80508a6b4b846db444580fe38fc70f830f087b05046fb405180a23872205c02505410b96009923080a3003c719807f09aa01420a0c00f09aa38ca03fc00f09a638ca028ce3f061a37da007c14109ae05042228051001e060c71b85890b1a14d4265851b084201fc1728e231c5e38fc35e930680ff01fc70e800f030616240a084450b1a146c21080511c6e14d420583630c2a24ac46383f31c4505060a0893126ba12b402887e700fe1f743af82e51c6e18c419785b08283003c6fb82e5031605041b08dc30f16388c0288e37111e23049608e2682830b940288e370282003c6fb818b1c46223c45f889904f2389c3c58dc2886706ac03c433986360ce2007ce23087a014471b85d7001e00f46e1937b086624a4713842307e6450c2c5443380a238dc2eb842108660fca007c0511c6e175c21e8c2b118a24940078dc31252389c211858b0282135c2f8458b80fe38740288e370fba16243f3858b0ebe38fc39b88d11b0636242a4907a89bb0c1c8a0400f8842014471b85d7185610cc09485f10282137400745f180fe387421e8dc300a238dc2eb8c2b11821dac464884f117e226420586150e6e1e2c71f8e27099209e41af8662886701fc70e842111821dac0288e370bae102c6fb86150e6e10ca26ec07f1c3a231449280511c6e050471f873711a21db474a443d80a238dc03f843d1cb210a42d48037255223242f88bf8887b014471b840b087a1cdc26e443d80a210f46fb84d71c6e39cc21485a9006e4aa44648e4f0be320cc97245b1993e1cdc71f444580a201fc3ee87e709ae1d7a21ec05100fe1f743f38129088a16c42f8843d09921d7a2f8c07f1c3a108409484450b624d7401a806700a238dc2f8882f1066212c464887702160bfc09e45f1806a01dc6e7879a887b04a421e45b180fe01444988e5d109239aa222c12900a238dc2058445087a1cc426ec82d1c451116028812900fe12b44988141084211149548e58888b014409484ad12622124711443d8472090c033807f036e16242c6851a87cf232c4778e4680a3388c02884dd087a06ac0208e5f00a20b9426e843311a217742c481ab0b1a10f428d8731088a01fc12187e706ae385c1f386eb0dce1db417d83010f0a38ec70d811910360bd21f3c5f104ce23442ee83e7128e252c2d888c70c5e55dc71d846b1bb5137626e8dc30bba11142c4858f009e109497a80e3086e564a26ec0510867135c71f436d8306219a172c07f1c390146222807f0a8e137426c935d1c460b946fb803d0dca01447318e530d7e24fc18a8de308d63982028cdf71c7e090c03f87e726ba0d54886843d07ce16342c585dd11522314492836d1c8201442198107098a16fc35d85b7266910ce1b68e4104ce22a4464884f117e00f4405813f010a07640f1939f1bc10db645488bf112a042c3b442e59c46090c03f854709ba13649ae84450b1a08e42c581b70cbe0db46ff8e131b7e37ec2ee86bf084a0c046158315218e22fc46488c51c22225441989250dda1e1421982e5020e131440dc5c52b2110ce1b092e486db4d7403f836d1b92398c72984250bba) (ReplayFast.packedGroup 6 0x12fe28d84bf262926d6a2989b4962b200c3af4b13995233b464d8ceb216232da588cc9b19da0edc60b4b0f8e0e2672586ca8106612a6e4ce8a9a82d305a455b42a3813a0a8a585c7f32479292e525826691170ec44454b098ffa1ef2583c6850bf92c1644790b49607146c265931494fb072c53e4b018eea099a57fc72325cd26e63f087bc8dff26e437f4a7dac9e072453e4143829e050c01746818d02272257ec8d127ce3aa257dc4f918e526e64dc871f0c15151633f86810a8a274257cc4b905091b769c786dc95ef50dc409931495eb16f42e2872f08792bce40d8a6a8dbb204c94d8416896f12dc36e8c490a963612578cccb198a153c60749c3938614fa577cf1b054a3e4229cc53909b12bb61cb812105f11ace33486650d661ac44db8a030f3e17220e6c3a1039a26041ce460f981e2f146658c930a4633122d6c5d70b5a183a509ca131e212bae01e8f048e531ca43024ae98d0a534a573c6fd2a652b96011851a95c73acc1538eb895c354347c94529863a14a256fd4f31e3e0a947ca4073809e01ca56ec09f1386116a55ec991132e2af256dcf75054e3dea56cc64d05392b5e8118f2905523fda56ac77504ea2b4e2bd81d695a319341334acf992e323c63f944b19292b36a788f1c95970a6c5158768939f003c4e78244959327947eb865e958f40f4773842920952b1652a84010552282255fcabf04892b0e6508bd306c633ca560cfbb1e220aa47c3417582ea1cba55cca6d10362ae41c68140957f0e64b274abd8bea1cba55dc065137d2ae614e829b0b7a51da55bc7fd0f71002697f800904f12ad6331858d06612ace39081809563093c5a44aaf8dbe35fa556c36116a52aae5209130867b0594964833c8c8319043c14aa9813a4f3a553cb3b00e2303a552cb6300e23322551c32127812a8652083589493198c5244a9f944e1da254ec02505352a6e32885ce953302741504a978bbe02d254ac7f50e812a4e3fb87ef1b5d2a462ee94c31fd91c362f086630e1904d67819551026a4f547819551084a04d2372c5df2a82543c3d687a50dc92a3e32d9284951b18f42a7854918a92936133843d14992a2e0a5802e95071f7c5414a1f943e1da2544c9b327652a1e1c885332bbd2a163d985e3016b1e6c33740b1816202d2536c64d14d92a0e3288a409503049426c4a7f823a260253ec79b0f0513a6274851a94f717ac2f48fee94f3178c970866e94ef198c9304a7596a60d745984a2b803a28aa539c4eb0a3529c6a6b955094df04cca4c4a6d871e0a72434c80510d129ae007841c944b289464f4a69911e0a0a12bc25704191ebe3d387ae94cf058c5c44a659482099a531c7df07160d52530cfbd1f320c1c7a44a5f998e332c6648c93181e4a246624a5594aa3a842148f3e94bb003c20c4a5b89720a2252cc24d04962d7a52bc267097229041444a559e763cf42138e9e94a70d1c1334a51a112186c89c4a4f8c8229363bd85ce949747ec39485ce89d313a426c495b92b601da514c5a10b3a13e45144a498da61362518c2a10b7a28c23d7c7af04cd291e2bb846e948b206c20d4a4394863dbc75884251ee1290e521842908463ab2521ceab084e3db2520c72b0e4e173a51ec4fb0e5d28e61508a358b8a0be2325c64b04cd28ce52f93de9463171439747518fea1fdc6c347478e8e1d441334a2f9f5e3ee42118fb0945b554409a8429284528ae0128180945309143b68181023e1362513c4ef0a3528965f78d5902c635821d1c267074616343974a218b1a420a50fc38d0489287615981910f5a199c33686d30b9d286e3d287ad04cd28663a6875b04cd2856247900293b73cdc4ed8f2e89eb018427a4a1380762732508c737207d2836aeb851a941341b482b8eed08463bda200cfcb141210047654a09884610947664a0789ce1062502c4bf29ed280e4db875e93bb066c0d382448037006c4ee90329403538c79649ff8f761f7c302899a8dff1bfc3ef860a8adb02542b6829a93fb024c05d49fb8e5e1e6a4fccf091e5e3ce479293a722420c424d4c9a91e6d1116222866e93ef16341a5879b0b9d1bfe37f87fb0f7127ce14489bf132e09124f7c4fd233927b611e8237041d27963ef87d70ebd278627d923a93bb41042148ede93b710a474e4445936e11123c5c9950f15275e3d48662939f13b420c49cd8bae4ce24e3c1af033a1b7a4dec017130126ce0cf81b1048926b61868fc893531cdc79c49a59e3a1cdc79040ff81fe03cc12249a1837a1d94915499f93361eda4ccc67d2499264e00f84c4931f1de429e498998d631bc4c3cc7118e6512c6334197813e026c0cb49818b1a0bd24bfc53b129925de355946c929b192c22d494b8a72593a4a4c3990541251e6958d1d1a4a33e4a258d0a92671de42a1493187320a8a423c77503ad00b6016826687cf04340f1803907ce211c09f492b92e61a8c1fb49299e223edc0f18f4888b3116429f49219e2e3f641548f8c921f3e4478d82a91fc91b762a78549188518462d586dd0c2113d627a921291ef52fc92b48f5846e46ea468c1730489034606c80d10955231e94184272815230e4f68f4a88f70ba41dd847a917b12eca3c48bb92360b32450c2bb0c9d223e02f805b048900d60278427006921f62ea88a0806b062c01a807690ef1ddc1df87ba90db027412248698e4650b2433c7670762)) (q (ReplayFast.packedGroup 6 0xb640184a7004200b439a4a7594ea2d4206ec17d01b92eb612991dc95af13f4524923a95a32f7c5f08bad1d022f72556cb5f16762d944458b5481bb0374a484a9f95a24cc24e6c9cd1e590fb681083ed1da9183e5008ad70c1e0aa481684291db5183e7fc84291d8d070e24f81c30a364ffc35a8d59100e54ec30782d11cd64f1c25386ad1ce60f241dd8a9f09b62ab45de8b31179a2cbc5e98bab01860862556c07115592a7e1ec8a9f1d6539ce9e38d591dfa2b7c327846e8c1f0b4435a84a7014a39ac9e38d5908d2123c7458e77155a470c73987f31dee53fc67941c38d6a070c24f851b27fe129c3568f3705a20b1c560851b1d660f6479a8a2709d602643b48e49077e0ef49e9860e83871ad4052849f0d6e129c3498fd11d6e3ebc7dc842903860acc5e28cc516ae3324641942b1e734834a1d4f37ab6653a279ac2d107b23acc5138a1e9e53306c1b08c0a9e4730441dc8cd6939b3a6c79480371e4617ac4e64efb98d23bec65049cd9e5a27347944f3398ee2d3c6388c0524d231f2798cc17077233b277bc3c907763bda4cccc7b18ce31dc5a7899918e13cbe26a82749e4b18145264aad955a2d8a78cc69315be0e8433d4f09829207d4007802e9e07132c26483330429070e75b81c31ef12ce61258b38965f094c1268b2e9aef0eb46bb4c3d87720ebc61e4da58a9a369277ec4d509a60cca77dc3b9181126663fb899892f7153c4bd4ef7991a32f45b28cd72bd233b277ac4d30f71394e7dd8e531f593bce37b87070b9d3bc676283011d69372619592f1066535666ac8dc89ddb129c0108a4d0fbe2a6c2c6839c9caf007c72b44dfa236137c87b4eeb96ae02ac6074ee78c9a1e0a76fccc70cb6332a582c4b916093a768018e9c9dbb358417a4ed78156305a766c25f100e0f823e3cc7718d631cc5a78c6f0f8e31c2765c7df0e3a2a6a764cc7b18d60d7c6344eb387b629b41334eb19992328c1af8c929d5f17dc5354ead9f1e3c641548fe085330a641664eab8d1e17b406f951c8cf7282c63b8a0f180a31f4636867b24ad3a862458c709d3f16bc2e74a4194820d5a74ed3ff082e4e3c2ff83569d2b58146084e9196c22cc45af8b591d1f50acb024e8b97a22f345988bab178e50ec05595fc9d0f02ac5d54e798d1e39e2742d33725ba21ea724c2d11c9139ae7358bc49cfb129c066848f083505b66628c831962332c0b68c0e9cf3037c1664e7799520d846754e738fee470c5564e6f981e2d5c6628ccb24d232fa735cca306c2332258bc2bb1cba11ec14e8b17053539961688282942b127c50a4e63819a0a0a730cbcd16622eac5e990ed178d397e6e680cc9cbb0aec9d24e5984ce206c3974e57803a075c447435394820d4a09bcf21026e3e5a72ad4df1f7d394e1538f868ddf1184351434f98b20b5a163c6ef1f750a2e1ed83d914da0a2ca3882c704ce0d3c50f4e51854a3e1a727cd6105f139261dd829a9c8f0f244f34e43a1ee11ba377d59d1f591ba637785a70dd1390693f90b9267538fe32d87f113e12a2e0ad8a8a9c7704648bd40f38916348a04bc0f3012d38de9538cda9c670efc9624e2fa67603148f24d599ab22f441af8bc09ab30d8c6ac4e2b89163252713c0951c470afca404e1f8d6a2b7a70ec54d1741384e7098c929c3719dc9bf4e1981564bca6dfcdbf1991385e2fb86249c272f141ae8ca29c2331a45dd835d18d5381609083a09c03201c9884dff9ac20bda6fdc80526213166130880507c12c465888c58968f17145a34dd59baa10726fbd1370f7537ce3f990809bc730940dd8d0e95bf3c3456f44458bbe18642224de186820e241224ddb9faa0c147ce48c3abba230a6ead0df1035373e3d4879f14c92a4e11d8a929b9b08040fc824495071f945414dcb8b6645226e4cc9f191e0d845df4dc785ee519c39a4dc39946573c66445638ac62f3212bc1cb04ad36d695a8f9698b3326c5e68ce919da305c67087f1049231622b1cdb51755095e2b182569b7f324c1b18bc49b6b2efc5e1859917a5362e2f1879b0f3e19ba3d0c7a10eea25342374d878d4625ca6c2cd511ac3048408e82449ab7327ca918c929ab30d746564d2ba14e438c93f4d2598f64f745dd4d0b8e06337a683c7fb0ebd2c064008b008c97519c33146478c8e192a67cc951125e2352640c4fb182527264e489d098bf188c52d4c59826620c262ac56f294531463fd8a02988b1fec3dd4c4387264be417c4c4199b6334c674816b191130fe39591a890cf332c6588cc510ce303a613c5bd0b6a18925ffc97f08dd2bae01d8aea854707241514bf98fca1f8436c89ae8b6316fc2d84815810e20525f7ccb5196605ac6404b898cee52ea5a3c5b70cdd2cb65968c04916322c460c4b2d98ee31f44458c6c965730646788ce9111632e2594d0df09712c9e7ce8f4d06063efa549c23504152a362c88a8c93bf06ac88846118baa1842016c803005901fe336807e931b152c4ef44f7854a13da02ac43900a922f63fa898c8efb1fd454944598efa22f20e9c1d308b121de40088768bdf0dc42f74aed8daa2bb24aac06112a92c9625380208cd319a433284a70042173a591c60104cd18be31f862e85d7514c1754b21802a433a58fc0e104892a6e253802115352c761b591aa8f0300543c04a6f849229ba58dc3051f492c661aa9453132d2c5e2de801d2169) (q (ReplayFast.packedGroup 6 0x3d227c7cd6105e13e36a158b2e8c2708dc3094f89838e028a588d0890bda2c427bad3e704193dce0ff81f709b9292652484c49ee3005c9fe4f6f824600ba7b6c54d21093dae9c18a5c8c97192c8724ed188463b4236ed4370db93cee27c8f3a9ed3213c09d4f6789f248ea784c1fd1e113d9604c8f5f80ba038255dcabb005d3d76ae88c1a9eb7332cae98cc490bb031442e4f378cea3cda533cb8514ce2cd2616cc2d175e229c6194db18efa25ec6854da59b4a36c27a8cc0b1756229c60b4f3f9e7e305a685cd0b17a53cfe60992a717553cf66798ceb0a9e306a79dcb0d0d463b9a6a3cccb1992324c662928d181d351612888fe97cf35145f388a71a8d342e6858cec976b093c5da4f3992e6136279bc7f50d3d3cd63fb873c8ac32c042b0831294e300dc01e8ea6826b29c409a4b1f911e0d1458f4f33847a08dc1054f2d86820d0c78cc3972c9e091240ac0331fe63fec8049035206e013440a4b1190260a0c2fe805b09111b5ea1b86d709061632350c6a1162136ce5e98bcb0a922f325a4c77d0fe61fe46d949eb974215345a440d981b227aa21ec43d02ae084a77ec9af1dc5125e3ed84969def35842614eeb8462084c83f907902ae4a6c140884a9dcf4d5419843138fb20c4a55ccab916753b8e2098728990b19dc33a8c849c2f177c70b4edb876e3f22143d089050e29922d7c5af221d3b564cd87ba9d971b5493a4397848a0e5c6ff4e6f932e0d62730d44f0a7d145e59490b48a07145c28184189c773b8c81c84292091373e9458cf09adb10dc9f949cd8fb22732695c2512c092c9e0e5853e892b117c24a49fd93fa3f0a58dc28514d22bb425c43059d8a0c1475a4ab996ca0ec45aa41cd839a0bcca3387e6839b0e840e6823d28ce3b72500c7f11a551cce4d58dce815f2ae459383f5119220e43998f13108e02ba399cab9164e0fd446488390e660c0c50081e51f4902be96180af01123ff2399cf510e663c1255ccaeb164d28061818b271e1e28047c247338e663d4a500d221258527f658d8fe6939b1f7c3f28a4a9333117c4a4ce79211217b2423cfc31e96078c78947c7829a44223d7c28509721ddc142828314d212e400e801f108d1e1e1d683b91ad90236046906f20b2109c831460f813a2522205c64d072a102c26141778c1e14540bb468184a63ce2307c1770d02183a309c23d15e5183e4cc861313fa1adc0bb8ecd139a183c35a88e11d921ff424787868c1f05dc3098ecd139a26644fe86b70d5a1ad40648a0105a23b3421087fd094e128c247860f0f0e1ebc27587c69333266430981771d9a23844e685131d61273675491ab0e4e38ec48f499993fa1adc2538693139a127c72f46138d6a184a3c3c4211571184e4fe861308de1ae424f84a3091e10fc3c389fd0d6e05dc25382d1157226623c3c48f0946127c73046138946151c35c849f091e39844fe86b702ee129c1688ab918f62d3c6028c7d18ce31dc63887ef0496184c1ea80c30b0205ac33e9081122a24449ca8c7312a20ff421393ff14121e1c38b8c6a9573097c1688ecd1cde3af455c94ef09b610a4a788fe89cdf295455c94ef09b610a478e4e61894e398210cc2530431398672f8e6e8c1f129c237849f0946123c21f864f1cbe183c4cc4e5f9dd631ba4e6ca011399384626b827493fb05dc2538e11008648944fe809113b938460bb88f5222e029435b825f1d9a0e9424f84a3091e11844e78e5f120a3af47088cc89cbf129c0bb825f11ea445c35b84a3093e123c4e780a51d7a39ba708cc0f198a3a0466147398fee1ce25ffc48502812bfe007824502820364017468184aa129c0108680957726540324443888623d253ac995221121b604c886c937b02e405989948d0305340b881b68a8b066c1f8c6df24490fb608c873481930fb406483f082ef128c0bb443da0fe485483c8aba8387072c86f41778a8a26f453a86b70386200c25380212c9a12a439181770ebe4d841c5843d0d012b8e00f80e11ac129d635a8ecb0a8a29d40e186b71006127c2478e1315923af253ac5451d9626f416883d90d5a070c35b8ed50e8a068c7598e1115c6136c2538a75093e123c7098ac500e22adc730801d001e07ec5ff4ae3894e127c2478e131d7a2adc02e80611cbd2ade27e8418937b070c76d86b50a8a3b2c35b8e1105a2070c4de8adf0d5a2b8c55b87450346163c56c4ae38c9e38444019311094e29d4237849f091e384c730807109a63f5c5648acf00360c2c04649bd90060f84119931105a2129c53a80a50d5a127c2478e13137a2bfc57149bd8ada26f40414ae39e6639840388ae327b11a0634086229db712a411a880307c13b563d181a29d97070c39886b71f723ebc75b882d0bd63de2739c4d304252bfe37e8ab793ca2ada2a2c6b70386200c57f85448cf7083c234820a8a8b1ad42a283d907760f240e1953d05a21adc4018e731fae2b2c76586b70386129c40182fb0d26127c2478ac90cf62b145ab8ccb198a303c8768cbe9d97200c3af871f08c250247654ec7a05640c43c890289cef0e5477346ff8e3e3b2a2a2c6b50d6e070c25380210dfe54f42a288031ce61d7c38f89e507c208cc73b82fb28123bf478c84df08dd39de35b81c3094e0084a9e854510061d7c38f871d08c2129ca0483331b9244647764e738e0a070a686cc21076234325f0cae31d85) (ReplayFast.packedGroup 6 0x10944904847861a4b8a2f8c50f0be11d46589884720023d741268bef0b32335c6578c8d2896337a2f8c103015e445c26a851509ae144c27f8153099656b41ed911702520e9425384910ea2117c6c58ee31d7a17c2771c53d0f4a4faa2f8ccc9181e330c2f88cc49b17197c20b87a52bb51d46ad683a5094e11bc47e865f0f6e3af49f5875095db56e47e240af820602ba52fcee31df502be0d680ae8ea3297c6108d1b1a2e34542f8c7510be12b768ce82cd1cf2522a039c01b00e525f601b8ee480e7412c81d8ee500e64102423cf5b192508fe2db8976839b134c23740af92fa0dd405741238f1e282204fc123013d02be1b780f7047e12442538515059e0f7c1eb85130c52134c0d084ff008a09740d981cd15ba29e422f8667220e3e543cf865f108e400475e80ae908f400447f801b108e303a56ec46f1e7e23f4869865f25c2019456e45378fbe1f5c6c5423f81ee144c24881a109fe0dbc12e84a707ae0b3c1ef8aec813f027c29b823e9ff73fec662502184e21a445119431142d407e2538629203e0c3c4f383331ab63bec7e2501f859e28d61c38a35287d402e0a683d728ad40262ea85d31fd9073612e84a706de0b3c1ef81cc95db091480088c3039b310c57681cca00f494c63e5005990e3364654944b19a140065678c929fff0aac78e474398f61d0c6374acd959a3fa2621c2451ac2310a7fbc4b71b9e3fdc4584ffd950a543c3974c25984630927fdccc30a96303a34ac69528093fe663e854f18ed3fde2a6854f19c13e367c6942b17992ce61248b389fe71ab44c04d77874e0ed465e45618ac23012632c2432872131261ecc3d1aee31927f0c7f30b353f2e63a8c770a9231f27a8c5bd04fa4a6c15090d89e7f2be447e8a6887e7175c1f94ddb9bb63efa794c24f031d049e010802f024e02ea793c99d05ad1cce28887329e0f07dc0ae49fb86d227ea77bc09101c13b8e2b083b518393a563698e58908f0ecc42347598e561d62399c0210d6a0b5c1eb8da50a261cca47fc3b3074e3032399c3df11fe178c1bd8a790cce1cca47fc3690e12178ca878b4711fd364e2c085850b0e364a001c003136e1d62591d0791fe517f614285fd21be2c8a3bcc2670c0a1de258ac9b716293a463fa87f118c90c2e7db8fc306163f9a747ca3d0b1a41da093c9bf024d20863f88820988702746214e8b877a47c26b6c68b1dc52d262c88b4885331adc6b640d781ae0a624bfc3bf26310b2632482c891fb027c4bf43eb91fa008203ac3eb00e927ce13689f28b830d842e04ad58eee2b526d5c24b2359231e3fb88c6934315344d049f784e227da11cc233047127162f189c49b4b144c19e4d0b99ca152c6754ca7a3e208440e38472984b34d4696854d184931767118f1898af24943744c2f8d461dd49198472949f369462e8c650a92315a51ec30f279241da4ffca4f24e90cf6285833c91ff28f405a446d8efe166a21ec80113fd0cf616b846d087a194c010848b08ce10b421b846b11fe19b44008877092e0c4c3dd8b010ee2266c3028273162e09f41608dc906b60f7477b8331025230bc5778fcb1d223a2c7a8824b067a32a42a58ca691ff11ac245846d087a194c6178fcb1d223a2c12788ff165602ac7894b2b982e3a5460c48ff8efa3c8c798960511fe2cac23d8caa985f31e45dd8c771d1e31c2616c54d1a592bbe5778fc297cf3ca45d549f9892e51624d6cdb103ce079478346a1a9b63ae2236c43d2942056427d846c887b142c21e4561876e0ecc63e443d88d610f2236c25908da083c26c81c51fc215845a3443d88ce13ec21e86a106f60cd43298021091610e422f89ad0cf227e4336849710ee20043dd83ed08e6266c86d82d694cf0ea463649f993f23c9c63449f982520d6c7e58f3f0efa36ac68549ad8842136483a84ad1256230c64f8c6914ce30bc05589f90772328443b8d2a887b0964a2b85790042055c7fc86a106f610e4216843d04f60b5a350c46b08ce13ec7fb86a1193e43543298021091610b421b89ad1ff619b424b831310ee200413382d713361814139827d1ab230b45f383ad1f593fee86a8f2799422d4464e8c9b236630224d4c9a91e4d1a8686a830f20ee04647ec848b08be1a827ecc49710ee200439a46a1861e41dc5a38dd10d460c3c09486531fb21a847db4ff788ce4354109907920fe47c412c9609262205247fb8b4705ae1f643ed82f708e641dc1aa82cd193e35641398c691f5a2f9c1d78ca09ff326fc1084c1f9a06307c2a78cfe8cf3005433c4ff7838e48527face2304cd3fce7c48fef82ae05240174edb9c8a516a6d5c6e11db536966d2854f0a9636aa702c2f51c0a0bca7f0c259149130be6178c3302c62eba524c20f038a072c2624561892e15844008a489ec3191489f4db19ec2405c0f18f268d431a846d88fca9fb31a845618fcb251a0d8c5d54fcb97a233546778e8f19d53b2e08c93c91d960bc27d4c87708e539467288fac9f2f33ac654836117992846508903a9f2b191488391d89f2317b416b4f198816099a695cc0918d20eb46484d018d1e037c78c4bd58c8a4764a288edd220d2cbe21685ec8eff0944597412185ea0bcc09090fa8ab71ffc2ad877e85930b24a2849ad97aa340467f8d2b19f921f639b887c8b7f16fc3939460861f0c3c7c889ad1e953e4618583091eb10c3e7d68fbd061e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1435783770c5101f600b801f00f91fa61ba80808e5337dc19842c586ea0b14399808086d7014c07042df89ce1ca2162c2c50e121ccc16f82c50bc61ad416b84ab27020da44cc42df858a1c24162859f0eaa178c35a8b470cde543c4fd42c588d61ad416288150fd21ccc22f84ab16220dac16f47e98b3a20541eb836908be3cea162c6b506ea205416282df8e66117c23384ab05ae0ddc50685ec858b16742d0881505ae0da41eb8f23057e27e416285b706621fa416f8f669e47167440a83d706d23c8c43b8b0c9e4720541b483d706ee3c8a4fdc4f913f53cfe12588209e47543c2d0859d05ae0cf4246821306623c8c0a094830fda0b32772c3470509205623588149adb33145e28cc9194635163fb8d4493b71ffc2b8866d1da9205639986b5102a12ac22f89db06d2252416b49db8d6a1ccc40a845f0956119c0d683210042276c189866d06d254e44008b110a361eec6b6899a93b71ad4399881508be12ac0d680212a1e0da41bb8b110a36052c0ad80dd151602747c884ed07ba2bfa40ac6b50e6606b4190835b1dca20541b4848d0b3a0b5c2cf87bb0626125c010866d1336036c646960d0252181475e827302b2328c5e28cc92596303a40acee50b3a1ad439981ad062e0c8422f848d2c1a3ba457786a1102a100480184cb09ed20560ac8ef48d431a8474c44f7902a10a401b8fdf1fba3c747e284f71f252056a6f881513b53b962cf859d035a0c843228ee50f761ddc54c82a1003a02641b48a289dcb0c842ce85a10c8a49f435a8733035a543c2468ee52c1a3c8e7748ebd1deb332c6638b57197e397c5e28c0f04922082774c7432b663b02772c4f9082d39de12894b69b1731ac63d8bbb1a8a31da6a8c4ed0a351b7640986dc812f01cc04b4d479dd240fc214904c9a6f3174adf45018fee14025dcc4d508dd254e326829e8ef741fc87c87688a031fe469b441f8fa22ee21d0cf8f1dba07243bd89530741060620d8501083d018603081809a570cfc76e4a9395261da4549858a9a170d046854d0da86e05fc685c751048924ce482950f1265323627c841894e737fc1ac4993943229ca4a6c58d1cee099a2ffc5ff148d1b3e4c9841e8bff208c4a687b689e313c42ff86cf0e5d31263ed87e10f711f2e3e5873a987f0d4461f913098772a641664c21a8a256f43b4432d865a324a5f7c81b08392bf620b948b0bfe24c2567cd0b18352a567518a9492630274b27864d12611136044844c916322c4607495392a615b42e28edc9523593c1cc8a9e95032a448654a6784da018c01748ff9a5623fc5338c0494a75224a364a3990ee47624d8c2ab1d71261e26d94ef08522b324b4cc6f286231a24a3c23113363112200c40100351fb604e8d61072628e2200c401054a29523c3c2c314a51d4604e8393265a37fa325cd610c9501ce081810100e605343a8911727ed1d4680580728df31f643ef8ef523c11b461b78ea923561f643688afd07c11a46839869120c6176483046918ba6175483246718dfa279a2f8cedf18dd0cb663783b3181d09761268e1a82df261c6354073820201ca057cf95270101ce081807302de02bc0a99129222e097482d85150a1e144c27f85f1094e19c431482cf07c244143eb8467065a1b6c2f1938107421a4437c85938b261e1c62483af18751be65218a55080207841528c048d23006c433432d865a13641cf896907ed05be039865304ba145428785130be202bc253816f0d2244146a386291d791a462488e9c82df01cc28984ff0be202bc0b784d7059e09742539105168e124451e900082df01cc28a850f0a2613fc2f880af059e129c329825d220a29e46a3830f09222b3a039c25d0be202bc16783e1220a1fb43ec87db02de054c82d9279222e29a403945939a1a34721cfca81065901ce0578153222e097482d84a70a2a144c314850f09fe17c4118818309224e3c3028073073e164c36d84d30df21c2c23785cf0c9e47a4433459380e60cb42c984d907ee25a40924593894e18a41cf854718de1a442c98f308d23245c49b8f231992331c76f8f36873f290c52a8a0903c20aac6024073894e18a407180731f8e006c76f874282df09742f880af07c21f6428a8513220a0b3c27f818302de411c8d584d5233a129c31480e308de193c56f8ebd0e86308467d8d1d076e01ca0b7c25d0be202bc1f087d70fda129c28a8513220a0b3c28784ff09221a44894911702de1d441cf83a11aa2407a348c62909aa135c237864f15be1d0c7648947205e409c3c890188ce312449c7464b9dba519c4c045f18206143c32584a70a26145431484ff0be209740a88145033627747b580d31d7a288a325c671015e145427f825d094e44a4823845f0c960b3c1ed88e1168e3ff4348464b815e44a4338845f04ba411c24884a70a26145431480e3059e0f6c3258bee8ce3129c05785130a2a18a427f825d092232340a9905b22524e3c47083bb1362117433886db1d7a219a338c15309b2049433849b184ba32340a9905b015e44a4167846f09a61a46348816f02a601143388a35136132362f88c8d01ee2772646c491015e145428984ff04ba44a4823938f191a129c31482cf0c9e3af46378eb11581323605791290a26124412e9047094e145431480e308de134c1678bef8a2613fc9c7816f008a40844d89001146a04d2589c4db29de) (ReplayFast.packedGroup 6 0x20c31e84d709aa14549e0827509963b6c59381fd23fe07d401080430e9a1d6c2b48095005e05ec69b85ed26f105ee447817b1cde0914164894c8ad30d6c041863d09aa132c28a8edb164e4f040fe91ff09fa1434288805509ae00840218b15123603642b4827502523b2c8108a1112f92c56041863d09ae179426a84cb0a2a3b6c59393c103fa07d402a8021008604a412280b3132e3b2c8108bf927860d6c13a84fd0a1a144428a8b1505a225f25fccbf909112c5613a84fd0a1a14449e182d1142340044fe8d771f9525f600d8b9719962f1466087f30e0518f628a8edb03fa07d49e084fd0042010c784800f012215a43b6408389fa144426b804302b2020c91280cd08d602442f2837713ca18f44028bee8c7b00844e889e50912194458a93c2862b2b1c71d8ee11a8e1e3452786bd0c7a284418a860d12f9405e5e98caf06c233ca763cec7203a405c3c6901a952f00f498746218bbe543c3ab86208d4b1f6c3f286a5152d082e9988a99041540960398021137940860e48ecb07351d5e3ab8749152d40565668921084653ba783c23b143d045e08b8f069423284480a501f84c20f82473c58d11cd40662658fb49cb70bec72d830ea00b4d84187495f8e4656041c7838712bd3dbea9e8c9c9dcb0924a314a7f945621b2394c7df0fb212e4772434182b208c416b83df138213341a08a7f057e3b2a0a3c3cb0af6200412c81590e12185c0a387289177009400a82971175315e454830d18ae23122a2c4ff268106be21690028353015c6bd41a7834e15120cec42d2b5d049e02b826d007e01e407d81a9033a06bc4e381271ede09127fac16710d5025e04b8eda8a8b01cc2a24b2183c604ea4e3c9c716411fa608187e897ff06d48b781030e6508061008bff1b993f7e01f8ef90f0203e43184aa39546080c7ecc1a503320fc27caca4b17dd3dd69ff8813294d3a7e02581769c234fc49f04dc98fb258ca58fcb1f14d1076e25181da95231ddc9fd47ff9eea084a3e2cadd0bd919f62758af28ae74cc474f41db8796076c2b945758cfa1f122b9c5730b4215d41078231042602e44df8e1123c226e43ff8a910f7a1dcc13a8dc91de5076e2b9857503b53cb62d080fd09ba143ca4a4edd807e03f43184e9f95520832708c3cb1c2139de5758c2a9c2315d42b9846b042535063b887b69213242461545738ae6135c1e5857508be09d2591c9e50f6d234e74e931481b7036c7f745738ae615d410188d28ae735040fb84a5004215d470887ff09ae276c3dd81c70ae611cc2518b231b93036c16b4d418b4215d41e5821098770f74122496f8a1a12aa176cdc906560bb41ca896e8b27164c25b8fc297ab092c055916895f70eec0eb4ab38cea19dc6a04a7397aa342c7ca49d784a6422a0aac155008924b611e81c91875239e7968edc8ccb1ff42f0879f0cca1a944eb8e9e842b0854950925090e709d492d95329097162c53946d78862467232acdff05ee00941b54637849e20822e0c623156508e633b94c082131fcc11c865481eb1fcc128859b122a23eca0a895110aa058c38a80f527624db438192d9021201b42ea92ff021a24b227bc917044e461224dd27b0473089c8e040f582ce497206ac0c5214e0ffc41d40d382b20dea058c3d709ee126c06980d5025209841ad8073094e08c42508bc5198e1fe43818cc10b8208e407a817d01621f722e0c2cf01a612840398bc509ee129c66387f902520d6c3818cc1093603542e0815d0c6e046c27e8af706f5170606984a1094e13dc6418073178a094466384d511d23a2c0e3829b18de3c3470d44f781a612942508cc489370564167832506ee0da419084d501a604a41ad8073094e0f7c2508bc5198e320c6078ca319920f5433b824902ca1c5c3fa85c1094a33142c0915510e62bc43b087ba893312643fc9426893333a43fa8cea81a71354252810101ee126c16780d30eba0dc41bb842101aa04a4130835b00e61f74745849907ae132c27e924315963af48ce8adf0d4213dc57740d38936108406a826100e6129c28d86d706f62c0c0bf82cf102650dc13881190c6e034c2c5884b07be03746e3423980e603d411c80fe8daf1084253862909363af406a80730842052c190823101a60b3c18b83690a36129c314849b025209841ad8d5109d6204c122810109320f7c1cc8aef0d422b7c26584f788be13da1ccc769073224c432493a2893701cc025449980e6129c5dd8c7918d6401463b40d589420104167801302520d6c03984a727e603545dd8c7918ce31bc33b86d706e231ac0b2849b18ee12642818ebc8daf31bc2538c7900e62eec63d87430dae39dc63b46d7894e31e43fa80731776126463888e715f503562528ff500e604a40098017008601041eb83df0942129c9f984d720320dec26a82cf002a098428d8fdf0e5a05fc40983591fb2407c06a86d709063cb280fca450836254ca878adea0330d6c1b884fd0a1a124420c8ebd201701cc2538bc5198e328c662900582ca126a7fec95304cd3fd600c801500262a2a7efc15b1fbb2c0c1bd4f6ba4b63fd27aec62f13e93d6e1eb96089e7750bc5ef49b98fb626e2482c9050d460f3a791d54f093e566a6fbd09301d52e5e8028cc4941b099c1a187e693f72e5c0558c4693f31adc3f14307860e4eb2030c4ed00c126662bb8876902b15f410942c58e66)) (q (ReplayFast.packedGroup 6 0x6e487d48d5894e23541678edf047123562488101059e01cc25388d51b1a34fc6c48bf71b22346c559917904a235ac8ba85470a9e3a2c62348d599960b3c57d810100e6129c66288d5198e2c544a1891924ae4f845d88b33878e528246ac0731b7e2ccc58a893d128624ec4a88919125e23549f08be89667129c6634b1592c6320a46ac3b511a908e603984a71a2e2f5c68c8cf50e86094411c4afb80e6129c68b8bd71a322e2467a4add8202214c26a8e8a95a3201456c876912be51c4565817902fa170475947cb8cee0ae23e1c7c30f952ae62e7899b0f361ef2557c8a115992a8e18e9360953708f478347c581be1f12368c25f0da1102e3eb840a951b016cad44689877e569230fc24d1671035e34480d6815f129c0574403a9463baa03ac40300e9111630f844494e70964653404380863c22143c26d050d1e863cf87a09497159461743978daa0e5a205c7e1081528e65dd8073169d28a611b91c901b128461d391ae88af173c22b8a9a93d721b414f49b789ee49ea4d6cdc3192525f63fa87f11b211b3e05582ae815f0b3c05742a389ce1b3a057c645053e0074057950f0942124420d84a513ea0a8c32981031d7a09766628cc719060974607491b935a36c479581e11ec502be057857714710b4e4e689b70a350a8e1678645054649bc16983bd23b102be1678645227e246c20685e3270202bc3668319020a29ca48dc40d0bc64e043d4901e91a70a3c1d690b290cb3c747c982a51f89218e336899b1495217e253880518b22a143af4837878e2bea418d13f24da397404e8345187520b607790e301d9204628a80808eaf4aecb13470d8af227b2092c32f03e204922edc04d006e176c2d484290bd622fcadb92f5078620b444c8697049e519443746f5884a3a121b6c99b06d918f61e4875710c9164e21b80f08ad3236c4754517807e54c21ffce8716610d0635b843b02061454408433988ba17b218ad5b51fc507f650d83ce832b1d4c38640e9a33a39e4a8d8adc8107144419e405580aa13ec021846109aa008426581fd003a270c2108d7d086e142c049809113ba009404180a5025202cc235815d093e122c07483a515460f241dd831506720b747db8fe3032a316c6d78dad1b462ce43be8737106106563bf8b4908da244c85e819518c631846b88737247d0ce619c877f28262d244898917125e21041a093490cb649c4b028c4a86830d0433a929717522e7c5c88b4d17461c54a4743419b2e313c7408d9a86730ce45d28c031b3235d46d08da7049e03141e881c11fe90ce632d833913d63f9219cc3391042092c5da4339989a38fc6ca4315980a2b4428b82491a6a34cc6968b751a52348c6988d0f1bc61df43b280c502ce1c5433a83d121dd03a602a804308c207f4059849f004a024c04889dd02ba11ac28584fb09aa0084265801d1386025404184d7014a04a44f380e906d20f743b640e9886e0cac0748e532bda293c18a8fed0e6e3fa218acae10e6e440c7e442dd951a53ea0c3cae11fd103a631e8c7c80ab07f4059818701d22a8c0fe809301222774021846109aa0084265801d13860254012808300aa135c235815d13ce0c5c14c83dd07361b7c6a88ebd0b25061e07481fd012602444ee801d09ae28a41b480b31db503a60fe80930122277416e93c1079207f4049809113ba0b741018339074a010c23084d50042132c00e89c30106015426b80a502520c546028341030e236c28d848d0b422abc0af856901d22f8c5ec8b3317ba2f6c062854d07fe217c0ca45699a3a34545b68d110a9a06f40628daa81d309242b4886303d206f46908d2701d22dca2b4c85511f606340388b6f16ee505c5b84187980a145c5148569030e2b4228bcb492692462469741879a6234cc5ba81871a110d06251848f02ee15a480186b71d790c5616e81fd012602444ee93c10086118426a8021099600744e18055062a05dc1dd880705a2145a18ac2dd040607f4049809113ba4f04021846109aa0084265801d1386020c02a83bb062a13e42cf848d1baa3bd43f18ebc862b07f4049809113ba0b74230808309560f645578d511f210b760fe809301222774021846109aa0084265801d13860254012808300aa135c0528129068211ac0ae89e70656435428d883709561bd416e84b72bd90b76235846105ae2f8486a832b05f639e458887e305d20c5416e8bb300e22ae237ad0d50dea15a241bc48f02ee234c73246f5a1aa18f469c8d3b1a6a2f8c5bc87f5238518f66028ec70c7a308c616463d8dea2d2431e8223037a49945b946f585b23cec59c82e922a6343a31ecb4912d515a66028d1d1a2e12dc68a87f3106d0d0605981fd88c2020c26a92251afe07f40ac814d23fe0d04251859f0ad10d0601092251fde07d40fe888f029a05640218f0908c2020c02a8341093e3f740bb434188c2020c912814d03fa13546bf91ff02b20d043ec8569a6220084021837b132e0b5c48d84cc868301540218461010648940a680211fde07d40fe888f0ad213ec26b84d508d635fc13a815902520d041ef89b51ab23b1c67686f519e50d062308083244a35fc9888021244a3fbc0fa81fd111e05340ac8d7f00860dec1a08e6e8ad3146c06e84aa810713f428880830eba1adc9e18569003a03346bf8dfa8ad34afc7c8417b8a9e3872041c46b0a2a020c9e08edb1bf6) (q (ReplayFast.packedGroup 6 0x6ec125885c91ef156c1e488f58a1a1234251849d09f2324c476cc9f193a3254a8a8c968f43156c40484a5093a128c0ed848d0a1a207c28784f90f41235e025888c91ab108c49047a18f46197c1e487a0918f06e43e08d668f431b6c0258ebd1b7e1e82449cd1b06c62f5a448c3c9077e25cc44887b309b122461df83c9112245ec9b08d409123217c7228d6100fa0af447a888d130e36fc560488dab661d0c6928ed890bf371c0128ae2903f143425187e290170f5c2ad47a19926303c6648b57198e33045e28eef049650423acd3311c85156e25284a305ae15c43ac94ff101215c43ac87bd0ee6156c13183e10a1a129401087a10a1e207c77947a1894a098c24e81db091a143440483e10ab615c43ac86890f7a478427c87a10ee626e425193f30042143c3838ef306f62a849c786048f434d840128e450f411d66251855b0a6e098c40483e1094a0b14333850d0042143c779837b0eb20b5a2adc26310120f84251849d27e6143424684a5004215c40ed887704ea1eec24b855b0cda276c16287710a1e13e440582e5083210f416b881f84fa0dea405c4f90a1e202413183e109b23d9c1fb8c65004a3d441bd46ab849e474a091c08d0246006a016c6ab0059107ea5b860d083d1f0e05583b327951d068af879688771adc21d410f821e3132390c103234910ee135957d08751c4e15d8a6d07b20f6c54d8b048e23008c16b46e39e423f241558fec85fb0bf41848f468c9f30640558c788c971f0c3cb463d85923ff2298c18b16410fa61f48089263d10062eb921c873708f40e5824287230c6c9f342a79eae0a9c7a2416d86e20a0a045c16d1fa50126024808b10150ade6e78cca84c311bc245936284bb12843994257868a29a211ccf33152505b67c582a71f7d04d62bb8688804f32dc2858cb080471284011850d026a009c0118377020616eca9e8491059e129c0b6865310be543c39084171d7a129c12e416d804e008c382816c82df51c4759416d826a009c011837718b20eec2dd953d100a12440808103059e0984039886915923f5c4c48acb158a05b209ac02700460ddc62c83bb020616eca9e88050922040416784a7184e18f43a9829d026a0c6c89e850d09fa56144c48b1302d904d6013802306ee31641dd84a7184e077c2dd8491059e294c15887830c7a04043a9855f0a6211ba013c023100a124408082cf094e009c62c816f09fa08e409a81df184e294c3a9874913ea0ac47598257079e0e2c89e9001131236d409b898b0552523212bc85304ae1e0a09ac2390922008c08180270a1a05bc62c880502020b3c13084a7026a1c8c74e895f10d2217c269846f087e191c15b82572b92083215bc391158a0ada1c8cc7d18e2319c63b88f7180907f61428af92bb629a209ac2cf04c2008c40284a7092203dc32582390206009c27e816f18b204040399001026a26241c8885315a207f21c8c50d09fa26248008073094e0e44269846f0c9e07f64c381fc87232b244b49431056f3b7c12e4135847212440118103004e13f40b784a701c6217ca878745082e04d211cc4910046040c013816f100a03dc1678261094e038c37e8577047221a43af8ac91646192c2e38135142d08e6167802304c212442bb86fd09fa05bc40280f7094e294c3a48b01048613620fece13158105be0398103004e03dc130806f00463164094880509220b3c253850d09ae08e40b78ac91d7a0e420b7c4a7059e1244011802718b203dc130806f0206135c11c850d09fa01cc26a8129100a04046138a530e9256141588eb3056e07f4b0489f507362c4c0b7439b80e60e46709900a83fb0f3c33c81fd0bfd0ade1308073077a0e44172876c847320144348723227a294c133838b1b8d059674c89b11d85009e0588027059e09840118805094e124407b83710c960f5c0b288c3192505960588027059e09840118805094e124407b83710c960f5c080810300e6230c6348bbf193a32546478c85047205947868ebd0c0e4edc2528c9a82cb323c0b28c7f051a2a4c8f98c091122092477292d7192206f415b8c98847331fc64a80cf0b0e01cc5df83fd28ae46dc60488ed0492224c91491f3037206ec146839b1921009e3aa8023894a0b3c2538239191208e42538cef0472129c6748239094e31e420093e112222394861891512a2215412887f70472009c24880f70202040c167826100e6129c3718cd3188245b48f991b704e60a3c1fe8427118e32e46558add02fe50dc9ff8023116209141c480b11d2d1b8e9f08911218624544a882510fee502c3718cd3188232acad3916c8dc74f8448a89510fee502c48888e52186570c70887410e221c4c6698c9d146e28ec8b691f3236e47e437182790c76207a200c23900e6129c5e74239804e08e430687f52b5a12440808103059e01cc6428901127a250c49c88fb12a2235c86188d519a231dc5e68c87283a502c067888d236e47cc66c8ca904e60ff414693ff07ae100246ac2cf092232144808939218601cc07194b704a23a9451c8bbd178e2b74a5c8bc28473009c248810102060b3c03984a715662f4424c8ceb19aa31ec645825127be386ca6089110ca6430c47291f3236e0a3421384da804f0b3c11c88d509220b3c0398cc51992160465f8c83178a0f54067825127c2244486188e522da47cc8db828d051e009c658881d077e) (ReplayFast.packedGroup 6 0x374c6e285e1086e1d4c892400d807a23c431a8439060e002c0d4800d07f63932006c46b0017022422e8089088e388401d85830b02133c005800d03c6154c483890b11de2314aac90e907ea108422f80891cf6027c746400d81e602242248e21010a1b6c703847d085a56bc22f86af1bf2383c6de85db1c1a13e4ac2400b888e38840448449010a043c0058e0d08be383c8748407117d002e2238e2100761f4c3e785870b06089410f822b045e16142c081e30aa6241c486890b066e22b44278839118a102418390e9273a0fd42d285a3081e002c00691eb015a04fc09c80ef107e20ec41e8855218622bc444925d05720bfc1848383052a0ab2357c43901e6022423e84f92681133e2248e0b01123884223808509923a24aac8825118a43a422f8e92880f22b420483071b7a4e6c6fc410f9c42175c223803b0846101c1fc4089888e043c22480891be9043e2b580f38b06160407984cf18a6161c6ca844709222e840558d2c81e7157c07984a7099e111c2c38581091e043a079c08501e61abc8c9848b08a2124423780210bc614dc49992330a7a08f423986cb135e12243c484bb0f9e08942c285811ade559c5ce8d9f0f8a43046a147898bc61ea4333881b0b9d1abe07984cf088e161c2c08c4d0156008c5cc40f381e6161c2c084911a4503ce04285850b0203cc255845108de34a429b91a081e7161c2c080f2899f112404284cf091e1abc23382130f1249cc6db4789810a1abc224846704261ecc1d28653099e123c36d87d30f9e160c3e485811b46369c3cb8967126e4d1c69646af8af2133c2c1858108de114467044cf8d5e160c2c085871b2a072c224845d099d1abe2c185810b0e36540e58d930ace560a2ecc0230955022671880891c5116ae6138db68aa31abca6344cf84b20832227c875259d112626b8084888f021422384d71bad111e04285870b06379c01e84491be2117c6f484c91bd65564479882511ba231422385a5185511266f3803d010a0fec45f88ef2ab213246f5437d8846101c89140858892113c1be8037010a38f42678e3086fb38f41be8de7010a39c422785508893113c1be80851c7a11246f38e710aa339b473484611ccd11262278e310892021471e803d099f133c71c44498892021471e8e391bea3704ab092ed25fa241c02c8e15115a0c1c71244498aa204041be84488aa3113c1be85510b55133e2ee84ce8aa300dc2a845ab8202379a2a8c1011c7a17741be80851be237b4267c9092ac1113e1be80851c7a11a422e8df11bce37a4aaf88df1196209445f88a91bae558c267437d9c7a0df4710803b0bb230ac462890b2ac238c42af859d0b06160467043078b0e1614a0140898112161c2c19555060d0df6042837d1ce1027e273847d0832364c04f85a1001d0df601d8e3d0bba02141be8e8d2626558a1bec0852ad6021471e85830b0255dc462890b0aa6078c2658e0e810b113c71e837d08d6379c0428e032aba237c41284cb1b39113e1be8e3d0bba16ac2358dd88893040c6dd437d810a117c2358e3d1bd2399c7049577117e23bcab184cb1cfd021622f846b1c7a160c2c08085136238f4235845f0aa2175404285ab13b50c1e2c185812ab502162c385830b02379c6f48467115237b445f88c5112a232c485844f0892111c2a98ddd010a18b40f282a11bca0df41c383071bbd15463c48de71bd237bc2ef86af08ce22a46f688bf118a232c485844f0aa237743c293808f13160c2c087891363399c23388a91d0626c446247898f12276e2c1858108ce5574ab98e6c9363078cab847898bba16aeb25955c8623177418890c7118216ac3c44407a136101a2a8c5830b0215424d0c423080d10262c38585009e10942044175870e3aa20b7c29d02de1da42de85c502e605d2305c5c70c15262e9a985f70bd925a60e483bd041d197e52e84170cbe072486f495f94623daa480c24b1341064e038824f122a245c42a88410326089c35548f78c9a068a463c65b22e922462d089ce8c0b47843028ab890bb0b1c48d8c0490af3c141548f448a3f3ecc7da851f1f6d202e1d987a182663d2a377c23b033e20ba361c2bd29090a1e9bb82868bff11442f6452187f23f8c75f85211efd0cee6628b491996331c66487a116ae094c40582590bfe32c41de86c3219a245448b8c6f114a24dc76f9347288249fc58a87d10f9a324c65f8b0b08f6037c36d87371946162c0af815906760b6419846c3877a151c2a488570dde330a2ffc80b198a1e845ab8253199617fc0528fe10ece33246638cc5122624bc3a183af0d861d8c42b86e1078e324a42bc5470a92215c661480b8f422d5c6638ccb198a22c48d98c6e8f4333140398bc504a2331c6658b490e86166c48b8937059e2c522ffcccb198e17fc641917918dd17fe1678cc5199617fc458825916ae12ac06f8cc504a6332c2ff88b114461d0c76f83af250a330c22881cb0bda09140b88d508bff153c1269257217e07ba2b8cc7318f231c4a8a8c7a8ab7076c2ad83c9094a1e844ef8129077e0e94286848d0ae2128c24e88090a1e13e426b84cb00aa0b9433c84190bfe1b9475e8dbf181e330472f8bc5118e059c8bf47a18f42202413184a5093a128c0ed8571091a14342ad880b103e224447b83c9077e143c27c94231162012c5168d791b7e32fc6608eef19622d5c5e281671bfa)))) (q (q (ReplayFast.packedGroup 6 0x454a87845f002a22ec1c783bb077a1a8c7b584ef0486136409489dd00de0b942e088eb0bda070c092802918d231f45dd8a6f18f5049659d8c1b175630646098c1d18123a44370824f268900a60928cf116c232740148cee824b0494561851e824b38fc5a88b3114de2d8a013c9b30095005635a8645015e119c08a845f13ea543c5a38aa91ec20f6412283db081a0b5c15f82bb08d6194c2398015003a1bbc554824502be0e94146816d0fbe1d844f287830a7e12ec25684cb1b7223ac1e785ed065e049416c8b1d043a0a0406282af004e2f3c60c8cb90c9e09241e881bb04ad0abe774849d16590a0666a8ccd19ae32cc38a84e311720e02013c675018a009c679922f1835009e06286750fea009c8ea8715182508765b08b4f16b62ab45ac8b632a2a142c77a416d848a057c13385430e1e13bc12188eb09b217b409489dd278605b40ac81c3043a2d945b08b3b16aa1fc47b6421d8502087463e8cbd0d9e3072140cc791972193c157421d8eca1fc40138c711c7e3042013c67524fe0a5449e8943043a0f4447d89190b3632d465d8bc3283a009a0e1cb5d18ea333c6718ce72c0630520b6d3c302da070c5ae8c9919ca338c6738bcb049e0d8c3fa86e125d1070e8d78b55197a2f0c75e824f250a009a0b6c8b5126e05b464f8c9d1e6e32520b6c8b7123222cc42a8ebd02da127424c81c316622f34a1d8bd0838722dc48c88b310aa50ac0c7859b06c633aa0b6cbc51b7e3ca45ab41158c8a2aa47b083d9048a0f6c20680af05ae0afcb0483bf07921e9450d847321ee150c2778015048613644ee87dc81fb244448b88af10824aac1c240ed867212aa070d47d01d9024e6fb943a80a7024c3aa80528127024c24f84a7266602260408fdf1d99014e24f84691006129c01086ad011200fc04087811af602ec4ca850900a60954266824507361362044c089012703840bb4089812611a423084a3093e1adc35686b51006129c010808906e60ddc43483d70bca03f437f8eed0ef21f9c75e82751926330c6628ccb0a9227f207ec2d10a562862044c469091e1adc35688030d6a129c168816d07ae03f4394837710d20f74066805f04ea099c72e828501120e5c2ac81c281fb016c77b40e18d6e1ab435c809308d2123c23084a3093e129c07089e501fa004c00e801f017601548d18ad681c303847328705003e260402d805700be1bf436d81a309920a042de827f022a161c6b98dcd0b45161e25385fd164e0332140c2d10509038638087050dfa1b6c25380210e46145403c80e10026007400f8281163229349b040e18c46129c16890b501c239142d185ef1136161a2d1d5db120a161e75e8cc3198a324c60790a5199516163af89e50e462be22c1c7f70ead024e28a848f093e2adc00e84a70042160c049804305c9024e27e80930e9a1d54234848f093e2adc00f88032916136456b894b07ba29722c1c3770127127c2479003094e05dc04985818a124d0228bc6ad04cd137633487b682f7233c0bd8ba30a962e9207cd3b3007e525477c80f909b9133e4df87be896b224c67d44b38bba30aa22cc3070e6a00942078d608893430c45792470f95111e75582d688633d6ca8043a3894e1c421a1c28d0ca6243a17ac3191a163612082cadb1f01013e02782f50d9a0c749f38343020a03dc9b082451bc20d3410f84a102fe01cc253895d094a541428d404f8f661b34027801722f50d0e08280f71ac109c62758e58809f1c1c3d587a30d9a09c417a804f0c46268c793404f84e21b343d187ab0f6a111c23782f50862013c1a1899d08b10d0e366831d0f6a111c23782710f461eac17a84310892013c10f8343077e0e8c22cc55b09550e8e17b801f1d3a128c0bb84bf0362594432a42f5863a38ca027c7b5088e11bc366831d27ce1eac3d1848b009e4b1417a8215070e00944b6845b034616f427d83a2809f111c3da842d093a10e421b842108de1b3418e93e70f561e8c21784590992135c28984fb08921f0413083bf05ee00944b68a0d0db63f447c684b315822b34a7784db124220d40278f810786062c42b44b398ee31ec69293bb18e511663da87a315cd111e1df844688931eac3d1827109720d2c3238ef2888f1b3418e842f1c8a0bda219c4b9216910c64d7845314c910be1e58406881f0af414d440986961804144801f0985101e2bd86cd04b220041f08689063247fc17b43fba12654da1c1c483082d0df63d887b308d6135c1094337894e00844ce4307857e51c2165c79f0f5219942d742ad95222a7a002c0050d290a56002862a84af0014435422f800a2072115c00510c108960028870843f1eac3d1826684030b2c582410f93ca311207ec9e518bd03ce22c89cc81c3008405c80b304b200bc070874a813f1b242e4408984ae223c3df408591ce230a005c1f904010016002800b085e17dc04285e10c4a1adc0054005800a3892005c0891c42002c0428e351c5a03cc26b8df4801737040028e25013e002a079d1670b51027e07e8516812710c402c9494800b00140448e2c81231d4c4fc408989920212006c09101262a22002ce21000a22fc45688ef2ab20222002c5830b0a003425a84b3000a169c615400d91e218d4006808993420c1c0428089013e4e6c26b8df8813f002c70684331c95022620484491b7900364788635060e1024042837d001a) (ReplayFast.packedGroup 6 0x541c13782d1193e32ec64583a7036a1f1c48f83d7195a1c3435682db11ce3e6a0dac25300ce06d44eb9609108233cc341c9171fc119a62478cd48ccb12646759295122e210432a807123861aac0528227146604a4a2b4655979e2f443068bc48c9713e45e44647979e2d840388cc68c7f555c64944af877209342a7865b118e1f34ae54075895e01d2092c1252a0118d626d8ac1031614221e6c3cd10020f2c1be8313092e57c44f685a505990f3640083cb23c226e410989ed055a0b321a9c70902b20f34198431b8b6616f413e8352834b0c0478740038df6000a0ccc7df14c60d5418d83ec8207040c4084197833206941224037806e220c75d4143832e050a315c7fb0b8e099a028c0511e2117a628a804b20e900e678a80391e9910062f4840081bb430c45780dc8b8343542e045ab8e8a1d3c05a45299dea31ba28fc723136912ce3428683287102b67888e511e223e1c560845f1f6618ac7db86b5015a3ebc80c803b2c6a232c45f8979185612cc21085d70a523ef2056cac10d6a18ac05685370bc636dc3d9863f0a3e36dc31f853712523ebc7a48f99021616ac17d81a3212916ae54b88170bae1084294c5ab1f71147e0d18528815b3ebc788862b1f6e3e1c043892900a23d2456086b51f7a12cc49f88bf11923e644658839015a038c22f8fb325a247b428e851f08e20fdc27c84fb095518ae2338ac08adb1fcc2b680230aba2d3a312c80705a211dc7ba45cd859e1c422b6c56d074717341d18b4e8b9b0b3c5a7456d8fe601c494a91c30b9a244448b80a5180a22bc42086ab0446089c519812905fe0c24429929d18d915760c99294899b02e402242ed8c9a0bb21ccc919253103fe649832d1dde3d2a03cc0ff10260dbc03c83d707be0f741a28347067e0e6401187110d5a1adc133849f0dbe08f426684a306de0dc41b48a0515ca511428d95ed250e2b5475e88c31a9903fe1ee83450dbe03fc2ae8b1e87330aec1cc856c8bff3d2c7d682ff1f3517f67e28fff1fd1178625584550911176e0e796408ba3117c7c845c98596435424585c085971e5440080210bbe172416b86670aee0b2c30c89bb0006251a165c02105960cf22e4d105046e4354a648e170929170633685c104da008c01082d70cce1e5440085c91356441411b82d7002a0b322e4c02114060cf22e0c02326a509b601185c10cce09b22e0c2d7058620042fc860114360a042ad84ab0e661d7c6d2426d85ae0b0c15d826d100219b42e485cf1336163452b801d003e17441eb83dd0f76449c2e0888e8ba3200416b82c30da61724b04857710ee1eec1ec8e5708be4c9a2e4c66300fd17062b28ad285031e7c14045af8562566a2d3c2bb0e210b860cb82e08b4b1e6c89f886d08e60afc55f410f8dfa043a080c10100a9168e2ff84aa8b3707dc0ff82448b0f00f49e84559821a2132297d38d221114863fd88228a13215c7ab44e390da317221ec2b126111036133838b0e69021617d8085061d0e6e5a4859a872f0c6c9e44257818a095a1c7c5370f52198c3c44381978e2f145de8bc928962f021b6ca69039617f219cc25310590bb61ca82a085a7108cadb42af8586534a140c7a904cd09be12c896884cb087c6e5421d867a25fa0eac5f70a5d00de01d80371d31070e75b93931d4d002e9f4800a82db3f843f9874082d3129c01081691a0e1acc6e44169894e0084358816882bf47841be8312824b0df419e40dd83760a3c13240d582ce093c03880d4815f3c2c7c082ab1ef5020e3f8808312a2192c39d89670fa24ed2041c7f1127a259434d40339832304459d8c170053094cb0240158d6a19140578f6105ae11ac15d82bf002a435401480830cde178c233845f06660cac09284ab099600cc4ee8393153100ce322866f0bc60ccc2f6910107fa04a453985d113ea2d1c86a80af02b600cc28d95a301ba0bb2019d0d5100a27943af8fd70c4614f4387815f00663eda0afcf8d15e22ecc16e817b194a01c40c6885110aa23e448a84e528263362019cfe31d7e3f3c78d803308521482092c0af002a1ad404186450cde178c2888da4810700a4057801521aa1ad416b82bf0576191413788010f2a04940af842d0106119c384843c81071ad41378645015e0b5c15d82bf002a43544008795024a020c0af4029815e005486a86b505ae0afc15d864504de00a44008795024a057c0b680838bc6020a0b6c6b504de191405782d705760afc86a88010f2a04940af842d220a08d4123960908d6194c5208467091610f429b81a309ae356448d8b2a82bf4d4c33682d304ce14dc3b8899b14063bf428d41258d6a177c1b6843708be262a014c0af002a435435a82d7057611ac3228f61168e19bca8785e308ce117c53980290da2097cabe8a3d1b4a12ac2f693e910da091415081d5022b30246348b51193a328471f8c988053005408a83e1100a00a208ac6b5015e0b5c15d864513ea0054233845f0cde178c5a38233046a045401489e50952150c51e8c98822b02bc00a90d508d6119c5398f8d0ca6045460e8c051812305c1da9284822b1ad405782d70576191433785e3168e005401484a9147a31a45a88c9d1c7e3282014c6b5015e0b5c15d8645002a11ac2338a730cde178c5a390d51b4a146c9ff8d59147a3bec7d640158d6a02bc16b82bf057619147b08aa9081a119c1ec83db048a)) (q (ReplayFast.packedGroup 6 0x283c00888e318e20fa4225848f0c66587c63c40e5844e030c0628c6718e217b41fe84e50e2a145405840d5849a1fcc2cb8911120652bc25889171082244c497891510aa06f43b2852d2386059c06a86ab00e202a4060818d07d2078492a40cf98ee151c22e80cf049a1fcc2cb891710820e8c07180ef09f613fcad940cf81ca31c406280cf169e0b3c63340e5849a1fcc248848f09162d3c63c8c6f0186319c2f683fd09fa02c43a1842b272e54bc072878f23111cee04a8f6a8e0301cc119823b07e2445a37fc0731fb1133e01084ce8df72fb45d7854f17e11bbe3ef853c840b2a0c73741f580aa080c10281f511d11b3e9408ea329e91b2e11082cc8d9302f411189750599162e2c58f8e8d8f1b3472741bf834a04dc18081be8d6711f423746af8582223c4f9432186420c8c26c40038ff6000a34cc49f1cf9036e11880da88131f64204463d813218f22fdc6451061172e3ef85ca85170aec14545c381f6437201ccaeb00710c6e2e1831a8a431bf429043838bf60e0a207c099081d10be1be842e8d2f08cc54d469581f6271a1f7c23d07dd0f3611e83cc8967129c259443d886e10f222bcb2508ad151621a85448d1b1b4c63245938cce218a2b9c6b70b25082e2b9820a8cfb10e479646699dc614fa332cc21048917363f28992800b1a5c00245cb8fb219f22cac7fb164514ae0b98c3e8a531a347a844f1846227fa252c2fb14790ffe07d8fde87df08cc3f643cd84661d421ccc3cf25423092174c2e906a108665ff821900950d364c0834b08190b6e1ed83cb2a7611dc39a82f70d5216dca2c428f86020c347a3427f869a091210cc5130d6a143c10c421d9eb23eac17f8a60843301cc16b84ab08be005427f87c4813f1b1c04f42119c9e0cc2106c89d158107ae1eb81a59e22069479041b58f5e07f2079c0b1036a397c28784a3091a13e42b880b707fe03cc32d81eb015601c46088699182507ae5ac951516b502de05b8bd2836b143c0da8b3117a62eac5dd824b094612345e78821178d06d60da8183010202c4251848d0c5214a427c8571016e03cc306865b1e82543c20b8a54836b060c04080cd08d6128c24687e309f214a42b88419141202dc32d80f396c2334c06ec0d519b502de5b28cd701aa337a058c0b718f602c4675855b19e6143c25184a5091a2f446778b6319aa093c552865b140102de058849d19d502c663d80b10b2202dc79e8cf31836037467784a716c600ae10c9257044600ac48940dd816e33cc0588c1b095e31ea05bcc7b01ba164405b8cef0162306c12680f30a8e2b3c8c98cd52c0a194c34441978156461c8b8929681e7037405b8cef0162306c0118b63231602ac1d283b3101a327c4708bd1154a1c2410e40dd900215dc0588c1b197631ec05b8cef0b2228fc06e8acf0eea46340118b63238e322c0cb8cd52332114434780df091208ccb27853d103603cc278848b18f602c460d8b630156164405b8499147e33248e181b506de2f420dac80107c228744cf851b09a20fbc48f4197816e33bc0588c1b18f60426055964681bb02c460d8c7b075a02dc677918b0b9a2d8a06dcc490dee2c3a05bc4a716c602c460d8c7b015609342c8848f19aa4a5c4208917016e2b3c2ca40b7894e2d8c0588c1b18f602ac2478cd5252e20ec062866b0ffa1dd42b287bd074a1a2465d80dd03d502c663d80b119de129c084880716c60b4423b8c8b19760a3c05b80a52bca19a205bc0b119de0424b048e01074a201c23b8cbb04b20b446458579094e2d8c1298cf3016e0b6c10640b78ece31ec0dc81cb23ae33941cc88b6816306d467996090796036c05b80b11029036e0da8cf3079615f40af960910021fe4349825918f628fc16b8197038e0724108881504422b7c336837d0f76036c4cd4221857e0a843b9826684230b5c2be815f147e02e40fa89bf079a0b0c13f8267133619b43839500832f28fc108820f017202cc4e0812906b628fc122819713222f443818cdc836b096463d865b036a322c1678b6304a608842e593f718f6072429545cb84a631ec32d8a3f014a02e405989bd1042335406f878b048a14ae65d81cb075e4a146724221836a322c1678b6304a61fe463d8bd10442029441091c319aa122c6644221836a322c1678b6304a631ec32d86930b2208844639397232219d41d28cd509161994664422196c6094c63d865b04b2151c2a48ce5039608342659605164e114466a41b598f6196c8bc89631976250c0e483bd123206d45b1807311d22f442a38251219906d633b85cb2c3e02942a38e8a8213129c5b1849f036a04220f5c2d11915064e48a891310aa42f40c7822103d504261ad8bd10d2a2f442538aa5010233241ad8b63049e31ec35784a319d6064c084859519e6151c168866b079616e40b2852b17c11abe5e88cc9094e2d8c63d8c1b01562a942518ceb021203ac679883f107a1c2442a90bd0f86327a34ac695094e2a946648b63049e201c2518ceb032604242ca8cf3159e1a6e33588228d2b129c5528cc916c6128c675810919e61a16335843085b7129c5b184a319d606d45e8857904b231ec02a82db20fe127c168876901022a9435042db82ae2f442518ceb094e09641e581f719e620bc3f982db05a205dc4098a69093e2c0a16dc4a716c60d6c24f855d199106d651f817104aa05342bc8c7b100e) (q (ReplayFast.packedGroup 6 0x3d61bc80b101ea1b6c1b7835b00e61cfc0ca894f05b2228c1ce8b53246a13fc5ad439d81ea1b6c1ad837901620dbc287873f12ae24641ce943b19510e76287837901620d6c38b9493074e253c451835b032a0b6491a84ff19b106560ca849f07ae0de41ce43a786f202c407a86db06b61cfa1ced5ad15d906561ba836f06f20d6c0398c9f16a2323c38b94930a1e326a090c49f09fe0dbc168848f131103d627f83c1032a097c1eb8375100e0dbc1bc84a318d2230c07a9147180a0b440d0835b074e04841ce83ea8243230c354858d02420fae058900718ed0f060d0819507ae0dbc1bc82d1100e097c70f83a189fe0e9a0cac4a306ea006c16883d706de0de412f807303421b7c05d870d00e61b7c05d80a50742230c0ca8c9e8037127c03991a500350e7640388c312fe03d200dc36f093e0f5c1ba837904be01cc0a884ff0782143c0d08017100e0d6c7f982d1014a02c40ca8807074e02e400d419599362d443408c7e8037004c46184d307d62bd41ce91070fc2372c0ca8229083a006c5788fc287d7230c36d80b1002623fc247841901aa2e5c52c93bb2b5a006c66043c182a201121d3c76915ea27aa1afc35f1da23b4a1afc4250852404a1a1c3dd11cd0ce60628675067108e6230848883d707ac78942299df6297c2b041e983d2010c02983d705a2127c1e586b704b2200c11488690de6135c26987ff271a5662114c4a7010207f40bb41e980860964168805303d2087611c84d50ef507a6021850d0d6a014c24f950315be049663b8bbb18d231f42b68c6e821f096413781f521f103d625987e681bb07d488c404381ba33a40118b61021e33c4021802b18f1010e0118b61043a0374674810f19e21fcc0928bcf0aba331c02180b109f603d466d4125824a0dd40f4421d86b608745e781e98a2607a210ec023024a30641e3821d02b231e402180b1021e33c406e8ce916c20d84655847b19720ebc7a5818b012508760928c19014a52820f4c02316c203746748cc7021e33c43f99295122222bc48a88fb024a306416b953b0fb61f641e38c7909fe278c66d8ce303d232ac38c91b107fa334c06f848908c252820f4c47b226232e416c83af2155049663c8c19008602c406e8ce9021e33c43f9802316c2327412c812506b60d8c1af8bcf19560534823806701264a54052891310a6203c4978d7119c615244e54125821e33c464e804301621b8406e8ce90fe6008c5b08253024a2f3c2ae8cc7277613ec66d4125808602c40878cf1193a1b840118b6101ba33a412984ff2776336a021c0230086088c09240438046010c092d3c30916043c678802316c203746748253024a03be07788410d05049601185150c8d010e0878c7900462d8406e8ce919e200ac60c81250af2089c06180c51912334c34780430a92338c8c9845123a2122c2d18cb9164e1d841fe84ad0976336c8ce84e111721b22021c02316c2031466980c319121a3c05e810f18f203746748cf10056306409285790fe6094c2cb8911115e09640218ce30396464c22891d1048a122c2d18cb9164e1d84279919d0d91010e06e8ce9021e33c43f9802316c2094c2cb8913125e244448188af018a334c0618c89005630642bc83eb0eca4a148cd91650f3210fc25686db0bda010c7458cb9068646ba021c5790166010c26c402b8a9e00aa092ccf1076a3dba087c023024a14440878c9d0dfa15dc43b8cb918f20e9c0f482290796191c0408eb883d3049437e857710ee32e460c81bb021e327463c83a700462d8428885152b1e191c5ea4125824a2f3c2898125179e037424c8ce900462d8494a8911115e15dc4708c9d03d2053412a83c119725824232836f18f2338c65583a7248907a60928bcf004603740588ce9198e238464e857716c2126494a89171082244c85e862904a6306412f821d18f2193c70c858301264a5c67180bd0446019c6698451098207a48c99327025237fc2648a2c843b0ecc63c4125824a1c2430d857700460f246d294fe824b0fac01181830c36049406e8ce92b1e183a092c57705ae096440081472c120f2c1bd825d043a47fc4dc812521a61cd4383877313361d6486d461b81ba33a424c8cc700462d842ae91c32cda193a06ec02316c212742468cc719a6143c5e784f901b903ce24e80f28c1f144427d80b12b8638da2e4c71d0db116ee009801d04f626d22bac6750ff24932259c2f109663e3a296c69524c51396326860e896314ac95c41119ee2493c7b98110892320147eb444b84623b52220c47301d10fa62cd82e4859f15dc33391e0851f186c844410f8b760f241bb85770ce20b2c087421f84de07d4745421d8aee1ccc34441918af209ba0c6c0ab134905ae530828f0439039695c834d0a55038e72b843281ab2cec6038c13181e302c2ba8c10819f1ccc2e44075856606444d5821e80d70d8c05840118abe15dc63a8c0518ee31f43f98765131a301463e8011074631dc03592691d4101ae2a38c77049a1fcc2cb8911120652bc48b893711ca00441d180cf18e6282c05480a7093e122c63c8c71267649fc220865700e900461d180cf18e61d9463b87f3037a0934505854718de165c2968915122210fc47d8903295e12c406a8bbb01ca499405480a718de31dc2cb8917108210fc48a88fb01ca03bc035926501c60044238816b09560b4463340119416) (ReplayFast.packedGroup 6 0x3e6200cc02300323e9c35885df007619bca8486a50b5d00ee00c8fa701223eac01d8785004200647d38f9d0bba199c2358f0f2aee231449280730e621f8a039c5df01e61b9c37486bb20ee0b742e7403b80321ac47d340199f3a11ac2eb80f3007619b433387851f323c3c0ee87ad0f661e947d5873718ae55dc7a388c5118259b4492876b0dd21b9c17d86bb0d7a3e8c08d81e70b9e0064010807302b9079e303881b097208d443e8f7683bb3c3c079803b0aee3e9433686671f323e6c0f381f306fa301415281dc83e708c43038fab065641dc62892e2807707cc01d8fab0baa119c22f846b05463e747d28fa11e1e3e149ce863b117e232c98182de83e71ad45a3803b1f5617540798f990e6e181c7a3832f02d6211c4f2846708be11ac7ce8fa51f423c3c62b83e703c61e447d18a971f36041c0f984fd09890b7e2658fa2854703cc00a41dd802a3e1201dc5e30d6a03cc7cc846708be11ac7ce8fa51f423c3c2eb803b03ba10841fc9381117e23247c288cb106658d47d184d11e8e10b47cf803508723ad20eec2a300461ad425584711f3a11ac787803b0bae117c7d085e30d6a4e047c281dd23d90a8e7ce846b1e1e00ec2eb845f1f42119c7d280230bc61ad40798f99093a12349c08f85168e543c16f83f9117e2324465883325a258d428e8fa309a23d1c1518f9f006a3ad4287808085bf181c2148235275e3ad214bc4690d4506bea1b81af250d0a1e14b8f6a84b71bdc5a341f18e6e02c2068cc770cb633b2051c0d1014507ae19781f1153a28d207bc51d29f225ec2a58c1c81a71834058409b93063e0202ac02301ee03cc02a80d303d61ab4010825b08fa0a1c4e0809b1ebd0a1e0a680f702b2034c21683c100aa03cc0f586b904ce096c23e88fd07ba273a12dc05501ee03cc5dc41eb885a12ac0a4c47d177103de02a814902ae008406980f705ae270421684ab090611f45dc8015059a3e2453340f780aa05240ab8021220205dcaba881314ce27040ce8f8881a7143407b842d101207d42ce8e8b05be4fa42cd90d501e6096c12281cb00460534ad6835903d6139456f80d3142a0a1a1acc42d09f20e0a0f5c42d1012096c0ed826709d6123432f40d38b3643540fa8e8b101205343ef87e103d60d6406942df885a16740ed881b0996437c59381cb08fa224207bc1f51012440402e8485085a4e2c87f90030a06060420c8a4505be16f489f80f70b3a090440481db029a3a2c83c90df07ae06641e38b270946235c4d6845f130d0976038825c819f19ac25080ce869f0254713895307be099a19fc33f07ba0f7c58d42dd8bea17cc50d950e810f021c40c8290856b37ecabe85c2847f461c92590d6846b3e9c2118f9e81e321647dd409fa4c2027c53c402d8eba00b4abe851118b20b448b78dfb21aa03c40488333061e18fc63482350c422f840b282bf088908d6abe875d18b22014288916f005a0b4404880f106660c3c634863f184e0b2c3dc877717c24cc40b2402d900a1d741f0823501e2024411f84a92b321c8c2fc90b5003e0ad4199802c856b1d741a7423f8eba3164abe851122de43f40bb82d683ab114c24440f189aa1d7435b90d518b203c430e84ab07421d2435b90d518b2187404885df2afa09ac4028dfb0252075402a846e83ab12ac13a846108a2075415a832b129a2b7cad98c251d7d075613a90770616253456f8c2481e320141f08237046a37ec62c90d5012255f413586b7025208c421b81d5278603c44bb85e100ca125424484a913ce2a2c228823f056b18fc75f86fb056a05ec16e87f904b911163a48805086e12ac88c84691c8a2a7c8c98ad68863084c42e4425849e482a153c2a71e95107606286752176467a1c7c5871e990c5e8f084c684230da410842c589fe1312140c71706c23cd212ec25327be13dc51941eb862e0fb204bc1f50dfe025a0d0cff710ca3092079c1a10ab6068428780f30a1a0682079c023058a0684131837b0d6a008c01083d701e615bc087846b20f24854109907f038e3fbc2398b4705ae37444f440f38342008c07941a184ba068435a838f0046008416b85fb07be0f741eb82c105860b1423584ab11ce117c24a87c51622180c396834506de0dc42c98281048a02045a38a7d050e1a84432863f1162376c1d984291cbe07aa143c0811dd1068601186b507ae0f741ef82d7058a0084233845f04ba12ac2f680df1cf21a3c32281a1048a21b42d284e5050e0f04275874d168e0dbc72c41a180461ad41eb83df05ae00840d093e91aa213b4a87837114560a1a1f5cb3b16be153c5b240ef99ea345c5eb8b6d1a3a030c12880ee85030a0453b43c18e9a570428d43b786ee07a21d3c05917dd0e3e358862f004600841c783a7088a385c7ae84750eee212422384aa874f0974314438f84ba5322189c37d092d0a1e336838f050e0c4c43b86ca87431a3c388423f9d1e129411f89d0873b0edc3d043798c3e1dfc55840038006531ca64871f14360b2a001c66700420b5c3fd80030b8e1d7a001c79f00050486b04812101ea0f741b882d70796076c2be84ab08d6117c333927d1291065687b8bb882431bf421840f58dfa1a1205dc1ad003703d4090801b093e0b441eb880706de0de412f8073234a06841d086070d6a3f44168825f00e6060c56f8be101161b7c21480bb091e133c023c0470785))))) (q (q (q (ReplayFast.packedGroup 6 0x145401880bb1d9a0e9412f82d10d6a25fc07a816f00e6083456680b10e6e04da039c0310176582447084a30d6a25fc602807309fe31b40588c7518ee31a42028c7280e71ff434d40318d6a391c01882d10d6a25fc03983d907ae0f2c2518175036a146c24986b50ffa208c25386ad00961a340bb84d90f4e038a0dac7fd0b0a3a7a0bac2d100e60f5c1e583d90d6a25fc3fe84a71eea1ebc0bb84fb010101ce35a89e680631ad401883c91e5d00c601886b50bca0b444bf87fd094e008426a90a1265209d43b983ed07b20f5c1e58c51094605dc0da849f00e503d62bb86b5094e127c07a82750d6e123c1ff817502ee400c75e800f05a23d6c73141758d6a03d41eb827481eb129c24f81750f0203d49cf417582ea1c2407a82d1093e1ad4253829f16120c5c3bb8053094605dc01080cd1c8a0a0c85a93610b6601ca14fc7a3094e05d407a82d10ffa05dc066843282eb05d407a84a70a5905d6383817483e702ec1bd417587ae1adc24780f505a2127c0ba9003094e03340d7c28302f33af400741758e121adc02987fd0d6a26e43318b090eee123c07a849f094e008430280cd1c8a10649b080bb035e0dea07ac2d1093e03d42178091091e58241a980bb054a0dec00786dd1d7905a61af9011201a109c767410f802e007c7228179099d01e6aa781f308b5003e2518c6f00f2003c1ad8ecd0d5a201c14f81730012247c0cc82670e561c9c0778ccb09ae135426e4079801e0d6c34980790faa07a416b407980f203be0118b57181e33140158c6e80f3003c1ad8023199601e46df87230d6e541203cce5f18de303c1ad86b508f60f243848cb104ea1adc1d6807908d226a203cc80706b61ad41e4870913b20b440b48d831a7e331462389fb11a5003e0ba800f01760a7a007c0ef02ea096401182c5001e07241de921508d2043a007c6b505ae146c16888070c2e096416f86ad00f2139c57b938711ce485400784851ded01e60bf872d0c2e09649f68b030e4a27b4109807910950b7e1eb82d6858b0b1468b42d7900e185c312851a81df05d401180f50a2a0b7c16895b301dd05d60ba851502ea008c16f8b6d05ae301216fc37100a602b4391880705bd0b5e0ba83710e46014c403802305ae56cc05682df85a21ab43118eb315b20e542f742d782ea0dc401180810e46014c74d82d10d6e02aca8280ee82eb33140ba8c0e85a726dc9f0417580462d5c0ba82c5015609341698bf72876245c42091e305a22f92169c0b127c2245c42091e305a2320a162c02316da2f5c68d95b30fee126a0bac0230176097c76682d102ea31bc12f81730176002405683f1123d05d60b9871302ea1da214fc173007e1f1a13cc6b5091a12520cfc0f30046005407986b521aa0b5c02186531cf204e435088650cba02b441a8e5482732d3c638802918ed03ee28889ee8197196c80b400d81f600349314089819612aa028c2bb0e520d3a01fc49f006209540a684a700a20724429803f0c610146018814d094e01f402885790faa4d8479c405180621454004805100621f5476482d10a5501462bc8089033e129c03e8781001200c412a814d0faa014476e83ff03920162028c48f006205347a4825503061f540ec84a700421ad434987eb295211bc02881c911fa25b422d862d0b7a16d42e2843d05ee3f447dd8661126a0b14873930b201e04e20d8c16b03464b820cfc00900621f542518067094e2d9c67f8ecd0796123c6818df319f90226289803080b3401401d4031893e0b7a004c0090606022435b82df0d6a129c0cf81b1159a0b4424780308013002404486b504f204dc35a808905be06ac13c94ef0a12016418687370d6a002435b86910d2622a462b88c5118224943b586110dd509e616f81b1094e09e44d98631091e1b0a13cc30305a21a5a018c86d06d6287a004c08904f200242f480310606129c3c0925b0012388c0d14009894e01f43c083030db6022435b82df09461ad4004829f05a2201c3ea83c90776219c80a94ed2a160574aec89b3106e2a1c29d846e853f0c0c00484a70f023922004c4a70f020c0c16f82d104be00240b7829f077e4b82004c00900b2022435b82df0d6a3ac480a848f0a8909e60d582de8063022401886b705fa0b4a004c2df02e600c4254830304f20ba400482d104be05ba004c03105be3aa41818279063a0f1419a80890d6e1ad43498acd013624841be9009001109e635a86b700620b7c8d587d91d520f1419a830301121a4c1ac8acd0136248413c8899124e0df47e892fe86fb1adc35a803105be0f14044901486b3097c192c38708b10c0e76682de8063015c6bd84a70062015c15d8781264500c602c86b70d6a015c16f84a70d262b3456f94ef0d5a1ae403e88d900620b448d488130962179c490834d063a108c09b87370b59016604480ad0d6e01645178faf00b21adc35a8fb9058e1c4c53d869314250bf616f848f0b01016625387810d6a2b04163925b00b2123c35c8a4485a71ad456686b50d2653bc49082d301350b7e253808083d707ac19942dd864a025a044c4a701110a9625380bb0101086e086821b229d08d61288253166d08c64be82310fde128c6c642318946363a0f9c48f0c51079e052926483bb053429740c7818e4174214905482bb10d413384eb074d046e2358a5480e7236c555851a807717fc17e8f490606) (ReplayFast.packedGroup 6 0x1ad40518019090a120ca8793e9091a0a8c04f845f08ce11ac31080f3059a13fc0638b1106aa046417980cf03420c2a067c3db0281031e10c86b50c42356c2df8ec081470064151845f08ce028c04095d70f89028e04f8019091a086435a846708d618840798279011a032452a80c714860c340f18c3505ee30a460f84791865027e00c848d0432117c35a846708d603cc0ee851b013e09e4388409f8d6a119c00c80f309ce105426c853b038e0054051407f8bc616ac04f4019819e006403f87b301cd01fe23580f3002a0454056807f0d6a31e43298138822b1ad403f85d90a26117c233801905e6126c08a8119019e03cc16d8d25019e0e9435a86530162010c014803306c60d4c5e686a717950506161834c822b01fc22f84670d6a176400c84d909f624aa03fc50b019e1ad403f85c30dc901fe00c80cf08d601fc2ad83cf0716050408a407f81e60b6c08c807e82831ad42e180190d6a117c067855b168e4f9c2ce85432a1e16840a082191d7a02c46078cc319961b842a68fe6819f03cc86a8019019e069435a8b4701e6176400a852f086e27944348e04819f1ad40fb80cf0bb107de07990d4834b1ad429b85e328b2068ca5640e78d6a126ca56407f8b3a168435a81db168e1ffa00cc07f0032039c08acc930d6a126c27c86b511d9039e03f855b01e6006403f811502d641dc35a846b09f2126c28781110c42543c20b8ebd008625f400a8dbf02d641dc0888129034a3adc05683951a362f5c689955301ce4baa08ac6b501e6135c01d87b3093614d203fc5f300331ad4388850b08ce006412d807f0d6a144429784fb0a2603cc329811502d6136425680291449045616082bb08ce117c265866908d60f6408a81f71f12223c249411583021ad4079960b0229096e35a826c80ff1ad4288825b00fe29e200cc0190d6a144453c9095019d006621c86b501e610dc021865308d6127409c8015015a00a4778801906023fac7ea88351f0500a664a84270052326a2fac6b5168d17ce35a85d88bdf03cc11b91048bcf1834a5945e1835645ba2edc5492321088e4b5822324c903be0778cca8af71ad4079849503aa178c4e8437d813a15ea16ac37d1a7a36046b482d51a2d16b635a86f10f3e16b42d944a79faa0c347a6429b84ba2faa13cc68f01be09e2110c22105350bce6c385da85e30bc4179801f264907561f884a703a908ae1ea80c3045517767c282a91e1d044e0898eac875b122c1d643099ea63edc1848fc28b5f26e42d7438f8f0e296a087ca71071d038e27c80e88043008407140238046043a13cc02304f104e6011813881bb008c06e408980460222221c021088508d601182348bab008c31f437980460de21f5c02307d5000e01180028243008c090420580420812088c0230221035601180d48ba3008455d45cf804218aa0a1c0210285171e0118aa6816f008c05b45c3804625ba170c02105c116fe01195568b67008c2e842cb80460b2a076c02301d9168e01185a282f7008c0bd44478046111a07cc02301f1045601181148067008c0194495804612522d7c0210c0916b601087888b4b0084305459380463d922c7c02310bd161e0108a748b0b008c44645838042164a2c0c021145115ee0118a888adf00847ca45618042314203ec02300f9157601089328a8b008c30f453d80423c9229dc0211fdd14be0118da488db008c236452d8042270a19ec023067914ae0118f8c8a07008c55640d98042036227bc021151513ce0118e4489db008c72f44e180423bca26ec02115fd033601180cc89a3008455e44cf80462962263c02114051316010898e8983008cad944b380422712258c021137d12ae01089ba894f00844d744a5804650aa250c0231df1126e01193c2800f008400344938042269a0b8c02102e111d6010899688e700844ca445b8042264222bc02316fd11160118b8c887b008c5c0443580462df2218c023170910be0118b34805f0084017442780462d4220cc023167510460118b78880f008c5ba440580462da2201c02316d50fc601085ce87cf008c59e43c580462dea1e0c023171d0eb60118b9a874f008c5ab439580462db21c1c02317250df60118b9486d7008c5c1435f80462e2a1acc02316bd0d4e0118b30862f008c5b9430380462dc217bc023167d0ba60118b6485bf008c5a042d780462d2a167c023174d0b260118b44858b008c5a142a580462e1a14fc02316b900860118020853b0eec3c141b5a662192454f418181ee339c4bd8ce082eb44e48018411030105be35a853708be14f2071c6870d16272206dc43f23f9020635a871080e710dc027c02d2b5900c601886fd00621c24039804f0f2a0b4401880f50d6a135c06d86f909a6131c2c78431053a2b7c692404f85a200c4039804f0102038c295804a81c70b44018804f00e602042df83bf0f460f64b0487fd0d6a05dc38980e309721c1c22b408187b20b4403996090ffa1ebc0bb80310dfa0f243da80732c1203d40258439035600246028ec9125101ce01882d100e60f5c1ee87090d6a03d456f80810ffa05bc16784c682df44fc14e88e7220d020633f830705920bd488340738062134c01880bb00e605bc0f983d707ba129c07a849f010256cc0ba8c0509ae3a5a0bac70701ea129c01086b50af6101c5848403133505be37e803080e71c24018c6b70062)) (q (ReplayFast.packedGroup 6 0x400c06a800f0d6e06948b78ebc82071b8437140d58062069405b81f30946006c35a8d59058e049205bc10306ee0b44247837101760d6c01884a30d260edc07784fd200203541c08b970a4602da081c6b703d2040c1018031094609fa0f4c6932a7a14540f4420385fa28540bb405b80b60fa20d7cf190b262554621403f89ae39ca011c4c1060a3ae200dc023093e56ac9cf8023093e45bc00d803e82732ad410840238d6e008a07ac4c306d21cd2029c38f0599008e24f81af07ba0b440d7820300a6128c28d80f50d6a11a401181f304f204e42738321069e35b414b829f81162f842148ae127b10a5e0588c7d0fde362a13cc0530406128c0d7802303e611a4080827906463af46b6427f9d7a03ba13cc6b503e6502416888070a36136427484bd066e0f5c5868331067e14f2011c20300a6128c28d82d1091e008c23481af001e3af41b4810100a603d427386dd09b2372c9b0821f0d31080e05d81af80a6127c25181770d7206bc07a82d12a76380423b8259142a080c1b694a7208e146a0d7c2d1019a1adc24f848f02ee400c0d7427195fa13ac498423f88c20a5a115c74725c1089e21c8eb6835310e40d4420180ae0b849a1417f91b605fc396820107161b544ea8d011ee9080646d817f0e5a099c10093d70712529a0f3c23f087e079c2374161a696504c3e88a94814f18343fa80a7128a2564aa140a7908a216c355822724b9021e2a790d7122624bc85e8911115e24743f983d12bf24a7c0dd81ef0ece3df405387990d7e0584115822f0182021a136c6fd0ff61edc25585948007144433880f30d6a000a111c0ab0ff2088a134c7f70d9d053e3eb814e84b71ad484a40b58d6a02d2124c14d222905d6031817483ef0c4c4dc41e38fca10220d3c14d034d067e0cf950083b7067c2dc41d1833e510a0e3c6b528b106de0c18378834b02ec76641a18d6a543a0cfc1db005506668b785848327151c1cc417b9cb605aa0b7c2490325056e17d8e8e82ab09c4133414f8fc206620a5cef11d6d0126134804882731f7c2e640e9829a161a06cc23d0b01027e35c85168037053400d4081893a00ae0a7802b0d6a03a4310402b827203a406c802b0d6a053c10c85d9010213f427f809f17663fdc25b817b00e23b0204fc45f08ce12ec0d081d302de105427b84d881031ad40a785d904320a8c235845f08ce067c06c802b15de027c04084eb09ce120c20a814b09b20f6c542414b8056139c27580e90d6a543c5a380d902b6052c27b83d90a5a13740e8815481031ad40a785d904f202020d0c6ef1cc1067e01584fb005613f409c8c05031a1ad463c80e90ca631dc1cd8917126e1d0c34e418d849a092c20341558c820f6c133409f82fa08ec8ca809f09ee01120a7c4fb005504e62358b3301b103a607980d90792441411b86b50596169447088010cda15dc01580e90896125c19e849508261762074c70901b300ac35a801901ce20042d984130906160a015c1b70056039a03fc711085a03a2015c0f30056036403f848b005603cc06c807f0a221ad429783bb036e543c047818c81b30f1ca58407f88ce00ac0e381a500fe0404279923a80ff086401581c7036e03cc03f814b02b6054c28d8805022a279406c919d17de067c00e80810776110208ac6b50c41036635a80f30ebe176438f80d90af501fe01581b7034a4d540d0402b836e1ad407985e30e0a135c9c0802b0432146c235814f00fe1762015c4390bc61ad40db94592a1e4e0426b84d3038e03cc388802b022a0f1c12c93112946055438684f106521f6405982cd13e616ec7274115836e06940c0402b8d6a06dc28985e32702134c38281a50ca6010c058848b03c604e41d283bb078e140c019802b022a33b20f1c6b50086194c245846b15de04e20eec3fb2c4d071e0db85f4829f053c0224155817205520dbc1b70916071c3d281b703ba078c28d84870b9d078e07981b703ba086422141dd836e1ad41d081c70f4a1eb43d9866d0cce15dc35a84950ade00743888fa901d1071e0db81c70bde19b433380f30aee1ad42d68561128e125c2fb86190929071e07981c70f2a146a0e3c48b036f006435a80f3038d069635a80f30e2206940db8019038f0f2416585c0836f11442458a4b0f890696073855f0d6a1c440d283bb07b606dc9c094590cde02d4321956f0aba08f41668409099613240d041b7836e122c0d283c70776178c2ef8511031b0a8c23586b501e6194c5968503006602c40c680ac836f1ad438881b7054603a20dbc6b50b461c420d2c55f01e60694abf92a108f63c0a0d2c55f0d6a543c07981c70432531c5a381a50a3652f40db41c78abe1ad40e385110a5d071e264816e836f12cc0a9891f073d06962af80f3100a0f8411984b310d227941cf84cb0a810686079832f01cd045635a877d0ca627c4670402b8a8a1ad43be8597122642f408a8653005606841679605075a146a0d0d285053d00ae8c58e19005636a208ac5450d6a194c63c8c77022a587c3e6916318f9045618b92850821039e00c848b0029028e0378397018e0e4413f409f8476465422d407f84be445c0db919508e5005635a807f01e60064040809f002a39e204fc019013e020407d8278813f028c00c848d013e03ba051c2190d6a188475e82a30d6a028c074871081471ad40518710818f0f6c20640a389d6) (q (ReplayFast.packedGroup 6 0x210403c81830052077494b80bf000201dc41488cb26363c542308fcc80f7109c00e805f1936067c36d807b0006327c0d7952e80f7007402f819f0db6326c21382530006327c283966d2776325a03cc01d00be000c64f8c9b00f6027c17b824d00f2107a04fc029003a017c0018c9f0c1a00ac0cf857d02be0534048821313722b8440082ac80f7326c00e805f0006327c306825302c201e61ad879480c303143fc81e680530184245802880c301842a3801d193600ac02f800304ea1b6c03c81af087a1b6c64f952f193501e60018c9f0c1a1a7449e894312a2246439f941306b6091c882405f80be3282030c05f003a01840018ca080c301e464d8061035e4e5a03ccc9b00c2587c33a8e2a80c3326c00e805f088a000c64f85e7087a4df433a848b06d5017e030878500be109a030c48b0cb600a202fc05f0af2018432d805f19361fe400e802b00f2084c094814d1fca326c14d8d4c80f301840b98471193600ac052846100c6152464c40638cb61fe412988c7272e41c4932880d20be19cc05f88cd0b5101860b9805f0056114403080b304b2001a030c56708dd017e6048c9b2366328200ecc9b074a00740ec8043095e017c22283cf2316151c2a58d5f23261a8c6ab843f032d017e64d8043003a09341ed802b00be018403184510176208c2b29327193e1b6ca09891512a2122c21e88bd097610c2031c061193600741d28043231600ac2908c9f0eea0f6c2a387b70db6017ca97848b035d018602f83bf1936010c3fc801d074a01841ed83d907ae0e9422b82a503761dbc4e9898d122210fc45791d7235e0f1414685ed1cf22524245817f233901868c5854b1931017e00e805f0156109a02fc4271936017c48b8841252e325202fcc9b2a6e010a00ec3d907ae01e403d80e5077a006c06f801d0396159c228848b234e09142f6952b12e6047c0b8831b00c1007600d807b013e326c1eb80e52c12017c1d283bd01aa01e400e854903822eb448888af12064a748d7919b05b20a3421f8e79129217b430180630ad1001e8e887e10ace072c8d384512392073c003407b80f60f5c6049609194101ee03d8079074a326c3c2865b250a109c8c8854701b230c48c983ce81b3326c1d28427232201ec32d928500f20f64075801b1932037c2a381cb29524094122400781b2001c24440eb877a324403d842700f2122c3b383a5193600ac2ea916f2826245c07e8841051a03ac05284da80f7326c129842680f30f5c1d28c9b00f2027c1b582f70ff219d4b0483bd088a115c9a383d10ece250c49c8225123222bc3879413042e094494e842f06760b64898871b086901e603c807b181102ee37e882280f73254021807b014a326c015856708de10fc2ba407b80860f5cb048c9b04a6208465040799936094c1eb83a5067a3024b04807901aa02ec00e805f0ece070406287f325321524942891124ca0aa49354079993601e46ab85db1aa501e633a807b128601e49a38d5e80f7326c3fc807a80f319d464d87f9116e250c9a3927f1a9646bc1548078867b0e941de83bf01ca30c45478c36867710bc27f8430866f00dc5898921159a1004a7743239cf2006a190c277009a256a18bc67713090c4e7aa830d1fd5041e083914e85e70d8c84c40b784b20f2c232845d03b61dcc230848b2a3d019603284b080f30bcc02f405b8cb601e432d80b70c4e016a17ed18b18390bce2228d632c8e355a178cccb0cb6010a170c46f05b711440b940db81b62142069c0d3008501fe6588c0f0752324a004c00900fd0b4600485f08113002404440438012010a167c00918f10b2e0048654856f00242e1428580121402141c009073503b600480ec84ff00242d142798012111a019c009006509c6004833a84cb00242b842118012163a0ccc0090331080e00482b683fb002424c41f3801222c20f4c0090e85077e0048b48835f00246ad41a58012077a0bec0090b6105e600485a682ef002424d417380121762072c009186903560048d48817700246aa40b78012300204fc00906bd01e60048bb680bf00246b2405b80122ff2018c0091b5900760048d5c80370024388400f88ea0d42004c49f0d6e007400787d500b60074251801b0d6a017c004817721123974562803101dd017e02d801d001e02dc03c817705a20a0c02f809f278e054c93c409f803a01e40bb805b2112006c78880c909d9016e02d801d040501e603381e880b700742478e9d02f10076247800f0fd202ec0188807003a02dc251801b0d6a0f5c1ee82d10d6e1ab414b8adf1ada3af46a881af04e2199200ec369001f0354168805b034a01e41a4834b003a003c05b84a31026146ca538a63013d01e602d801d016e128c46d851a80b700748b781a5001e02dc0f98d59160e3adc2ea807900b605ac16882850c02099202dc01d094602dc28d81a5001e39940be805a80f302dc0f9801d22de356475b81a5001e006c35a82f1070e2b04260401d8176069400780b700361ad407288070062097c16881fd142a411c0b9814f08662c145dc801d27d601e40bc40e5834a003c03e8ae9100e0b4407241a581aa0694101c067001207a605b84a301620e8c63b87f72102123c63841a582ee03561eb800f8d7207a4168801b0d6a2b7c00780d5016e128c0d2916f02ee146c1ee872d0c7a34320f4c4a300620694092400f891e) (ReplayFast.packedGroup 6 0x15c080803b0d9a06a404890d500563f44026808b1ca60a9c5f0829f03162504464882700de0bec7b481d909e60be419a836480df01349b0804f09e500ee194803b000101ae0bb84fd0a221f12017c0b9016600ba02dceb71f5e3ee42d48fb3299a3e1a02bc01b02f2040402682c3058200d41eb83db07b200dc0f182671ac2050426183490b121b7c02b8539106d015e54384a0806f0cbc0b58000806b024c1ef83dd0069008622f8461004100d604281390001002e1ad83c70015008601088a1003e14241ad803709b641d431a845d121e53bc0ce892116260fd44648833006a2abc04889f9086e04dc54087310a1a0c3462b896105b614542a68bf4806f006c16082af11420084284834129de2b347e8819d0872012c4908423030653bc22e890f15be0f6c1ec84ff0a1e0b6c6628cc30486152c08940218402015c000845f11421184010801f033a53bc56684db0b522324419803712420cdc1b1930080af117c450846100422b3400f8adf05f60c9c09b873700b6015c0a1852480b72b34a778987006e0c42010c8a108be118456f80910bf215cc00d8a8d0b6a16dc4fc843707b20f6c161806f0a1a0ac401082db1c8e0a72012c06b0001008600f835b15be00041a681be803f2b7c1d2820c802f0f6c1e38001069a05aa005c05901221b6c027820903f20e94b0482590002013405284c900b60b6455192c5002e007c6b0811d017a002c28688050a2a144425488d904e60b0407d82110042469c0d18761004a0b3c03c8bdf05aa33dc2038d0f0d56112441d4079859e07741a984110ada0e52012cebd05e2332c02182d5046a05b2005c05b04b20164027804d15460e94b048001244e002c289849d1a4a02c4561804306c6196c1a98db3179a2fcc8b0400b80b2013c026805b154658246e592c5012207e400580250a1e19f475e8dbe804b007c0128017097e2364074405b80b2024402796090002040402d825b1b9603c403c850f0a16027c0058ebd05e212d203cc04f00b2016cb048dcb00f2144c05c80b303f2096400d86af001e356203cc00b02e611842f6801a80b70f6c02684fd0e8a14440da846102ee1f1400d4059809e08240008101009a3ce40b5404f84b2040402680010126016426991fe809b04040c8804f009a01ec0408469047e127402d85110a2606041848fb70002010c7f2847b01960a5a02dc04d009e08fc234805b09f6136477383f700c7230c000405b809a01ec027849d06b608fc2348081014a1b6c3aa851309f6060402d80430a5602c47f280d10cb609a466f405b80f22eea027c01b009e11a4137404f818208fc06f805b001a0134027807b00c60ff4006804f00f611a424680ef030238ec06782e907720e8a067c07b01de003402781811c76010c05280cf18ee2034260957d03d23f8a067c22908f6010c00680a507723cc465795370ff2470c48a8bd311f60dd412f87010e32225c66f4063808611c40528c05183a1064607865b08d211ac230848d158e3cc40c080628183016c1fe800d019a013403d80a5140e106c87f81a108c6010c06080cf183a106460887f10cb63902067c04301aa033c174865b07722b1a067c043049638bc66b8e3f199d03060218c05074631c41258e2e80b70034026807b014a036402180c1180a0e8c63e8c6f18e2016c33a926906b603cc2bf8c770246143436d94730161030607280bf80b615fc75e405ba1aa05ca026c0a5074a0ef41df84f3019a0f5c006804d0db6024402d80bf003603040678ebd01b2039606a8c0e81b31a3c06f823881ab010c65f8ccb1e7e0e9a067c3db07b20eec1df80cf1cf2106c0bb8dca819f0e342e5873a8183010c0528c05074631f43f88901047e31d205fc01b07760efc00a8001018203c41688ebd017e4222060c3bb019d02fe1dd919d019e236a02dc3bd001a013404083bb077e0f5c1d28513014a000428884d30992142c05892a103023edc6928ac306c6016c7f2400d88720032026c3bb00020f5c00d83bd077e05ec27983db02d6050473c801915020acc06681c3017e2a040268faf1f7a22a445f8f7911321bd413b8fb121fe3ee2026c18b094e0c347c1804d106a1bd41e18feb1fb6108499740bf83863d242538f43106a1bd418990ff1e9d02ee15e801a8153010c0438baa813f10e407c40879766021a049c30f06660002043c3530766462c6018e3f17f501ee2ad802b026901e61ad8c05184a0e8c03c800106d20a5a03cc2cf02660e740b790d71a69001e0038451016611ba000c8f5000101de014812b113d00161ea95372b422454488800512a2426202fd0d7122624bc85e8911115e094c3fc876703de57e40f68f7d253e0ec44b890eb0152042c14882e3110e22148738925027a1bac00ec01d114d00a686b8913217a094c043813103d9007638b83d321ae244c497891512a2229442a89110ff20d844159283289a0a04a0586bf021601b4304827710f621e487389250c7204fc37682e7000a57e2000cc690086109c0008bbf003a01c402f80291929017e02f8c9b2a6e245c420802b0aea4a5c21f80a5148d00a62458c92803b109c000801d00be000c64f80291936024c155804b1d71000600e805f0006327c64d842700f601dc0498427193600a403d807703ba030403c81830cb20f0c03d8427000201de0558c088003326c2139537122e)))) (q (q (ReplayFast.packedGroup 6 0x35c0d1866309921e0c269853e807b010c32d80d105fa0ba201bc049005a0eec1ec803d07ae0024029803727fe3abc058850d02e6002413c4037805a0f5c01b8049077600f41ec804104820142020c0b1007a00b41eb8749006e0f64402850d0012138c0204053805a0f5c01b80b100920eec1ec803d001208ec11e84a900a306947274049816200b41ec880507ae00040b5832500121434020c32302e500f601683d907ae02c4402850d004227444f284910ebe21a438e871f0bca00dc263892315e605cc0ea845301be19440f58324805b02c4010802d00922b7c390804b1c460144020803c80a300ec04982ed034500f6016802100922b7c025800901621c8428f8051007a135c01d405180422b7c711843b0012102c1f781a30126179488084d506e611bc40284de809702641be4049805a02c439082b4805b02c40038049004200b4080804d053e4cc4183840f11ee00d2024c049000e00840b280b1005a17f42148fbe809300840b280b1000e0124155802d27b1012601080b1000e3c54214802d0bf9011e0048038807b0cac83b800080331c247234007803202c401e81212a7a332c00083b504b20bc40218021074e33141299191250a58142a38cc3000e32fa01ec0b101de000c1eb83c90dfa0f64402801b0012145401e8037064a00e201ec003079200041eb86fd004225fc08084d50cf24ca443983ed037e2b0201cce7902e500be004801b079645bc0ed852703ee1dcc496402181e600ac2ad8081002a2024a9d8021003f123400f4021854600ac2ad8081043206840108731225a3af400d802b0102038a010c02b003314340584009805e156c00480490342086486a848d00320f1c0ba849d0a1a023c75e801f89da0392004c179008e002400f8021005e1434ad6803c804300bc24e804b001201240108039005e156c1788f1e809710840048179007204dc048802f130e45bc80a85050dad00e60248021005e123402580910102400c01c8219023500e60248021009600bc24680812006002478b802f0ab6002478a80911e3a175c040804319961fc4329850f09ae45bc1f9803924723a62025c04900420024790404980120d6c079801b0576007a010c009004201240bc84d7026d0126017855b0342008402380150aa2086486a83c7091a0c9c801808d09d9011e24e802e804300240238049004204dc56f86cd063a4f9c017801b04c60b0c16085891b090086040804b0042011a024c02f00924352010c6cd005e156c269850d09f200842f181a10b3e071c05a89f70e5d0086004802108dd012e023802f0ab600240498f59009204dc7de8fd5022a535c73b88c9109e00bc2ad8009026e005417d850f0ad645bc7f385311d8901261c3828a808f00bc2ad804705f6039c023803b00121c4c024850905fe007a023c037007600041e3802f162e0244004848d14a2011c10c9015093a13b2023c0911d7a134c004802108de0204276402f805e1cc44fc800902f200ac00f802f159a1cdc0298136805f00bc0158009004250d2017c00902f200ac0238509003e014417d8057005e0d9c45585591d5900be00481790056011c01783d70306012c31a4057808e00242f480b080a700ac004802103990146000804702f200ac0048021003e142418681cd026d01262ee80f0808f00ac0048021177100f60f88acc805f05e4015800915bd003640580870085002600d802f08d2015c1ed83d908d6013414583d700420b0c2648009001a07e4b0480b301722c9c59486ae801b01341e787a309721944270400980ae1c2c017804d0516015c04883db08d60f1c00680091d7a0f2401e849d05e2332c1eb850d046200842f682c30992198c23483a50db6143c023827d0972437c735851d00b5011e02183f1098a19443b0876312ce24dc34f869d0cea07cc6618e3f070500f6017804d0516015c04883c7001a002475e83c9063a0bec264846907ae0404010803d008d0026017804d0516015c1478008808f02442f6817300d6144c0238fb71ea63f3c75f8fa50216062c1bf40478086060407b81d3098a016c29490171f2e12bc5f3403d8e16015a017c06f005e015c048805101e6006c16083dd07be0b0c3318079024e0a7c026803d0e12332c1788fc7075e32c201ec057012201bc017801b05820f741ef82c30cc601e409382fb00a203cc14f82dd054e022c7e88469007a07648a7810d021613ec5248fa2807b01bc07980510116015c16e82a707ba006c16083df0586198c03c8091024e0a7c01782fb06d211a4af68be11fa22504464884f008e231448588bf11de0ddc02680cd00a60a2427d82fb007a132438490df0a3a01240f28c3d0436154c6a28163187101267cd86c51f81011e09d837f03ca042c7cd402f80de006c160805707ba0f7c161866300f2049c028809100420124588875506f600bc06682891b96156c2898172805f03cc14f8be101163f440c181b3038a011c017404980ae01bc16e83dd00360b041ef82c30cc601e4048800115da01440798127053e2f841b8827b06de0d143c383470dbe091404580911fa2250445f88c51216012405c84b0809306e43b0800101160a9c01e83e5009a13cc0eb851d0a662c04af6807b0312202c0c2812d0aa630342aa828307a20eac48888af045e01241c2407b8596142c2b14079863234aa037c04d1cea) (ReplayFast.packedGroup 6 0x3c01f800b001e008456f801b057e00d40ac802f80ae144c0174035832200d2017c00b001e008456f802f057e0af412c804f07be239c005800f00422b7c0008259242a00fc0e481951185013e005800f00422b7c12c8009058e37ec6ac887f079a4852017c00b001e008456f82590439003e02b83c7077a00bc18383db04b2116400083d700a6013c32681b107b600bc004801b009e035c7b585c50b7a0f1c1de840f04b211641eb859b09de14440ab800f0e5d013e1de83c7005e0f6c12c83d70042013c1038758809f1164000816b09a6082a017c01b003e10e4159802f078e00041d2800b00420024106809b026e136c18685091502015449086f529dd00be00d809107ae002c01082b3003e108421c8acd09ae0084004809b09b641d431a83208017014c0ec80a50202013400d801f0076108421c810f00ca013c1eb800b0412016404880431f5e3edc7dc83f3005e231432d890b0aae335cb2382e8809f019402d800100360134080825900a6013c03582bd057e025415080850c9a08aa035c01b003e10e40108be1001204140458065000204040878421009a0acc02984371fa20fe46bb88bf27563f12032c01b003e1084026810103b2008417d953d078e01940488f2302fa0cc40498a8126620da404582a7020e0be2032c3c70202006c00f8439021e1084159802100123f440358065011604145f083f9117e226413b818680cb0f1c00d801f0872040412c8009057a15e410795f1085a0192035c01b003e10e408084cc80b70f6c1ef804e80a7015c05b80210012014a02bc01f0035014e12c83cb003615f4b0e81d103ee07d43b9892d0cf500ee00f80091cf243dc597402f803e089c21082b3004200248118ff1205a175c98683f8804f058c9dd84ad0d81007e00f80070e620084ad6802707ae1c84017829e807300040268f8f15d9009e02d8039000e007c02587312b5a00841ff8027159900e600387312b5a00e400f804300960084760848d0076196c7f4403b8086156c66b82e92a2a01c4287864a8073002401c805b07b20f6c0038731057a014c28d80570076025439d8a2709d609146e6827f09e6075a02bc2bd071a0a1c513824480a70af402d80070e62009c01d83d907b604040268095222e247c44b895e8077001c39895ad004e016c00f804b1f723af4003804b00421cc4ad6817300860f641ed83a508fa11bc2a38a4700760eec1e3803d1e82140c2f38ed68077000419284d31f4e0c047f5401f803e0bc40108019003e0bc42ad8cc5074e05cc34780091cf2200402180070e6200ecb04832d181e462c2a38ffb0eea2c048cc82db04fe4c9c27a83cd238a0d4474a403b803e0bc42ad8173001239e400387312b5a0d6c1eb803a803f007c0298001000e010c3fa802100120e9c02b855b100205cc6628e792a6e094c146891512224dfc4a888af0fa21cf436d88231332330c5088cb080af007c0298001000e010c3fa873119960ed4370808304e2123465f927f127a33e449d4053800e1cc40048eb11b7e1b4406f850f02e5007e02b835b003e0f2402d401f874e332c02983c7003e03ba02dc0070e6256b4004802f21aa00e202bc0511996015c02983a680af001c39895ad00420f5c1e3902d09da07cc06a848d04e1014e00387312b5a010c0108009005e39e40b9965915be2f1465f80a50c6d01460108018805f009c017803b06b6014402180070e6243543ca82f1198a09c407794b30a8e0922028c03b06b600bc01382bd000e097c02881a7009a445c75e9331112e16f45354051809600842fe404b8e62034a024c0210012059483a8321015d00ee0178027057a002412f803b06de1b44a5e88d0807700bc01382bf057a001c3988021001200ec0d983df06ea06b427283cd0002230c331850f02aa05cc75e827901da064486980ee807700bc15e825f00420b1c0d3804d00761b1c0494037807e067a017c0070e62008401b85fd005e156c101804900021b8437180d309ae00fc07f4049800e1cc401080370bfa00bc2ad82030596009c0b282b3008e0ee462a85c6805f0af4013802f07ba008401b85fd02ca0acc00387310a360124a50804703e60ee400c820280930024686837a808f011c9d48fbe808f00247bd4037812a0af4013802f01ba029415f80070e6200241ef83dd009a00d40da82a105ea1c3c3ef803706d250dc970855b0a3500de1ef86630db60d6c00387310012055475580bf008642644ab8843178a32fc21283a6805f001c398800921aa146c9ff802f02020134998803b01261b1c2e2825909e60be2017c0070e62008416385fd01a639aa013c5e1057a009c11d8233005e1c84004803b07de0d5c3ec83e0805f012c39082bd000e1cc401b8047054245bc0a68255136607ec01783db078e000419292e102d5011e1de80378096496c15f82bd22de01f41ed89b302ba0e340eb850f04fd00b6064808d060205a2003c02d008e00dc08080b10a1a001c0108341162605240b9402d800e00dc080804700920084a77802d07ae02c4402875f130e2b34ae388d480930084048898722024052023c03709ae02c401683d7008e2014010875f0e3a1c7c2f2911b006e04045dc4047806e040401680b1100a00843a48f6b01422ee2020c6b302e500de01b80b10dfa00b4402850d0012006c3a280471ed60a1c15f809d0142)) (q (ReplayFast.packedGroup 6 0x4e16780130e0600e2009c2cf060615d468f4007802a004c01e84cb09aa135c28684fd13ca00ac5738023047a150411b8731000e27940008129100a21a43af83e10c261c7408893c9005a347468b8bd71a0a34541ae85492899008e009850d0056135401e801509ae279457384cb0e62001c0008023100a21a43af871d007e0e5c0c9960a807f004c26b8015100a00f443489d102b60002011c4cb007a005400984d713ca055c286802b13a213f42f2802303fe045c402803f0ebe2bcc2e4871f03aa05ca011c0131bf60056009803d22de135c04b84d5002a01041eb907f0e62001c000886904b2162c0114041807a004c26b80970eb6135400a84fd22de03cc398800700020b941ee83d710d21db400d84c11d720c148418a21042a2ee42e2868f2b91005600d80df056d004e01e804500261354015810100823f74009c101007a135c02380130b3a0f5c8b7855b002a000475e8ccb0092040c0034049a2de156c00a955308de123421f82cf011a0e544be8d1103d21072009c55b002a2024131810100960124009848d0112273c47e8a448097121402e8c8c8093098c02a87dc808f00f4022c057033100f640f829900e600f400d403f87b61634051403d886e1354080802b012209ac00095ad003e1d24260814b0232031c237847f02e500ee0a285d080732f642ba8352806f005c210805709f2123413240178162005c01b803b0842015c1678c05031a349420f8039014e2f7a01dc4212b5a02c4025803722de00ec00b802b00ae006460280111ff23bfa01dc0370842015c2604037802e02c42108057006e010c6028c77031a107a01cc2cf180a063420f8406806f00dc21080570072247c01d88e11d9100ee0fe8421002e02c4ad6805718ee1084021804b00ae00ec1f5952f252a31f43c691728077010c025842100ae0c7c07085e7122a1f4433b89510e7231f4370878f00023f141dd8c05074631ac02f8c6c807310841ad80170162012cad680391f8a1e540a98228807300e40a9800080731084058804b03360f6c021835b002e00ac02b82fb1d92053c00883a318ee54bc36d86e10f6e31f201bc1ab0842005c05895ad084256ac9cf804b00ae30140088314802f02c402584212b5a015c01b814d059e006c0c8803b074631dc01c833904a600f403e8c71085654bc1ad868f07fa1b6c13c8017012500f60a681910842015c025803d06ea3ee201ec2cf083e094c2018001025e10141b78fb88077019c01cc14d123e06442108057059e31b463b8c6b025e00040b89278806f108401b835b00ae006c69293c70a36568c1e394a10e5a09ec05980b905d500de210916f04b202c4025802b2b5a015c00d84c11d6e3c040b983df07ae15e406f868f1f8a3bfc8ff821f01ea1e4c63e819f006e07440a386f90e0e135c05980b9047200e423093770442081201ac02b008100c61298675249a5814227844c804300ac2af82e0801f06ec3f8854f0b3201da006c5130062003c2c8800b0042144401a803b007a135c26984c90d124a8401f800d008e0124000403d807600d400785110062002c010897f007a04a426a84cb254200fc0228047004a012623d9016808f0ee42a78fc2808b16441a980431766088a01fcbab004a11ec5f3403d80760d6c01a8092807700d4018804d004200ec26984c915be0134950802104c100ee018803b09aa132c9508035009a00fa01dc03500760cc4031403b8016003c018804d0a2200d4010897f007613ec21c8393007a000423d82ef058e0004010842107be0f7453f801b017605940228c5d0566091426885fd016201240238d45195e0ee4605403d809a00ec02682fb0042006c05d82bf058e0f7c1a1403b80422b7a01ac031009a0eec01a803d070e00ec1eb8001004204dc284830d158100ee018803d070e0eec00083bf07ae003c288804d0016008426a84cb254200ec487403d806a00c41dd8001077e0f5c0078511009a002c01e84d509964a84b05803b8b22008401d403d806a00c41dd800107ae05aa01dca4f17660d8c13080ac806b00c41dd8001077e0f5c1d2800f0b220134005843909ae134c26492a1006a00840788181007900d601083870c6a02a2018c511007600c4400800b0042208c01a810109e615dc26c89e126521b4a01ac03100a200ec018804f07ae00d2027c513006200ec00d85770042447c9948e43001202b416692231ab100ee0188513001e1bf438480010e0e134c37b80910db6010c3fc800b009e006c01d807501621c3c236891512a20bcc1a98bab02122f1a027c8010042002421685ae807f00841308ade806b00844f34031808600d4007800b0b22196c01891b30067122c0194031801e002c2898ea5006a196cb02851103be13ec01f803b095e0b7c16b82c907ce1d9c018403f8782222c162403585d2003c021803501560774062848b19ad00d60058c1c80631c5433b83d50529003e285803f001e1444018400f807e003c285801b09f602c41ac8cd9099e00d428c80ab19da2f340018167077e00ec65b8cd107a206ec12b403f807e142c2898bcc807f1cc4007850b09f6002c01081b7007e010c3fa835919b233b4055871502ce2004028800102660ecc01292e922fe1b6c0de882319c100fe021803586b202ac410848b19a1003e2858c170017003c0058259006a08f490a40358016) (q (ReplayFast.packedGroup 4 0x245c49b88411222430c2a787f10cee0c5c03496290186434495b82b90ba617ac1498881045a1dac437861506c21c5c002401180860d6425783a280131274003c007001245bc02b80030046010c0778c77180a00441d18a0b141e31f42608ff9024a15b43fc91c304ba0294094812b03c23a5c01490508013001c02b800318de0494a9e8036800f143400440038006156c01580188007156c001802118ed000e2ad802b026a156c0158043000e0f2c2be8003002e004c05b848b08de00bc63880a52c8e0e8a009c05718dd001e02187f90002156c01580230aee006c00b80b1004a004c4dc91e11602001c03f8ffb26a2303a003c5770036156c00b80b1004600940098007002a23fc7a54015800e000401184a50266009c64040138002008c1eb8013002a3bbc0068c04803700042ad802b00061bf41eb801b04da007c8b784c1000e070a011cbbb0043003402b4015800204cc1b18013800e3d22007c3b1001d002602b803718dd001e0098007034e06ac0d6814d0002135426b850f028a0544010803500562ee40b984550902277401d81d700120f8c612960b07120c2a009c513000f001c00685111a4a142c28884fb001a122c0158101059e04a40098bdf080e34a46918167049e2ee433a80c501b6063a009c10102520a14009843f1771) (ReplayFast.packedGroup 3 0x6004c2898000800700dc28a80018012000400a8c768003010c00280010012001c0018c050cb600ca001c0110012001c001800b001a151c7e581cb0f39002e021800b000a00442a487f10002008c00484a5000e00542458c71018a003c058802505a607740368030802b0034003400b8002002a008c0010022002e20c800b0745004600080090056001c021800d180a15e40308ea0800b000c00080051839003e2888006800b002c63e4001800600040108c7c800300240088009000e108400180230086008463b8ff91416283c007800518da000428880b08003010c6a7801d000211ec6354005a4ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34714 : (runProg 6 (evenMask 217) (s34714,get4 s34714 0) p34714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h96 h98 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u96 Z3294 96) 127),Z7443,(R u1 Z3 1)⟩,⟨Z711,Z4176,Z711,Z711⟩,⟨Z1782,Z5051,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6125,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3519,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z963,Z4352,Z963,Z963⟩,⟨(R u104 Z2007 104),(R (R Z5210 u20 20) u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2837 127),Z6608,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3724,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1292,Z4680,Z1292,Z1292⟩,⟨(R u108 Z2273 108),(R Z5337 u86 86),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u106 Z3005 106),Z6881,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z562,Z3963,Z562,Z562⟩,⟨Z1469,Z4816,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5779,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R Z7649 u98 98),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R (R Z4208 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R Z5078 u86 86),Z1818,Z1818⟩,⟨Z2694,(R (R (R Z6195 u18 18) u82 82) u98 98),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z239 65),Z3566,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z4410,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5234 u20 20) u84 84),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6722,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1326,Z4718,Z1326,Z1326⟩,⟨Z2302,(R Z5392 u86 86),Z2302,Z2302⟩,⟨(R u127 Z3050 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4020,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1497 u95 95),Z4894,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5859,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3209,(R (R Z7219 u18 18) u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7702,(R u65 Z63 65)⟩,⟨(R u79 Z751 79),(R (R Z4248 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z5149,Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z6244,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3633,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),Z4482,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2115 106),(R (R Z5271 u20 20) u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2929 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3830,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1370,Z4756,Z1370,Z1370⟩,⟨Z2344,Z5486,Z2344,Z2344⟩,⟨(R Z3096 u44 44),Z7034,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4064,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1532,(R (R Z4924 u20 20) u84 84),Z1532,Z1532⟩,⟨(R u113 Z2532 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3229,(R (R Z7242 u18 18) u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R Z7766 u98 98),(R u65 Z129 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4294 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5190,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2776 u38 38),Z6488,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z349,Z3668,Z349,Z349⟩,⟨Z1242,Z4578,Z1242,Z1242⟩,⟨(R Z2211 u44 44),(R (R Z5303 u20 20) u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2978,Z6833,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z513 15),Z3874,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,(R (R Z4781 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z5581,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3124,Z7107,Z3124,Z3124⟩⟩,⟨⟨Z688,Z4118,Z688,Z688⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z4950 u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2569 113),Z6052,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R u96 Z3300 96) 127),(R Z7578 u98 98),(R u1 Z7 1)⟩,⟨Z717,Z4188,Z717,Z717⟩,⟨Z1787,(R (R Z5059 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2658,Z6139,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3528,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z967 u84 84),Z4368,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R (R Z5219 u20 20) u84 84),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3745,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1300,Z4692,Z1300,Z1300⟩,⟨(R u108 Z2278 108),(R Z5348 u86 86),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u106 Z3010 106),Z6890,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z576,Z3980,Z576,Z576⟩,⟨Z1479,Z4822,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5784,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,(R (R Z7191 u18 18) u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7683,(R u65 Z30 65)⟩,⟨(R u15 Z736 15),(R (R Z4224 u20 20) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1834,Z5088,Z1834,Z1834⟩,⟨(R Z2698 u84 84),(R (R Z6203 u18 18) u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z258,Z3581,Z258,Z258⟩,⟨Z1086,Z4432,Z1086,Z1086⟩,⟨(R u104 Z2076 104),(R (R Z5243 u20 20) u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2889 88),Z6737,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨(R Z1335 u82 82),Z4726,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2314,(R Z5404 u86 86),Z2314,Z2314⟩,⟨(R u127 Z3061 127),(R Z6972 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z605,Z4034,Z605,Z605⟩,⟨Z1506,Z4903,Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z5867,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R (R Z7225 u18 18) u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,Z7727,(R u1 Z89 1)⟩,⟨(R u15 Z759 15),(R Z4258 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5156,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6280,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3641,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1171,Z4494,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5275 u20 20) u84 84),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2943 113),(R Z6783 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3847,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1381,Z4764,Z1381,Z1381⟩,⟨Z2351,Z5529,Z2351,Z2351⟩,⟨(R u108 Z3105 108),(R (R Z7041 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4076,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1539 96),(R (R Z4931 u20 20) u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2536 113),Z5984,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3235 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z146,Z3458,Z7784,Z146⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4302 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2790,(R Z6547 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R Z375 u40 40),Z3684,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1262,Z4626,Z1262,Z1262⟩,⟨(R u108 Z2218 108),(R (R Z5307 u20 20) u84 84),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2988 u42 42),Z6838,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z525 15),Z3879,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 Z1421 96),(R Z4786 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2384,Z5668,Z2384,Z2384⟩,⟨(R u63 Z3136 63),Z7122,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z692,(R Z4128 u86 86),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4969,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6071,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3260 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R Z7594 u98 98),(R u1 Z18 1)⟩,⟨Z721,(R (R (R Z4192 u20 20) u84 84) u86 86),Z721,Z721⟩,⟨Z1799,(R (R Z5065 u20 20) u84 84),Z1799,Z1799⟩,⟨(R Z2669 u20 20),Z6164,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1046,Z4382,Z1046,Z1046⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5223 u20 20) u84 84),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2855,Z6672,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z424 1),Z3758,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1312 u18 18),Z4700,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5374 u86 86),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3019 63),(R (R Z6905 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3988 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1483,Z4848,Z1483,Z1483⟩,⟨Z2454,Z5788,Z2454,Z2454⟩,⟨Z3196,(R (R Z7198 u18 18) u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z7687,Z35⟩,⟨(R u15 Z741 15),(R (R Z4236 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),Z5110,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2707 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3591,Z275,Z275⟩,⟨(R (R Z1102 u18 18) u24 24),Z4452,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2096,(R (R Z5248 u20 20) u84 84),Z2096,Z2096⟩,⟨(R u88 Z2898 88),Z6745,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z470,Z3810,Z470,Z470⟩,⟨(R Z1339 u82 82),(R (R Z4734 u20 20) u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2329,(R Z5412 u86 86),Z2329,Z2329⟩,⟨Z3071,Z6984,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z609 108),Z4044,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1510,Z4911,Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z5871,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3220,(R (R Z7229 u18 18) u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,(R Z7733 u98 98),(R u1 Z104 1)⟩,⟨(R u15 Z765 15),(R Z4266 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),Z5182,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2750,Z6348,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z3649,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4504,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2172 106),(R (R Z5288 u20 20) u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2953 113),Z6809,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3860,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1388 u95 95),(R (R Z4770 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5550,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3110,(R (R Z7045 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z658 79),Z4098,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4935 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6016,Z2541,Z2541⟩,⟨(R u63 Z3241 63),(R (R (R Z7254 u18 18) u82 82) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z159,Z3465,Z7813,Z159⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4310 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1977,Z1977⟩,⟨Z2806,(R Z6563 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3699,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1282,Z4636,Z1282,Z1282⟩,⟨Z2229,(R (R Z5311 u20 20) u84 84),Z2229,Z2229⟩,⟨Z2992,Z6848,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z543 79),Z3883,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1427 96),(R Z4793 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u102 Z2388 102),Z5699,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3151 127),Z7142,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,Z4142,Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6095,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),Z7341,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7640,(R u65 Z22 65)⟩,⟨(R u15 Z727 15),(R (R Z4200 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1813,(R (R Z5070 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2681,(R (R Z6176 u18 18) u82 82),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3557,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z4400,Z1065,Z1065⟩,⟨(R u104 Z2065 104),(R (R Z5230 u20 20) u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),(R (R Z6714 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1318,Z4710,Z1318,Z1318⟩,⟨(R u108 Z2288 108),(R Z5379 u86 86),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3036 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z594,Z4002,Z594,Z594⟩,⟨Z1493,Z4879,Z1493,Z1493⟩,⟨(R Z2478 u40 40),Z5834,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3200,(R (R Z7215 u18 18) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z7693 u98 98),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),(R (R Z4242 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5121,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u49 Z2718 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3596,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1154 u24 24),Z4466,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),(R (R Z5255 u20 20) u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6753 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z481 u42 42),Z3826,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,Z4747,Z1356,Z1356⟩,⟨Z2340,(R Z5416 u86 86),Z2340,Z2340⟩,⟨(R Z3092 u44 44),Z6991,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4054 u20 20) u84 84),Z618,Z618⟩,⟨Z1520,Z4920,Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z5930,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,(R (R Z7235 u18 18) u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R Z7740 u98 98),(R u65 Z118 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4282 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1906 102),Z5186,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2766,(R Z6456 u98 98),Z2766,Z2766⟩⟩,⟨⟨(R u79 Z341 79),Z3661,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,Z4558,Z1235,Z1235⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5299 u20 20) u84 84),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2961,Z6826,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z504 106),Z3864,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1393 u95 95),(R (R Z4776 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2375 106),Z5574,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3115,(R (R Z7052 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4108,Z671,Z671⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z4944 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2546 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3503,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z941 u20 20),Z4324,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),(R (R (R Z5205 u20 20) u84 84) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2820 63),Z6588,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z390,Z3716,Z390,Z390⟩,⟨Z1287,Z4644,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5326 u86 86),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u106 Z3001 106),Z6855,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3898,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1439 96),(R Z4798 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5762,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3162 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4168,Z705,Z705⟩,⟨(R Z1736 u42 42),Z5031,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),Z6107,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),Z7431,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3295 127),(R Z7444 u98 98),(R u1 Z4 1)⟩,⟨Z714,Z4178,Z714,Z714⟩,⟨Z1783,Z5053,Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6131 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3521,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z964 u84 84),Z4356,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2009 104),(R (R Z5212 u20 20) u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2840 127),Z6615,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3733,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1294,Z4682,Z1294,Z1294⟩,⟨(R u108 Z2274 108),(R Z5339 u86 86),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3006,Z6882,Z3006,Z3006⟩⟩,⟨⟨Z565,Z3970,Z565,Z565⟩,⟨Z1470,Z4818,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5781,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,(R (R Z7187 u18 18) u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3333,(R Z7650 u98 98),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R (R Z4214 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R Z5083 u86 86),Z1821,Z1821⟩,⟨(R Z2695 u84 84),(R (R (R Z6196 u18 18) u82 82) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z244,Z3572,Z244,Z244⟩,⟨Z1075,Z4412,Z1075,Z1075⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5237 u20 20) u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6727,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1327,Z4720,Z1327,Z1327⟩,⟨Z2303,(R Z5393 u86 86),Z2303,Z2303⟩,⟨(R u127 Z3051 127),Z6920,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z602,Z4028,Z602,Z602⟩,⟨(R Z1499 u95 95),Z4897,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2509 49),Z5863,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3210,(R (R Z7221 u18 18) u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3397,Z7708,(R u65 Z66 65)⟩,⟨(R u79 Z753 79),(R (R Z4250 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,Z5152,Z1886,Z1886⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3635,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),Z4484,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2116 106),(R (R Z5272 u20 20) u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2930 49),(R (R Z6762 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z488,Z3831,Z488,Z488⟩,⟨Z1371,Z4760,Z1371,Z1371⟩,⟨Z2345,Z5495,Z2345,Z2345⟩,⟨(R Z3097 u44 44),(R (R Z7037 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z643,Z4068,Z643,Z643⟩,⟨Z1533,(R (R Z4925 u20 20) u84 84),Z1533,Z1533⟩,⟨(R u113 Z2533 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R (R Z7244 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R Z7767 u98 98),(R u65 Z130 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4296 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u102 Z1959 102),Z5191,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2778 u38 38),Z6492,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z353,Z3670,Z353,Z353⟩,⟨Z1248,Z4580,Z1248,Z1248⟩,⟨(R Z2212 u44 44),(R (R Z5304 u20 20) u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2980,Z6835,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z517 15),Z3875,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1410,(R (R Z4782 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u106 Z2381 106),Z5583,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3125 63),Z7114,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,⟨Z1659,(R Z4951 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z6056,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3255 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7586,(R u1 Z8 1)⟩,⟨Z718,(R (R (R Z4189 u20 20) u84 84) u86 86),Z718,Z718⟩,⟨Z1788,(R (R Z5060 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2661,Z6155,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z206 1),Z3531,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z969,Z4372,Z969,Z969⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5220 u20 20) u84 84),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3746,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,Z4694,Z1301,Z1301⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5351 u86 86),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u106 Z3011 106),(R (R Z6901 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z579,(R (R Z3982 u20 20) u84 84),Z579,Z579⟩,⟨Z1480,Z4823,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5785,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3189,(R (R (R Z7192 u18 18) u82 82) u98 98),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7684,(R u65 Z31 65)⟩,⟨(R u15 Z737 15),(R (R Z4230 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5092,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2699 u84 84),(R (R Z6204 u18 18) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z261,Z3586,Z261,Z261⟩,⟨Z1096,Z4438,Z1096,Z1096⟩,⟨(R u104 Z2081 104),(R (R Z5244 u20 20) u84 84),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2892 88),(R Z6738 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z460,Z3799,Z460,Z460⟩,⟨(R Z1336 u82 82),Z4728,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2318,(R Z5407 u86 86),Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6978,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4036,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1507,(R (R Z4904 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z5868,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,(R (R Z7226 u18 18) u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,Z7730,(R u1 Z90 1)⟩,⟨(R u15 Z760 15),(R Z4260 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),Z5167,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6283,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3642,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1174,Z4496,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5276 u20 20) u84 84),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2946 113),Z6784,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3848,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1382,Z4766,Z1382,Z1382⟩,⟨Z2352,Z5531,Z2352,Z2352⟩,⟨Z3106,(R (R Z7042 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),Z4084,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1542 96),(R (R Z4932 u20 20) u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2537 113),(R Z5992 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7248 u18 18) u82 82) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z148,Z3460,Z7791,Z148⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4304 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2793 102),(R Z6548 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3686,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1264,Z4628,Z1264,Z1264⟩,⟨(R u108 Z2223 108),(R (R Z5308 u20 20) u84 84),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2989 u42 42),(R Z6844 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),Z3880,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1423,(R Z4787 u86 86),Z1423,Z1423⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5670,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3137 63),Z7124,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z693,Z4132,Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6079,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7291 u18 18) u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7602,(R u65 Z19 65)⟩,⟨Z722,(R (R Z4194 u20 20) u84 84),Z722,Z722⟩,⟨Z1808,(R (R Z5067 u20 20) u84 84),Z1808,Z1808⟩,⟨(R Z2670 u20 20),Z6168,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3543,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1048,Z4384,Z1048,Z1048⟩,⟨(R u104 Z2062 104),(R (R Z5225 u20 20) u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2859,Z6695,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3759,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1314 u18 18),Z4704,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5376 u86 86),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3023 63),(R (R Z6906 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z590 u44 44),Z3994,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1490,Z4860,Z1490,Z1490⟩,⟨(R (R Z2475 u40 40) u44 44),Z5824,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3197,(R (R Z7199 u18 18) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7688 u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R (R Z4238 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1852 108),Z5111,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2712 49),(R (R Z6220 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3593,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1129,Z4454,Z1129,Z1129⟩,⟨(R Z2104 u42 42),(R (R Z5250 u20 20) u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2900 88),(R (R Z6749 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨(R Z1340 u82 82),(R Z4735 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2331,(R Z5413 u86 86),Z2331,Z2331⟩,⟨Z3073,Z6986,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z610 108),Z4046,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1517,Z4916,Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z5872,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3221,(R (R Z7230 u18 18) u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R Z7735 u98 98),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),(R Z4268 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1900 102),Z5183,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2753,Z6404,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3652,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),Z4508,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5289 u20 20) u84 84),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2955 113),Z6815,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3861,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1389 u95 95),(R (R Z4771 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5561,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u108 Z3111 108),(R (R Z7049 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4100,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4936 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6019,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3244 63),(R (R (R Z7255 u18 18) u82 82) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z163,Z3467,Z7852,Z163⟩,⟨Z917,(R Z4312 u86 86),Z917,Z917⟩,⟨Z1989,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1989,Z1989⟩,⟨(R u63 Z2808 63),(R Z6568 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3701,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1283,Z4638,Z1283,Z1283⟩,⟨Z2230,(R (R Z5312 u20 20) u84 84),Z2230,Z2230⟩,⟨(R u106 Z2994 106),Z6850,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z544 79),Z3885,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,(R Z4794 u86 86),Z1430,Z1430⟩,⟨(R u102 Z2389 102),Z5701,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),Z7159,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,Z4144,Z697,Z697⟩,⟨(R (R Z1733 u38 38) u42 42),Z4997,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2621 113),Z6100,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3267 63),(R Z7343 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7641,(R u65 Z23 65)⟩,⟨(R u15 Z728 15),(R (R Z4202 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1814,(R (R Z5071 u20 20) u84 84),Z1814,Z1814⟩,⟨Z2684,(R (R Z6184 u18 18) u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z233 65),Z3559,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),Z4404,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2066 104),(R (R Z5231 u20 20) u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),Z6719,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1320,Z4712,Z1320,Z1320⟩,⟨(R u108 Z2293 108),(R Z5380 u86 86),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3037 63),(R (R Z6913 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4004,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1494 u95 95),Z4882,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5837,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3201,(R (R Z7216 u18 18) u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R Z7694 u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z747 79),(R (R Z4243 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1863 104),Z5128,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2719 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3613,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),Z4468,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),(R (R Z5256 u20 20) u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2912,(R (R (R Z6754 u18 18) u82 82) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R Z482 u42 42),Z3827,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1364,(R (R Z4751 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2341,(R Z5417 u86 86),Z2341,Z2341⟩,⟨Z3093,(R Z6992 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4056 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1527 96),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2529 113),Z5955,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3226,(R (R Z7236 u18 18) u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R Z7747 u98 98),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),(R Z4284 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,Z5187,Z1923,Z1923⟩,⟨Z2768,Z6460,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3663,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1236,Z4568,Z1236,Z1236⟩,⟨Z2189,(R (R Z5300 u20 20) u84 84),Z2189,Z2189⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z505 106),Z3866,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,(R (R Z4778 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2377,Z5577,Z2377,Z2377⟩,⟨(R u108 Z3116 108),Z7071,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z677,Z4110,Z677,Z677⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z4946 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2547 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z189,Z3505,Z189,Z189⟩,⟨Z960,Z4332,Z960,Z960⟩,⟨(R Z2002 u40 40),(R (R (R Z5206 u20 20) u84 84) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2824 63),Z6595,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3719,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1288,Z4648,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5330 u86 86),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3002,Z6860,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R Z3911 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1444 u84 84),Z4799,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2393 106),Z5763,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3163 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4170,Z707,Z707⟩,⟨(R (R Z1737 u38 38) u42 42),Z5047,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6120,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R Z7434 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u96 Z3297 96) 127),(R Z7450 u98 98),(R u1 Z5 1)⟩,⟨Z715,Z4180,Z715,Z715⟩,⟨Z1785,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1785,Z1785⟩,⟨Z2645,(R Z6132 u98 98),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3522,Z194,Z194⟩,⟨(R Z965 u84 84),Z4360,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2010 104),(R (R Z5214 u20 20) u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2841 127),Z6616,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3735,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1295,Z4684,Z1295,Z1295⟩,⟨(R u108 Z2275 108),(R Z5342 u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u106 Z3007 106),(R (R Z6884 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z567,Z3976,Z567,Z567⟩,⟨Z1471,Z4820,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5782,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,(R (R Z7189 u18 18) u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z7657,(R u65 Z28 65)⟩,⟨(R u15 Z734 15),(R (R Z4216 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1822,(R Z5084 u86 86),Z1822,Z1822⟩,⟨(R Z2696 u84 84),(R (R Z6199 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z247,Z3575,Z247,Z247⟩,⟨Z1084,Z4418,Z1084,Z1084⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5241 u20 20) u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2886,Z6728,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3774,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z4722,Z1330,Z1330⟩,⟨Z2304,(R Z5396 u86 86),Z2304,Z2304⟩,⟨(R u127 Z3056 127),Z6960,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z603,Z4030,Z603,Z603⟩,⟨Z1500,Z4900,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z5864,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3212,(R (R Z7223 u18 18) u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3399,Z7719,(R (R Z87 u82 82) u98 98)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4252 u20 20) u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1887,Z5153,Z1887,Z1887⟩,⟨(R u113 Z2733 113),Z6264,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3637,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1165 88),Z4490,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2135,(R (R Z5273 u20 20) u84 84),Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3832,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1375,Z4762,Z1375,Z1375⟩,⟨Z2347,Z5509,Z2347,Z2347⟩,⟨(R u108 Z3100 108),(R (R Z7038 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4072,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R (R Z4927 u20 20) u84 84),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z5967,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z139,Z3455,(R Z7768 u98 98),Z139⟩,⟨Z811,(R Z4298 u86 86),Z811,Z811⟩,⟨(R u102 Z1960 102),Z5192,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,Z6527,Z2781,Z2781⟩⟩,⟨⟨Z354,Z3680,Z354,Z354⟩,⟨Z1259,Z4584,Z1259,Z1259⟩,⟨(R Z2214 u44 44),(R (R Z5305 u20 20) u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2983,Z6836,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z518 15),Z3876,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z4783 u20 20) u84 84),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u102 Z2382 102),Z5585,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3127 63),Z7119,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4122 u20 20) u84 84),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6059,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3257 127),(R (R Z7288 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R Z7588 u98 98),(R u1 Z9 1)⟩,⟨Z719,(R (R (R Z4190 u20 20) u84 84) u86 86),Z719,Z719⟩,⟨Z1789,(R (R Z5061 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2664,Z6159,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z212 1),Z3536,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1023,Z4374,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5221 u20 20) u84 84),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2850 127),Z6667,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3749,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,Z4696,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5353 u86 86),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3013,(R (R Z6902 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z3984 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1481,Z4825,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5786,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R (R Z7193 u18 18) u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z7685,(R u65 Z32 65)⟩,⟨(R u15 Z738 15),(R (R Z4232 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5102,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2700,(R (R Z6211 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z269 u38 38),Z3587,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4440,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2083,(R (R Z5245 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6739,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z462,Z3800,Z462,Z462⟩,⟨Z1337,Z4732,Z1337,Z1337⟩,⟨Z2319,(R Z5408 u86 86),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6979,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4038,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1508,(R Z4905 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2518 49),Z5869,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3218,(R (R Z7227 u18 18) u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,Z7731,(R u1 Z91 1)⟩,⟨(R u15 Z762 15),(R Z4262 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z5168,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6287,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3644,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1181 u95 95),Z4498,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2168 106),(R (R Z5286 u20 20) u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2947 113),Z6790,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3854,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1383,Z4767,Z1383,Z1383⟩,⟨Z2358,Z5546,Z2358,Z2358⟩,⟨(R u108 Z3107 108),(R (R (R Z7043 u18 18) u82 82) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4090,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1545,(R (R Z4933 u20 20) u84 84),Z1545,Z1545⟩,⟨(R u113 Z2538 113),Z6000,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7249 u18 18) u82 82) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z152,Z3463,Z7794,Z152⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4306 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1970 102),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),(R Z6555 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3688,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1267,Z4632,Z1267,Z1267⟩,⟨(R u108 Z2224 108),(R (R Z5309 u20 20) u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2990 u42 42),(R Z6846 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z3881,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,(R Z4789 u86 86),Z1424,Z1424⟩,⟨(R u106 Z2386 106),Z5671,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3138 63),(R Z7128 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4975,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2607 49),Z6087,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3264,(R (R Z7292 u18 18) u82 82),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R Z7633 u98 98),(R u65 Z20 65)⟩,⟨Z723,(R (R Z4196 u20 20) u84 84),Z723,Z723⟩,⟨Z1809,(R (R Z5068 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2671 u20 20),(R (R Z6171 u18 18) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1049,Z4390,Z1049,Z1049⟩,⟨(R u104 Z2063 104),(R (R Z5227 u20 20) u84 84),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2860,Z6700,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z4706,Z1315,Z1315⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5377 u86 86),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z6907 u18 18) u82 82) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z591 u44 44),Z3996,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1491,Z4864,Z1491,Z1491⟩,⟨(R (R Z2476 u40 40) u44 44),Z5828,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3198,(R (R Z7200 u18 18) u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R Z7689 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R (R Z4240 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 Z1853 108),Z5112,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2713 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z284,Z3594,Z284,Z284⟩,⟨(R Z1150 u24 24),Z4456,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5252 u20 20) u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6751 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z473,Z3816,Z473,Z473⟩,⟨Z1341,Z4737,Z1341,Z1341⟩,⟨Z2338,(R Z5414 u86 86),Z2338,Z2338⟩,⟨Z3082,Z6988,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z611 108),Z4048,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1518,Z4917,Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3222,(R (R Z7232 u18 18) u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z7737 u98 98),(R u65 Z116 65)⟩,⟨(R u79 Z785 79),(R Z4274 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1901 102),Z5184,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2762,(R Z6412 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z335 79),Z3656,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4510,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5290 u20 20) u84 84),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2956 113),(R Z6819 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z502,Z3862,Z502,Z502⟩,⟨(R Z1390 u95 95),(R (R Z4772 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5563,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u108 Z3113 108),(R (R Z7050 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4104,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4938 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6028,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7256 u18 18) u82 82) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3498,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z4316,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z383 104),Z3703,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1285,Z4640,Z1285,Z1285⟩,⟨Z2235,(R Z5317 u86 86),Z2235,Z2235⟩,⟨Z2995,Z6852,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z545 79),Z3886,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1432 96),(R Z4795 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2390,Z5704,Z2390,Z2390⟩,⟨(R u127 Z3153 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,Z4152,Z702,Z702⟩,⟨(R (R Z1734 u38 38) u42 42),Z5016,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),Z7351,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z7642,(R u65 Z24 65)⟩,⟨(R u15 Z729 15),(R (R Z4204 u20 20) u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1815,(R (R Z5072 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2687,(R (R Z6188 u18 18) u82 82),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z237 65),Z3560,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),Z4406,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5232 u20 20) u84 84),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6720,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z4714,Z1321,Z1321⟩,⟨Z2295,(R Z5381 u86 86),Z2295,Z2295⟩,⟨(R u127 Z3045 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z599,Z4012,Z599,Z599⟩,⟨(R Z1495 u95 95),Z4890,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5853,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3203,(R (R (R Z7217 u18 18) u82 82) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R Z7695 u98 98),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),(R (R Z4244 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z1864 108),Z5136,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2724,(R (R Z6231 u18 18) u82 82),Z2724,Z2724⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨(R u88 Z1158 88),Z4474,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2112 106),(R (R Z5257 u20 20) u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2920 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3828,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1366,Z4753,Z1366,Z1366⟩,⟨Z2342,Z5469,Z2342,Z2342⟩,⟨(R Z3094 u44 44),(R Z6998 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4058 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1529 96),(R (R Z4922 u20 20) u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2530 113),Z5959,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3227,(R (R Z7237 u18 18) u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3445,(R Z7763 u98 98),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),(R Z4290 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5188,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2771,Z6472,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z344 79),Z3665,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1239,Z4572,Z1239,Z1239⟩,⟨Z2203,(R (R Z5301 u20 20) u84 84),Z2203,Z2203⟩,⟨Z2966,(R Z6829 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨Z1397,(R (R Z4779 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2378,Z5578,Z2378,Z2378⟩,⟨(R u108 Z3117 108),Z7078,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z680,Z4112,Z680,Z680⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z4947 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2549 49),Z6043,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3506,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z961,Z4340,Z961,Z961⟩,⟨(R u104 Z2004 104),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z6600,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3721,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1289,Z4676,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5332 u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3003 106),Z6871,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3918,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z4813,Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z5774,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3164 127),(R (R (R Z7178 u18 18) u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4172,Z708,Z708⟩,⟨Z1765,Z5048,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6121,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),Z7436,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u96 Z3299 96) 127),Z7458,(R u1 Z6 1)⟩,⟨Z716,Z4184,Z716,Z716⟩,⟨Z1786,(R (R Z5058 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2647,Z6135,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3524,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z966 u84 84),Z4364,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2013 104),(R (R Z5218 u20 20) u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3742,Z406,Z406⟩,⟨Z1298,Z4688,Z1298,Z1298⟩,⟨(R u108 Z2277 108),(R Z5346 u86 86),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u106 Z3008 106),Z6889,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z568,Z3978,Z568,Z568⟩,⟨Z1478,Z4821,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5783,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,(R (R Z7190 u18 18) u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,Z7682,(R u65 Z29 65)⟩,⟨(R u15 Z735 15),(R (R Z4222 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R Z5087 u86 86),Z1828,Z1828⟩,⟨(R Z2697 u84 84),(R (R Z6200 u18 18) u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z249,Z3578,Z249,Z249⟩,⟨Z1085,Z4422,Z1085,Z1085⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5242 u20 20) u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6731 u18 18) u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z455,Z3793,Z455,Z455⟩,⟨Z1333,Z4724,Z1333,Z1333⟩,⟨Z2313,(R Z5403 u86 86),Z2313,Z2313⟩,⟨(R u127 Z3057 127),Z6971,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4032,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1505,Z4902,Z1505,Z1505⟩,⟨(R u49 Z2511 49),Z5865,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3213,(R (R Z7224 u18 18) u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7720,Z88⟩,⟨Z758,(R Z4256 u86 86),Z758,Z758⟩,⟨(R Z1892 u38 38),Z5155,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6272,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3639,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1167,Z4492,Z1167,Z1167⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5274 u20 20) u84 84),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2940 113),Z6781,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z491,Z3842,Z491,Z491⟩,⟨Z1376,Z4763,Z1376,Z1376⟩,⟨Z2348,Z5528,Z2348,Z2348⟩,⟨Z3101,(R (R Z7040 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),Z4074,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1538 96),(R (R Z4929 u20 20) u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2535 113),Z5980,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3234 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7773,Z141⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4300 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2787 102),(R Z6539 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z364,Z3683,Z364,Z364⟩,⟨Z1260,Z4588,Z1260,Z1260⟩,⟨(R u108 Z2217 108),(R (R Z5306 u20 20) u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2986 u42 42),Z6837,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z3877,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z4785 u86 86),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u102 Z2383 102),Z5667,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3128 63),Z7120,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4124 u20 20) u84 84),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4967,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6063 u98 98),Z2594,Z2594⟩,⟨(R u127 Z3258 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R Z7591 u98 98),(R u1 Z12 1)⟩,⟨Z720,(R (R (R Z4191 u20 20) u84 84) u86 86),Z720,Z720⟩,⟨Z1791,(R (R Z5063 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2668,Z6163,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z213 1),Z3538,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1025,Z4376,Z1025,Z1025⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5222 u20 20) u84 84),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2852 127),Z6668,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3756,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1307,Z4698,Z1307,Z1307⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5359 u86 86),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3018,(R (R Z6904 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z588 u44 44),(R Z3986 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1482,Z4841,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5787,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R (R Z7196 u18 18) u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,Z7686,(R u65 Z34 65)⟩,⟨(R u15 Z739 15),(R (R Z4234 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),Z5109,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2706 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3589,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1100 u24 24),Z4448,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2095,(R (R Z5246 u20 20) u84 84),Z2095,Z2095⟩,⟨(R u104 Z2897 104),Z6744,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z465,Z3808,Z465,Z465⟩,⟨(R Z1338 u82 82),Z4733,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2321,(R Z5411 u86 86),Z2321,Z2321⟩,⟨Z3068,(R Z6982 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z608,Z4040,Z608,Z608⟩,⟨Z1509,Z4907,Z1509,Z1509⟩,⟨(R u49 Z2520 49),Z5870,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3219,(R (R (R Z7228 u18 18) u82 82) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3420,Z7732,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),(R Z4264 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,Z5171,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6292,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3647,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4502,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2169 106),(R (R Z5287 u20 20) u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2952 113),(R Z6808 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z499,Z3858,Z499,Z499⟩,⟨Z1387,(R (R (R Z4768 u20 20) u84 84) u86 86),Z1387,Z1387⟩,⟨Z2364,Z5547,Z2364,Z2364⟩,⟨(R u108 Z3109 108),(R (R Z7044 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4092,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1551 u86 86),(R (R Z4934 u20 20) u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2540 113),Z6008,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3239 63),(R (R (R Z7253 u18 18) u82 82) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z154,Z3464,Z7795,Z154⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4308 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z2801 u86 86),(R Z6556 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3697,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1268,Z4634,Z1268,Z1268⟩,⟨(R u108 Z2225 108),(R (R Z5310 u20 20) u84 84),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2991 u42 42),(R Z6847 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),Z3882,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1426 96),(R Z4791 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2387 106),Z5694,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3140 63),(R Z7134 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4140,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4976,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),Z6091,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3265 63),Z7334,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z7639,(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R (R Z4198 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1812,(R (R Z5069 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2678,(R (R Z6172 u18 18) u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3555,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,Z4392,Z1063,Z1063⟩,⟨(R u104 Z2064 104),(R (R Z5229 u20 20) u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2870,Z6713,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z3761,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z4708,Z1317,Z1317⟩,⟨(R u108 Z2285 108),(R Z5378 u86 86),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3025 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z593,Z4000,Z593,Z593⟩,⟨Z1492,Z4866,Z1492,Z1492⟩,⟨(R Z2477 u44 44),Z5831,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3199,(R (R Z7201 u18 18) u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R Z7691 u98 98),(R u1 Z39 1)⟩,⟨(R u79 Z744 79),(R (R Z4241 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5114,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u49 Z2717 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3595,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1153 u24 24),Z4460,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z5254 u20 20) u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6752 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z476,Z3823,Z476,Z476⟩,⟨Z1343,Z4741,Z1343,Z1343⟩,⟨Z2339,(R Z5415 u86 86),Z2339,Z2339⟩,⟨Z3086,Z6989,Z3086,Z3086⟩⟩,⟨⟨Z612,Z4052,Z612,Z612⟩,⟨Z1519,Z4918,Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z5922,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R Z7234 u18 18) u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R Z7739 u98 98),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),(R Z4276 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),Z5185,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,Z6448,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z340 79),Z3658,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4512,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5291 u20 20) u84 84),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2958 113),Z6820,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3863,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1392 u95 95),(R (R Z4774 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5565,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u108 Z3114 108),(R (R Z7051 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z669,Z4106,Z669,Z669⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z4942 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2544 49),Z6031,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3500,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z4320,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1996,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1996,Z1996⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3704,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1286,Z4642,Z1286,Z1286⟩,⟨Z2241,(R Z5323 u86 86),Z2241,Z2241⟩,⟨(R u106 Z2997 106),Z6854,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z550 79),Z3895,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1433 96),(R Z4797 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5707,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3154 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4160,Z703,Z703⟩,⟨(R Z1735 u38 38),Z5019,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3270 63),(R Z7424 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R Z7643 u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),(R (R Z4206 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R Z5074 u86 86),Z1817,Z1817⟩,⟨Z2690,(R (R Z6192 u18 18) u82 82),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z238 65),Z3564,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),Z4408,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5233 u20 20) u84 84),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6721 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1324,Z4716,Z1324,Z1324⟩,⟨Z2300,(R Z5391 u86 86),Z2300,Z2300⟩,⟨(R u127 Z3049 127),(R (R Z6915 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4018,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1496 u95 95),Z4893,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5857,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3208,(R (R Z7218 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3394,(R Z7696 u98 98),(R u65 Z62 65)⟩,⟨(R u79 Z750 79),(R (R Z4246 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5137,Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3632,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),Z4476,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2113 106),(R (R Z5269 u20 20) u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2921 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3829,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1369,Z4754,Z1369,Z1369⟩,⟨Z2343,Z5471,Z2343,Z2343⟩,⟨(R Z3095 u44 44),Z7006,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4060 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 Z1530 96),(R (R Z4923 u20 20) u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2531 113),Z5960,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3228,(R (R (R Z7238 u18 18) u82 82) u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z7764 u98 98),(R u65 Z128 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4292 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5189,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2774 u38 38),Z6480,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3666,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1241,Z4576,Z1241,Z1241⟩,⟨Z2204,(R (R Z5302 u20 20) u84 84),Z2204,Z2204⟩,⟨Z2972,Z6830,Z2972,Z2972⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1398,(R (R Z4780 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5580,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3119,Z7103,Z3119,Z3119⟩⟩,⟨⟨Z686,Z4116,Z686,Z686⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z4948 u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2568 113),Z6051,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3517,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z962,Z4348,Z962,Z962⟩,⟨(R u104 Z2006 104),(R (R Z5208 u20 20) u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2834 127),Z6607,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3722,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1291,Z4678,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5336 u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3004,Z6878,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z557 79),Z3959,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z4814,Z1452,Z1452⟩,⟨Z2401,Z5775,Z2401,Z2401⟩,⟨(R u127 Z3165 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,Z4174,Z709,Z709⟩,⟨Z1770,Z5050,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6124,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3293 127),Z7442,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34714 ok34714)
