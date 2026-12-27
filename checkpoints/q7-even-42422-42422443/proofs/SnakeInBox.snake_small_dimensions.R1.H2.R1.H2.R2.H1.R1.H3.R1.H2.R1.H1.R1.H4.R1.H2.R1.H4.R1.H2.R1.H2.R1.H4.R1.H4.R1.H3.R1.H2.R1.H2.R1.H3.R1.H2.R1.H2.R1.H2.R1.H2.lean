import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 801734196187250730) (lf 57349)) (node (lf 31338833174537) (lf 119857707090010) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663117) (lf 864791191529979958) (lf 1663117) (lf 1663117)) (node (lf 8389599349) (lf 1004418178778546244) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 95668450738192) (lf 972875381952970802) (lf 11476787339)) (node (lf 131403384971407) (lf 105558351282192) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151174) (lf 122604673597448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 1499287) (lf 963877533915988008) (lf 9003074068540780544074) (lf 1499287)) (node (lf 8120639543) (lf 85769423945756) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 1044916484390510612) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 108861583835156) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084556) (lf 878304194132918326) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806208975238779568160) (lf 783720898397323308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255283307) (lf 14497079384) (lf 8255283307) (lf 8255283307)) (node (lf 3522857) (lf 97860561813540) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3342697) (lf 115461069619256) (lf 872488965)) (node (lf 127555698237576) (lf 756690501989793808) (lf 127555698237576) (lf 127555698237576)) (node (lf 61028197556295) (lf 102261024473146) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 1062972120894373958) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 13087014928) (lf 8117450199120411656248) (lf 95118293049477)) (node (lf 1089973376418857106) (lf 6420223628153316507676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777879) (lf 972852292678778888) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 14564139157) (lf 819749701120606252) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 9297933724652820332584) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 8117396136133673811988) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 878307492936286266) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 864785691690139692) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 105015306321970) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 134148203708452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 115461874925636) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 92364211552272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089988771729391762) (lf 9298122889031309770816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295481) (lf 1044950569250971730) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9346855575561) (lf 878297595318222876) (lf 972892974139195452) (lf 9346855575561)) (node (lf 7852204069) (lf 7895981168451274506268) (lf 7852204069) (lf 7852204069)) (node (lf 8191345281055680184474) (lf 122604942229516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 8117333081340843999244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127827) (lf 94568939520044) (lf 6107127827) (lf 6107127827)) (node (lf 1126004372998078618) (lf 9297978760649094119464) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 1004403883113906214) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 9002956945263654748180) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 107215269249088) (lf 1319069) (lf 1319069)) (node (lf 14564253893) (lf 9298140892434703007788) (lf 14564253893) (lf 14564253893)) (node (lf 7584210991) (lf 122607895019576) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 1099005860212703268) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 120960775323736) (lf 1188959098322862084)) (node (lf 11068316684945203691532) (lf 1135001672419213328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7852466245) (lf 138546787385422) (lf 7852466245) (lf 7852466245)) (node (lf 141303956283609) (lf 7231754255613330292744) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 9002956971651933814852) (lf 12013756563)) (node (lf 65424633258007) (lf 7896044218846057807900) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832853149) (lf 14966489108) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 801722100888141844) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 878307492130979886) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 8043744278822639026216) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 12819300408) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 93462515236900) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 1135014321366990912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143113) (lf 7896071250339426730030) (lf 15638143113) (lf 15638143113)) (node (lf 7718199347) (lf 122608834625596) (lf 7718199347) (lf 7718199347)) (node (lf 3457359) (lf 7969822193439333613606) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 8117513241818613563434) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1135026965952036954) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832722061) (lf 100063075106870) (lf 14832722061) (lf 14832722061)) (node (lf 1024117) (lf 1004423676336767044) (lf 1024117) (lf 1024117))) (node (node (lf 13624500363) (lf 102265520603152) (lf 7969876243231931924530) (lf 13624500363)) (node (lf 1071961176664227982) (lf 105560632983568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 14966390792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266907) (lf 107761266884616) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 92365419733032) (lf 8560280157574954451026) (lf 12282159239)) (node (lf 4362543145) (lf 1134992876326748188) (lf 4362543145) (lf 4362543145)) (node (lf 1925349) (lf 122606686879780) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 120956211920916) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 963877534855512118) (lf 270359) (lf 270359)) (node (lf 11806492703664705568800) (lf 7084369473998944649260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266859) (lf 14764728412) (lf 8255266859) (lf 8255266859)) (node (lf 3326251) (lf 990889780730806308) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 129754720993336) (lf 1409392645)) (node (lf 58827026571307) (lf 837755296490422288) (lf 58827026571307) (lf 58827026571307)) (node (lf 12322920488879339913230) (lf 1135009369001164858) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 1004418179181199434) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 138549404860432) (lf 8117513249515194957880) (lf 1171471)) (node (lf 3825623061) (lf 756690504540028956) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 1044909887320743944) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 8560280116893024223240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302433935496) (lf 837764093187670060) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064487979) (lf 783718699374067752) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 118753631862820) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 972858889278554132) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 981891933633462330) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 864785693971841068) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 891817741525762098) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 1044942872669356068) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 129755526299716) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 1116985074618007568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973368901) (lf 9298140903429819285568) (lf 5973368901) (lf 5973368901)) (node (lf 66527500640313) (lf 990910671653404760) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784716) (lf 878304192388087836) (lf 1044953867785797692) (lf 1224996691971784716)) (node (lf 7852236821) (lf 9150359765465805717532) (lf 7852236821) (lf 7852236821)) (node (lf 1810525) (lf 945832893937762316) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 108861046964236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 1116987273641295907) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026797) (lf 837761897184313384) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 1004418176765280294) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 9003056024455457079316) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 981891934036115520) (lf 303139) (lf 303139)) (node (lf 1908935) (lf 1116987273641852972) (lf 1908935) (lf 1908935)) (node (lf 131407344877742) (lf 891813887665029176) (lf 131407344877742) (lf 131407344877742)) (node (lf 3162439) (lf 101166210285606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 107214866432035) (lf 127558113624156) (lf 1122439)) (node (lf 129753983303820) (lf 95665028186128) (lf 129753983303820) (lf 129753983303820)) (node (lf 6241689621) (lf 1117010363386036310) (lf 6241689621) (lf 6241689621)) (node (lf 136905641107641) (lf 7748299118475156291592) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946329107) (lf 774711505823563816) (lf 8560280149878373056580) (lf 1946329107)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 860288693830090772) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 972858889278357524) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 981877084186689576) (lf 8389107757) (lf 8389107757)) (node (lf 62129454243881) (lf 1826876) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522847) (lf 12348489764) (lf 3522847) (lf 3522847))) (node (node (lf 127005338443943) (lf 13087014990) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081278475) (lf 9298023799943902789678) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662515) (lf 118753631862844) (lf 16443662515) (lf 16443662515)) (node (lf 3227987) (lf 7748515307749944885286) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 107764085456946) (lf 1597573)) (node (lf 10920940896786378440712) (lf 136352529055840) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1613965) (lf 1135007169977909302) (lf 1613965) (lf 1613965)) (node (lf 1135043461982863588) (lf 1099000917779185732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559941) (lf 105557613084688) (lf 9003056040948131495986) (lf 15944059559941)) (node (lf 7717969971) (lf 1135024762163740688) (lf 7717969971) (lf 7717969971)) (node (lf 9076798001593970114710) (lf 105012487749640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 127552476479496) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416376981) (lf 1116985074618007587) (lf 9003002018643323879512) (lf 12416376981)) (node (lf 106115288719529) (lf 6862963506918730334248) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 801722101559345172) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 107214598307894) (lf 221199) (lf 221199)) (node (lf 140750441922720) (lf 9297978762848117375020) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906726059) (lf 15839256684) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 972878680487821348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 14093533244) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 85769423388688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5839151123) (lf 105559559356480) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 756690503801831452) (lf 9002983986652628320312) (lf 5301739535)) (node (lf 7852236851) (lf 756690506821730332) (lf 7852236851) (lf 7852236851)) (node (lf 67626072629275) (lf 666609717040283660) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 747674506507878412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320429704) (lf 864785690951942188) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 94902964506261946789871642) (lf 9150368779262130241576) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 127550328922148) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7969876226739257507860) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627507527822) (lf 107214866874426) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 1116987273641574444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980484325) (lf 1004421476105519154) (lf 16980484325) (lf 16980484325)) (node (lf 3408193) (lf 990907372917112868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 120959567364166) (lf 13355835527)) (node (lf 59926403964965) (lf 837764092583575568) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852499027) (lf 1116998268758130752) (lf 7852499027) (lf 7852499027)) (node (lf 113643491687329514818043960) (lf 1099000919121363032) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1543675923) (lf 107212853329948) (lf 7748524331441874059332) (lf 1543675923)) (node (lf 11363716799950966112276) (lf 7895990175650529263644) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8389369947) (lf 990868890211549196) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 120955675049996) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 1135001672419401772) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 8043645199630836695080) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 1099000915765919782) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 828753594659684388) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 107215269396544) (lf 1400995) (lf 1400995)) (node (lf 1777861) (lf 819750796135940142) (lf 1777861) (lf 1777861)) (node (lf 1657395039200723052) (lf 1004421476508172344) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293511) (lf 118758396592166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885787659) (lf 13087014947) (lf 134155988795496) (lf 2885787659)) (node (lf 1433647) (lf 963870381587218448) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711205908) (lf 1135043453861691488) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 9445854497302812360888) (lf 74770817515528) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 819747502097350696) (lf 9003074065242245660740) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 864776896805077020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 91269397528596) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 95663954616366) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 1116985074618466344) (lf 516155) (lf 516155)) (node (lf 13282196222757368004648) (lf 13289119814) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 13556596772) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707362447522) (lf 138551552344142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 963865985285799982) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 127556167467068) (lf 16846315699) (lf 16846315699)) (node (lf 3424597) (lf 8560262118987189125158) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 129754318340146) (lf 1204363)) (node (lf 101166412513416) (lf 138549404860528) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611397) (lf 864793389479493690) (lf 15906611397) (lf 15906611397)) (node (lf 138555110105316) (lf 1004421477447696454) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9887652997285959254020) (lf 117660831105040) (lf 1044936275599523896) (lf 9887652997285959254020)) (node (lf 133603213598867) (lf 138546787385360) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 1004411577682149384) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 7231952413996934955016) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458901) (lf 1134999476013858856) (lf 12416458901) (lf 12416458901)) (node (lf 136901614297257) (lf 8043555127638289121320) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 14965768228) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 9002812830075578630164) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 837764095133827116) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 16375513183) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 1098979471933243428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 15838576700) (lf 10000375941)) (node (lf 102815948431499) (lf 783718697226534928) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953375891) (lf 8043744292016778559552) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 972892974609006674) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 774704902311346204) (lf 945863679390810172) (lf 5301985295)) (node (lf 4094107685) (lf 6715389547731715719196) (lf 4094107685) (lf 4094107685)) (node (lf 121510733439179) (lf 12818939916) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 1044912086343516172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378251) (lf 963877534184423468) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 7896026211044618059816) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 134155384815652) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 7969939277134040809492) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 1135014320964337722) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 9150548925446248644652) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 1098997064119549988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 120960372670546) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 981879282806915088) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852417045) (lf 117654187327566) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554777) (lf 1062977062656868447) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10403094675) (lf 107212853477404) (lf 8117477227315245695044) (lf 10403094675)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 105013292859412) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 990868890009960460) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 837765199141748782) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 9298023796645367906344) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 882798991828877354) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 990883183660941348) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 1116998271643877440) (lf 1368103) (lf 1368103)) (node (lf 14564237449) (lf 837765195719196718) (lf 14564237449) (lf 14564237449)) (node (lf 7986896979) (lf 107764957872188) (lf 7986896979) (lf 7986896979)) (node (lf 3260747) (lf 134151559610406) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597722763) (lf 92369915805712) (lf 8117396152626348228658) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 864793387331960848) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 1004379691844468744) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 91268592222216) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5838659591) (lf 864783498371137576) (lf 9003074066341757288518) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 85768350056476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 1004418175557320724) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 97866467393556) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 1116988376039227438) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 9298275998224501112872) (lf 1564859) (lf 1564859)) (node (lf 136904835899561) (lf 14966931530) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 15570108452) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 117660831318102) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 1116988373153480750) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121131123) (lf 891820484734795844) (lf 8121131123) (lf 8121131123)) (node (lf 3178841) (lf 107763548586026) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 828755793951522858) (lf 90117)) (node (lf 57728185999399) (lf 119859854573658) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463941) (lf 9150449851752004452406) (lf 15906463941) (lf 15906463941)) (node (lf 8121131109) (lf 972885278027612228) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 107214061027344) (lf 990889780730888242) (lf 13624270987)) (node (lf 855780147877691534) (lf 963875879145439248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 1004393985495842824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 97865662087176) (lf 8389615675) (lf 8389615675))) (node (node (lf 1761431) (lf 981877088682983464) (lf 8117540285406610391122) (lf 1761431)) (node (lf 35737953558569) (lf 1116978477548699676) (lf 35737953558569) (lf 35737953558569)) (node (lf 942115) (lf 1062930883168428052) (lf 942115) (lf 942115)) (node (lf 1827007) (lf 111060607123476) (lf 1827007) (lf 1827007))) (node (node (lf 990878240020267148) (lf 864791194952532022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 7895990184446622285868) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 14496292952) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 882803388063301668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 118759604551736) (lf 1409359877)) (node (lf 1400875) (lf 774704900767711248) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 9298122885732774887482) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896983) (lf 1098987173548294214) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246853) (lf 10939662352) (lf 9002893914660080746552) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 6715371533333206204444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 990896930509520904) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019293) (lf 9002893888271801679880) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416458889) (lf 878301994438541356) (lf 12416458889) (lf 12416458889)) (node (lf 16711622825) (lf 6715398561528040243240) (lf 16711622825) (lf 16711622825)) (node (lf 8929278100447367282850) (lf 122608834625572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634752) (lf 9002839851673342902292) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1826977) (lf 102265520767034) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 7896071249239915102252) (lf 1663171) (lf 1663171)) (node (lf 62129722662957) (lf 122607492366386) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359035) (lf 945863679390810148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 118760409858116) (lf 4764803079)) (node (lf 8633913991695816810658) (lf 981877083783626768) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970752647314) (lf 981890278326222912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 1062964968028889170) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 819744752848519196) (lf 990907372917112892) (lf 10035172900632860393480)) (node (lf 7852204053) (lf 8043555121041219354652) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029675162) (lf 882782499154460684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 101164465455116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 107213927219244) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998013082) (lf 7084387486198430908456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 122606687060006) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 8117540251321749930004) (lf 3195149) (lf 3195149))) (node (node (lf 12953329821) (lf 963875884313002048) (lf 12953329821) (lf 12953329821)) (node (lf 15637995717) (lf 94565516967980) (lf 15637995717) (lf 15637995717)) (node (lf 7449731119) (lf 882810542673657912) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 1099008059235991588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 127557845188696) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 837765192095219728) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973254165) (lf 1135043453861691470) (lf 5973254165) (lf 5973254165)) (node (lf 141303956283577) (lf 666607514057605128) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 8117540277710028996676) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 837755299040804892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 860285395295158292) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 81367887282196) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 95668451000366) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 963862685677174824) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 14966784056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 990885382684229668) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 117660831105102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874094915720) (lf 864786792409727022) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577896691) (lf 115461539381308) (lf 16577896691) (lf 16577896691)) (node (lf 3490127) (lf 8560118003799113007142) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 9003001993354556440618) (lf 1106053)) (node (lf 57727112224777) (lf 10939662432) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906463885) (lf 1116992771199860790) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028083) (lf 1044942872669577284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 107214866432016) (lf 9002893911361545863218) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1116998268757737488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 860285394489851912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266875) (lf 115457848393736) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642887) (lf 107213658783784) (lf 9003002015344788996178) (lf 14429642887)) (node (lf 8120705081) (lf 9298275991627431346204) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 1564708) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 127553281785876) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 981884785264377910) (lf 270351) (lf 270351)) (node (lf 106115624272032) (lf 819749696624312364) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181262891) (lf 14967079004) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 1044932977064558628) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 134152767569976) (lf 2483134469)) (node (lf 32438747488267) (lf 864776894657298448) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 972888576562495562) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 138551552344080) (lf 9002956965054864048184) (lf 1140973579)) (node (lf 7852204083) (lf 7895963154052764991516) (lf 7852204083) (lf 7852204083)) (node (lf 67626206978123) (lf 1062954524547579912) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 666609713080860684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972865490509791368) (lf 878304193461829676) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 32439015923739) (lf 7895990182247599030312) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 122610042732580) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1044916484390223892) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 102265520914490) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 9150449846254446313516) (lf 1613957) (lf 1613957)) (node (lf 16980484331) (lf 891810589130145842) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 1062957271447273508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 134153572876356) (lf 11208302727)) (node (lf 1417261) (lf 1134999473395925008) (lf 1417261) (lf 1417261)) (node (lf 7852466259) (lf 105560633245760) (lf 7852466259) (lf 7852466259)) (node (lf 113643749955258445950943320) (lf 1004423677678944344) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971784712) (lf 864780749122306076) (lf 1098997064119550012) (lf 1224996691971784712)) (node (lf 7852040213) (lf 9297933718055750565916) (lf 7852040213) (lf 7852040213)) (node (lf 6510321755) (lf 1004418175020449804) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606910172) (lf 111060070252556) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 1116999921515298860) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 9150422822457658785832) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1004421475300212774) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 765703198936973348) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 105559559241763) (lf 319523) (lf 319523)) (node (lf 1630345) (lf 1135001672419770412) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 1004411580903374904) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 11140562982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342520453) (lf 107215269134371) (lf 129757136912476) (lf 11342520453)) (node (lf 129753983303820) (lf 1116988373152940048) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852498965) (lf 1135026961187078234) (lf 7852498965) (lf 7852498965)) (node (lf 141303956185273) (lf 747672307484622856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 237589) (lf 774711499381112872) (lf 9003002007648207601732) (lf 237589)) (node (lf 135802102669491) (lf 864776895597117468) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 105013293056020) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 990873288056274964) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 981880387217866798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 981877085260431400) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642341) (lf 13154902084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 491556) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 10939662414) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 95663954706478) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 122610042732604) (lf 16577880275) (lf 16577880275)) (node (lf 3277139) (lf 7969876236634862157862) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 118759201898546) (lf 1138823)) (node (lf 101716168335497) (lf 138549404860512) (lf 101716168335497) (lf 101716168335497)) (node (lf 1941725) (lf 864793388271534138) (lf 1941725) (lf 1941725)) (node (lf 138555110105330) (lf 909835982755938374) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 24740152582149) (lf 107215269134352) (lf 882806686598266936) (lf 24740152582149)) (node (lf 63225878437907) (lf 1135026961187029008) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777753) (lf 122604673794056) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 129751499767816) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563860629) (lf 1116985077504344104) (lf 9003056061838852423768) (lf 14563860629)) (node (lf 12953526455) (lf 7084324435803647606824) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 105015708942372) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 7231925398996240449556) (lf 8658034785) (lf 8658034785))) (node (node (lf 778267) (lf 100066497790006) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 7084387488397454164012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 15838576735) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 990893079265738788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 14496235580) (lf 4630814725)) (node (lf 102816082665643) (lf 1116978477548142608) (lf 102816082665643) (lf 102816082665643)) (node (lf 7718264915) (lf 105560633098304) (lf 7718264915) (lf 7718264915)) (node (lf 16577880279) (lf 1044946171204460618) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 878294296783290396) (lf 9003002001051137835064) (lf 3154239499)) (node (lf 3422855189) (lf 9150341751067296202780) (lf 3422855189) (lf 3422855189)) (node (lf 104575551798932480008470554) (lf 76972189581324) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 9395535884) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 972878685320413320) (lf 878307491996762156) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 94905178124558541550665770) (lf 9297942731852075089960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693605) (lf 129749620613156) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8117450179329202356244) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1116994973108994106) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1135001672419491884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 990896933328093234) (lf 15906676909) (lf 15906676909)) (node (lf 3440961) (lf 1098993765584617508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 129755660517446) (lf 11208417415)) (node (lf 33538124898317) (lf 864785690750451728) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241804309) (lf 1135012667536048192) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445145505848) (lf 1044956066809110620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422740499) (lf 963877533110681628) (lf 7969885260326791331908) (lf 3422740499)) (node (lf 11363716799950563344404) (lf 783712103512260636) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 6241869853) (lf 1004423672578670604) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 127552744914956) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 1135014320024813612) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 864783493874843688) (lf 8389107771) (lf 8389107771)) (node (lf 16577798375) (lf 12819185706) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 91263491948580) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 105564055928896) (lf 1466531) (lf 1466531)) (node (lf 1908933) (lf 9150404811357684154414) (lf 1908933) (lf 1908933)) (node (lf 1657395039200723048) (lf 990893079467360312) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162443) (lf 120957419880486) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033271307) (lf 136352529055779) (lf 134156257230956) (lf 5033271307)) (node (lf 25841409253391) (lf 100062001020944) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262308438036) (lf 1135043453861691504) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 9445854497302812229816) (lf 882780298319003656) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 878301994170105896) (lf 8117513257211776352326) (lf 1237015)) (node (lf 9076653869361651925158) (lf 864776897878818844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 6567788569145960087572) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 107214061436974) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 1134999473396383784) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 14966898758) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 14093533220) (lf 3326245) (lf 3326245))) (node (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 95665028595758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 129755190755388) (lf 16309182643) (lf 16309182643)) (node (lf 3408215) (lf 8560280133385698639910) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 134152364916786) (lf 1597579)) (node (lf 127555698237606) (lf 138551552344176) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832672909) (lf 864793390553235514) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 990900776048754758) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997286160605188) (lf 119857706909712) (lf 1098979471933276216) (lf 9887652997286160605188)) (node (lf 837769598262853778) (lf 138546787516432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967257) (lf 909801897895477256) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 8560117987306438590472) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563942549) (lf 1134999473396146216) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 774711501327269928) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 107764957872164) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 7231952420594004721684) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 837764096207568940) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 16376389748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 107756703416356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 16375513148) (lf 13221666949)) (node (lf 129205167038635) (lf 819747494782369808) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 963875879816708160) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 1004421478253002834) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 878296495806578716) (lf 972885277557686332) (lf 11745222795)) (node (lf 4094107669) (lf 6862963500321660567580) (lf 4094107669) (lf 4094107669)) (node (lf 138003407855819) (lf 14966423564) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 1062926485121433612) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 981879287706239020) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 819747497601056808) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 12819152934) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 8117513229723985657876) (lf 3227913) (lf 3227913))) (node (node (lf 4362346513) (lf 105558351282211) (lf 4362346513) (lf 4362346513)) (node (lf 14430036103) (lf 9298122878036193493036) (lf 14430036103) (lf 14430036103)) (node (lf 7584211051) (lf 1098983324385181746) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 1044956066809085988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3408255) (lf 127557442535506) (lf 1122313)) (node (lf 59927477723173) (lf 94564442800144) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241853509) (lf 119853210615886) (lf 6241853509) (lf 6241853509)) (node (lf 136905775554745) (lf 5460866824533992112136) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 89620667564060) (lf 7969939303522319876164) (lf 12013707411)) (node (lf 31339772796951) (lf 6863008536317934354460) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 122605478903828) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 7969876222341210996748) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069837) (lf 864786790262095907) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362575917) (lf 92365419823144) (lf 4362575917) (lf 4362575917)) (node (lf 16040911015) (lf 891817740988891178) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1044926379994693668) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 1116998268757762112) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908953) (lf 9150422825756193669166) (lf 1908953) (lf 1908953)) (node (lf 7986896947) (lf 107758515421244) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 801731997163995174) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10403029131) (lf 107213658325008) (lf 9002839868166017318962) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 102261024309264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254355) (lf 666607518017028104) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 6789149491433807593480) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 878307491728326696) (lf 8117513259410799607882) (lf 5838921751)) (node (lf 1515577) (lf 1116978477548552220) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 972858889748545556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 101165002326036) (lf 2023647) (lf 2023647))) (node (node (lf 720662262378037388) (lf 1116999921649516590) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564855) (lf 6715398563727063498796) (lf 1564855) (lf 1564855)) (node (lf 16712016041) (lf 14094426194) (lf 16712016041) (lf 16712016041)) (node (lf 3309863) (lf 15838576676) (lf 3309863) (lf 3309863))) (node (node (lf 31338833174565) (lf 1117010368419266646) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663173) (lf 1135002771931398190) (lf 1663173) (lf 1663173)) (node (lf 8389566579) (lf 1004411581708681284) (lf 8389566579) (lf 8389566579)) (node (lf 3277145) (lf 118758665027626) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 990885382684377130) (lf 548869)) (node (lf 57727112241161) (lf 1117012567442522202) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 100062001217590) (lf 13624713357) (lf 13624713357)) (node (lf 991349) (lf 1004421477313478724) (lf 991349) (lf 991349))) (node (node (lf 11476885643) (lf 100066497314832) (lf 1044932977064640562) (lf 11476885643)) (node (lf 1071961176664260774) (lf 981890277923356688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 860280996443275272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332443) (lf 101164197019656) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 92365419511843) (lf 8560262143176444936274) (lf 12282159251)) (node (lf 66524816023607) (lf 1134992876326617116) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 1098983322371915796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 115458653700116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489035404) (lf 878307492667850806) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268288241696) (lf 783720899605282860) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 14967046232) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 945853783786012708) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 120958627840056) (lf 2483101701)) (node (lf 32438747504683) (lf 783712100156669968) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339946054) (lf 9150566947541339553850) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896951) (lf 1099000917913403462) (lf 7986896951) (lf 7986896951))) (node (node (lf 11611119757) (lf 13087146000) (lf 7969903268128231079992) (lf 11611119757)) (node (lf 4094107699) (lf 6862945485923151052828) (lf 4094107699) (lf 4094107699)) (node (lf 2040025) (lf 990866691188293640) (lf 2040025) (lf 2040025)) (node (lf 68727732019261) (lf 8117513223126915891208) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14564139169) (lf 837764092583575587) (lf 14564139169) (lf 14564139169)) (node (lf 1116998273120780456) (lf 6862972514117985091624) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876069) (lf 111057050353700) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 882786895388966932) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 107214866595898) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 8043645201829859950636) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 882810542271004722) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 972885277557686308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 120959433146436) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 92365419511824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 981890279399964736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 878301993364799516) (lf 1098993765584617532) (lf 10035172900632860393480)) (node (lf 4093943829) (lf 774704904257503260) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029609626) (lf 891789698409218060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 9395732492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 94568939651116) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 7896044225443127574568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 9002983966861419020308) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 963877535526600768) (lf 1581217) (lf 1581217)) (node (lf 13356277897) (lf 1116987273641721900) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 882806688410271800) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 765703200144965670) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292462395396) (lf 107212852977692) (lf 129756868477016) (lf 1188972292462395396)) (node (lf 11611226252) (lf 864786790262095888) (lf 11611226252) (lf 11611226252)) (node (lf 7852466197) (lf 981902372954128470) (lf 7852466197) (lf 7852466197)) (node (lf 136905641238745) (lf 81372987424776) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 8560262135479863541828) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 837755300114546716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 801722103908155412) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 107214061289518) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 963862686750916648) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 1564732) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 1044928579017981988) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 119859854393422) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 864786793483468846) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 122609640030268) (lf 16846332147) (lf 16846332147)) (node (lf 3539279) (lf 1044926379994873894) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 101167015591986) (lf 1138821)) (node (lf 57728185999369) (lf 13087146080) (lf 57728185999369) (lf 57728185999369)) (node (lf 1810629) (lf 1135007169977778230) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 1062957271447494724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 105557411520528) (lf 9002983983354093436978) (lf 1155085)) (node (lf 1466419) (lf 1135012667535654928) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1004400582565707784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 118756383326216) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 92369916395560) (lf 9003056058540317540434) (lf 14429905047)) (node (lf 8120639529) (lf 6420241649148895789096) (lf 8120639529) (lf 8120639529)) (node (lf 1876163) (lf 1826852) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 129752305074196) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 981891933365026870) (lf 778273) (lf 778273)) (node (lf 140750441922744) (lf 819749697698054188) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 15570821224) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 1098976173398310948) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 13153894460) (lf 4630618117)) (node (lf 58827831894059) (lf 85767141687312) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 963875879145553984) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1004421477716131914) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 756690501989851164) (lf 8117540271112959230008) (lf 1140973575)) (node (lf 4094058533) (lf 8043537106642709839900) (lf 4094058533) (lf 4094058533)) (node (lf 51133398212635) (lf 1062924286098661384) (lf 51133398212635) (lf 51133398212635)) (node (lf 68726792364093) (lf 81373255860236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 972878685320429716) (lf 864785690750451747) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 67623924949035) (lf 8043564134837543878696) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 120952655151140) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 1098959680723976212) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 107214866743354) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1004411580500721714) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 1098986069003108388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 111063962566726) (lf 13355786375)) (node (lf 33538124898341) (lf 783720896249823248) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973368853) (lf 1116998268757999680) (lf 5973368853) (lf 5973368853)) (node (lf 113643749955258445950943288) (lf 1062968266563772504) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971768328) (lf 878307490923020316) (lf 1098999263142838332) (lf 1224996691971768328)) (node (lf 11363464596172407341076) (lf 7084333436405832597532) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 68725987057755) (lf 972854491702034444) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 115458116829196) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627475) (lf 1135001672419213347) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 864783492666884136) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798631) (lf 1044926379995160614) (lf 7986798631) (lf 7986798631)) (node (lf 3440913) (lf 11140382756) (lf 3440913) (lf 3440913))) (node (node (lf 352291) (lf 105564055797824) (lf 352291) (lf 352291)) (node (lf 15638143175) (lf 9298276000423524368428) (lf 15638143175) (lf 15638143175)) (node (lf 13577380161132323242088) (lf 1004418177973239864) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 107763280150566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 117660831105059) (lf 134155183489116) (lf 1122437)) (node (lf 129753983303820) (lf 1135002771930857488) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852302357) (lf 136347495825504) (lf 7852302357) (lf 7852302357)) (node (lf 136904835801273) (lf 9127100424) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312403) (lf 878296496611885096) (lf 8707908145663846449220) (lf 10537312403)) (node (lf 101717107859607) (lf 7896071240443822080028) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 122605479100436) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1044916484390027284) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 95663954444323) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570745373) (lf 9150566937645734903848) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454227497) (lf 13154115652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195173) (lf 13153894436) (lf 3195173) (lf 3195173))) (node (node (lf 100617059360903) (lf 13087146062) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 1116988373153202222) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 120959097602108) (lf 16577880243) (lf 16577880243)) (node (lf 3293523) (lf 9002893904764476096550) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 120958225186866) (lf 1204359)) (node (lf 128105521160359) (lf 138551552344160) (lf 128105521160359) (lf 128105521160359)) (node (lf 1810573) (lf 7896071256936496496698) (lf 1810573) (lf 1810573)) (node (lf 136355885498596) (lf 1004418178912763974) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 24740957921293) (lf 10939383824) (lf 972878680487854136) (lf 24740957921293)) (node (lf 102816619585683) (lf 7516979216) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288983) (lf 882810539452432392) (lf 6510288983) (lf 6510288983)) (node (lf 16980598971) (lf 134149546344456) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376969) (lf 1116985074618228776) (lf 9003056064037875679324) (lf 12416376969)) (node (lf 136902151184567) (lf 774711500119310376) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 122607894986788) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 7969795161945964691476) (lf 8658034753) (lf 8658034753))) (node (node (lf 516111) (lf 107214598438966) (lf 516111) (lf 516111)) (node (lf 1597507) (lf 7896044227642150830124) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 15839518828) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 1044936275599491108) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 14764703804) (lf 9463472261)) (node (lf 96218878664843) (lf 1134992876326060048) (lf 96218878664843) (lf 96218878664843)) (node (lf 63227757748243) (lf 1116998268757852224) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 1062960569982378058) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 774704900767768604) (lf 9003056044246666379320) (lf 5301723147)) (node (lf 7852154917) (lf 9297915703657241051164) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825608357357961242) (lf 122604942032908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 882782497342259212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 94568939372588) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 6863008542915004121128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 129757338239012) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 1116999922454822970) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 963864884700430380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484269) (lf 990889780932476978) (lf 16980484269) (lf 16980484269)) (node (lf 3473729) (lf 990910671452045348) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 118760812511306) (lf 13355901063)) (node (lf 59927477723179) (lf 94563234840592) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852417093) (lf 9298276011418640646208) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955257345633878072) (lf 1062970465587028060) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 7748542345840383574084) (lf 5570453523)) (node (lf 11363716799950965997588) (lf 783712104586002460) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 68725718605853) (lf 1044912086343999500) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 129751768203276) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 819750800632234030) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 864783494948585512) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 11409285162) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 882796790993436708) (lf 3375389) (lf 3375389))) (node (node (lf 3020234789) (lf 107215269527616) (lf 3020234789) (lf 3020234789)) (node (lf 1613961) (lf 7084387489496965791790) (lf 1613961) (lf 1613961)) (node (lf 1657395039200706664) (lf 1004423675531460664) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195211) (lf 127554489745446) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2885902347) (lf 89620666875920) (lf 828760191998033970) (lf 2885902347)) (node (lf 61026049810471) (lf 100063074762768) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308438262711091220) (lf 860264503768612872) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 9187586568371679461560) (lf 990866690986508296) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3691175955) (lf 837761900606865448) (lf 9002956972751445442630) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 9150449837458353291292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695256) (lf 909808494965243924) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 747678906030800916) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 95668451278894) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 1116985074618597416) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 13557555274) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 14496235556) (lf 3162407) (lf 3162407))) (node (node (lf 8486322021408760414342) (lf 117660831187030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 1116988373153349678) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 134155384815676) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 101166478721066) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 12348522552) (lf 1597587)) (node (lf 127554691580040) (lf 1135043456478969976) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906414733) (lf 9150449853951027707962) (lf 15906414733) (lf 15906414733)) (node (lf 8121147495) (lf 1044943972181205062) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049483) (lf 119859854393360) (lf 7748515317645549535288) (lf 95118293049483)) (node (lf 1089973376620322978) (lf 1135043453861691408) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248956297302) (lf 945860934235734024) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846250171) (lf 1044909887320457224) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416360585) (lf 1135014319756378152) (lf 12416360585) (lf 12416360585)) (node (lf 12953526441) (lf 774711502401011752) (lf 12953526441) (lf 12953526441)) (node (lf 1925283) (lf 107758515421220) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 7748461254658811691028) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 9150422824656682041388) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 860288695843356722) (lf 1941613) (lf 1941613)) (node (lf 3473719) (lf 120952453562404) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3408249) (lf 108864805060676) (lf 1105927)) (node (lf 102816082649227) (lf 837761893560287248) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 963875880890449984) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 783712100156727324) (lf 990899676335603772) (lf 11745222791)) (node (lf 7852236857) (lf 7084324429206577840156) (lf 7852236857) (lf 7852236857)) (node (lf 120410684874907) (lf 860288693293219852) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 6272640659568023879692) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 981879282807103532) (lf 6107144219) (lf 6107144219)) (node (lf 855786745484361882) (lf 819747498674798632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 14966636582) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 8560235087493820203028) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 105564055650368) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 981879283209945132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 1099000916571226162) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 1098999263142838308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3441023) (lf 129756465823826) (lf 22541129293831)) (node (lf 59926403915789) (lf 94565516541968) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499033) (lf 7516979278) (lf 7852499033) (lf 7852499033)) (node (lf 136905775456441) (lf 630578717038575624) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 107212853608476) (lf 8117513256112264724548) (lf 14161191059)) (node (lf 30239992635415) (lf 819740901605031964) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 1004393986301149204) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 8707908114877520871436) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 864786796906020910) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 92366493564968) (lf 4362575901) (lf 4362575901)) (node (lf 16577781959) (lf 12819251250) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 11408850980) (lf 3522845) (lf 3522845))) (node (node (lf 30239724199943) (lf 1116999922857476160) (lf 30239724199943) (lf 30239724199943)) (node (lf 1777801) (lf 9297996778346138517550) (lf 1777801) (lf 1777801)) (node (lf 8255332435) (lf 122608700391484) (lf 8255332435) (lf 8255332435)) (node (lf 3359055) (lf 828753594928267302) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476770955) (lf 94568939094032) (lf 882803388063383602) (lf 11476770955)) (node (lf 96218744414351) (lf 1116994970222805008) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 1004384089891045384) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615731) (lf 747672308961034248) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237139) (lf 107213658636328) (lf 9002956974950468698186) (lf 1237139)) (node (lf 4362543159) (lf 981870487116922908) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450662432) (lf 1004421474092253204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 9932603412) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 1135002774548742190) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 6862972516317008347180) (lf 1564847) (lf 1564847)) (node (lf 1117020816129425576) (lf 14966997074) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326247) (lf 16375513124) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810635) (lf 9298276001523035996206) (lf 1810635) (lf 1810635)) (node (lf 8389566579) (lf 909834883244310596) (lf 8389566579) (lf 8389566579)) (node (lf 3359067) (lf 120957688315946) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 1098971775351881770) (lf 90119)) (node (lf 31338833158153) (lf 1135026963804553306) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611403) (lf 963870383332311094) (lf 15906611403) (lf 15906611403)) (node (lf 8389566565) (lf 990899676537126980) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624369291) (lf 107214597963792) (lf 1098976173398392882) (lf 13624369291)) (node (lf 1071961176664260750) (lf 105559559241744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 12818907144) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255332411) (lf 9127297032) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 92369916264488) (lf 9002984000946279481426) (lf 14429642899)) (node (lf 66524279136297) (lf 1116978477548830748) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 1099000914557960212) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 118757188632596) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 107214598160438) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 9150368781461153497132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 14765514844) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 972875381952888868) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 127555697705016) (lf 4630585349)) (node (lf 25841543503883) (lf 819740897712504848) (lf 25841543503883) (lf 25841543503883)) (node (lf 12322920488879339945998) (lf 1135009369001033786) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 945866978798223434) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907278172292) (lf 136352529055760) (lf 7969939296925250109496) (lf 774704907278172292)) (node (lf 3825623077) (lf 7084306414808068325404) (lf 3825623077) (lf 3825623077)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 9002956938666584981512) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14564139145) (lf 837764099630121004) (lf 14564139145) (lf 14564139145)) (node (lf 1531963) (lf 7084333443002902364200) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 122609640030244) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 945837291111677972) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 963877535123947578) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 864785692898099244) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 882803389875388466) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 990899676335603748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 127556503011396) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 92366493253648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6241853523) (lf 9150566950839874437184) (lf 6241853523) (lf 6241853523)) (node (lf 66528305946681) (lf 1099000918718709842) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224988445433233416) (lf 837759151358033948) (lf 990910671452045372) (lf 1224988445433233416)) (node (lf 7852236837) (lf 774704905331245084) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956382669815962) (lf 909804096918732812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 107761535320076) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361547) (lf 107213927350316) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 837761896110571560) (lf 4362575931) (lf 4362575931)) (node (lf 7986815079) (lf 1004411579695415334) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 9003001981259928535060) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 981890282822516800) (lf 1335331) (lf 1335331)) (node (lf 1777863) (lf 1135001672419639340) (lf 1777863) (lf 1777863)) (node (lf 16040911023) (lf 1004410481391730744) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 8560054953404329705510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520455) (lf 92369916026920) (lf 134154915053656) (lf 11342520455)) (node (lf 15839109290) (lf 95663954444304) (lf 15839109290) (lf 15839109290)) (node (lf 7852499013) (lf 1135024762163822678) (lf 7852499013) (lf 7852499013)) (node (lf 136905641238713) (lf 7231790284410349322248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220629) (lf 774711497837576227) (lf 9002983993249698086980) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 1004400583371014164) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 945837291111481364) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 963865988708352046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 9150548923247225389096) (lf 4094009373) (lf 4094009373)) (node (lf 66528037642343) (lf 778300) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 11945787428) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 10939531342) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 9150449847353957941294) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 118760074313788) (lf 16443662547) (lf 16443662547)) (node (lf 3195219) (lf 1098969576328626214) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 11945869362) (lf 1204357)) (node (lf 10920940896786378440740) (lf 136350381572192) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1941701) (lf 1116992771199991862) (lf 1941701) (lf 1941701)) (node (lf 1135043461982863588) (lf 1098986074036666436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 105564055535632) (lf 9003001997752602951730) (lf 15944059559947)) (node (lf 3959873587) (lf 6443089936) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 860288693024784392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 120955406614536) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659209) (lf 107213658914856) (lf 8560280160873489334360) (lf 10134659209)) (node (lf 66524816023593) (lf 6715389554328785485864) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 134150351650836) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 100066497658934) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 9150404810258172526636) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 15571083368) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 101159096746020) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 13556596796) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 85768349646864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718232147) (lf 981890277923471424) (lf 7718232147) (lf 7718232147)) (node (lf 16712130775) (lf 990902975072010314) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 756694358065217564) (lf 8560262128882793775160) (lf 3154255887)) (node (lf 4094058517) (lf 756690505747988508) (lf 4094058517) (lf 4094058517)) (node (lf 67626072694859) (lf 1098983321566609416) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 7748299120674179547148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 972878684649324680) (lf 864785697394393132) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 67623924883483) (lf 783718700582027304) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852630117) (lf 122610311200804) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 102265521045562) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 94564443078700) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726061) (lf 945860937054306354) (lf 15906726061) (lf 15906726061)) (node (lf 3375425) (lf 972892974139195428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 118760544075846) (lf 11208351879)) (node (lf 24741897609229) (lf 819749693805658128) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241804357) (lf 1135012667535917120) (lf 6241804357) (lf 6241804357)) (node (lf 113643749955258445950812216) (lf 1062972122102333528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1204243) (lf 89620667285532) (lf 1099005860212703292) (lf 1204243)) (node (lf 11363716799950966112292) (lf 783712102304301084) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53332555816989) (lf 1004421473555382284) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204256988) (lf 118756651761676) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698111123) (lf 1135001675037114412) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 7896071247040891846696) (lf 4094124077) (lf 4094124077)) (node (lf 6912794663) (lf 1062972118746890278) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 801731996492808228) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 105559559266368) (lf 1368227) (lf 1368227)) (node (lf 15637995657) (lf 7084369475098456277038) (lf 15637995657) (lf 15637995657)) (node (lf 1657386792662171752) (lf 972878680957845560) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260743) (lf 115459861659686) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384585) (lf 119859854393379) (lf 129757942218856) (lf 1384585)) (node (lf 15839109260) (lf 864791188308672528) (lf 15839109260) (lf 15839109260)) (node (lf 12544308438262711205956) (lf 138546787516512) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 9445854497302812360920) (lf 828737101985251336) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537312389) (lf 783718705078321192) (lf 9003056050843736145988) (lf 10537312389)) (node (lf 135801968418983) (lf 8043645193033766928412) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1098959680723779604) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 95668451147822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 92366493712424) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 14966882372) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 13288128548) (lf 3227941) (lf 3227941))) (node (node (lf 6715398561535624495238) (lf 136352529055822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 963865984212058158) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 122610311200828) (lf 16846315731) (lf 16846315731)) (node (lf 3391829) (lf 8117513239619590307878) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 127555295051826) (lf 1597575)) (node (lf 128104447402121) (lf 136352529055856) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941645) (lf 8043645209526441345082) (lf 1941645) (lf 1941645)) (node (lf 138554908754148) (lf 972886377539240006) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887652997286160605194) (lf 13086867472) (lf 990893079265771576) (lf 9887652997286160605194)) (node (lf 133603213631667) (lf 136347495694352) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901719) (lf 882780300131205128) (lf 8120901719) (lf 8120901719)) (node (lf 16846315739) (lf 828737102253850632) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805747849) (lf 1134999473395925027) (lf 10805747849) (lf 10805747849)) (node (lf 12416639145) (lf 7895981175048344272936) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 12818284580) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 8560090972305744085012) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 1116992774085738550) (lf 778255) (lf 778255)) (node (lf 565315) (lf 8043618180232095678508) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 16376127604) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 1062950674377408548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 15570108476) (lf 10000343173)) (node (lf 129204361732267) (lf 774711497837576208) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 1135012667535769664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 1062972121162809418) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 774708756574732316) (lf 891820483057057852) (lf 3154239495)) (node (lf 7852154901) (lf 6420241642551826022428) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357895706) (lf 860280996711710732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 990868890009763852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946378259) (lf 107213927071788) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 7084369471799921393704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 134153237332004) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 7969903248337021779988) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 1135009371618508858) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 963864885774172204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 1044940128856637490) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506497) (lf 1044953867785797668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 118761349382226) (lf 13356032135)) (node (lf 59926403964941) (lf 963864884028997648) (lf 59926403964941) (lf 59926403964941)) (node (lf 5570600981) (lf 981902372551442510) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554793) (lf 1099000919389798492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 89620667432988) (lf 7969903274725300846660) (lf 10134659219)) (node (lf 1499191) (lf 9150368772665060474908) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1062926485121916940) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 134149814779916) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 878301994572759086) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 9150449844055423057960) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 860285396771553322) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 972868784883023908) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 1116998268757737507) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143173) (lf 837765194645454894) (lf 15638143173) (lf 15638143173)) (node (lf 7986913395) (lf 1098983324787834936) (lf 7986913395) (lf 7986913395)) (node (lf 3244363) (lf 129753513033766) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033517067) (lf 107212852920336) (lf 7969822200036403380274) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 1135007169977434128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 630578720997998600) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 1044909887320260616) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5838659603) (lf 878304193193394216) (lf 9003002008747719229510) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517664) (lf 945837291984273428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 7969741118750436147220) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 107214061568046) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 1134999473396514856) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 13556768842) (lf 16712016101) (lf 16712016101)) (node (lf 3211559) (lf 14764703780) (lf 3211559) (lf 3211559))) (node (node (lf 8486322024707295297670) (lf 117658683834454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 1135002771931267118) (lf 14698504331) (lf 14698504331)) (node (lf 8121131123) (lf 891820491177246788) (lf 8121131123) (lf 8121131123)) (node (lf 3490135) (lf 11408998442) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 107764488110136) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 1135043458626453624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970471896088716) (lf 9298023806540972556346) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147479) (lf 1062958370959122502) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 10939531280) (lf 7969876246530466807864) (lf 10537246859)) (node (lf 1089971177395601554) (lf 6346436651858344083484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885015) (lf 1004418174752014344) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 1098953083654209544) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563844233) (lf 783720904101576748) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184553) (lf 9150359772062875484200) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990851) (lf 122608700391460) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 7969822183543728963604) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 864793393975787578) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 9297996777246626889772) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 1004403883919212594) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 127550328635428) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 111063828348996) (lf 1543577607)) (node (lf 129205167055019) (lf 864783491727163408) (lf 129205167055019) (lf 129205167055019)) (node (lf 981902380672499858) (lf 9150548936441364922432) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440295513) (lf 1004423677276291154) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 95667109314694) (lf 783715955829489692) (lf 1098986069003108412) (lf 95667109314694)) (node (lf 3825508373) (lf 774704903049543708) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029675210) (lf 828739303625916428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 93467883945996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 981891932693938220) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078634) (lf 9150404808059149271080) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 1004400584578973734) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 8707809040083765051412) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 105558351306816) (lf 6510092321) (lf 6510092321)) (node (lf 1630405) (lf 981879284283686956) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 105015708975160) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 1062977062656868388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 134154512400466) (lf 22541129293829)) (node (lf 59927477723149) (lf 1116987273641295888) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241853461) (lf 136347495694414) (lf 6241853461) (lf 6241853461)) (node (lf 141303956283625) (lf 76974940848136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 1116982328255512604) (lf 8560235113882099269700) (lf 12013723795)) (node (lf 65424633258023) (lf 7084387479601361141788) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 12819005460) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 9932406804) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 864786790463569966) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140541) (lf 1134999473396236328) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 14966734898) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 801734195516096548) (lf 3359007) (lf 3359007))) (node (node (lf 56628540203047) (lf 1135012670153392192) (lf 56628540203047) (lf 56628540203047)) (node (lf 1908873) (lf 864786791201767470) (lf 1908873) (lf 1908873)) (node (lf 8255332403) (lf 108858027065404) (lf 8255332403) (lf 8255332403)) (node (lf 3440975) (lf 7231952430489609371686) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624254603) (lf 107213926793232) (lf 945853783786094642) (lf 13624254603)) (node (lf 131403384971431) (lf 1135009369000722448) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 105012487553032) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615723) (lf 8117315064743311228936) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237127) (lf 963862690173468712) (lf 9003002010946742485066) (lf 1237127)) (node (lf 3825655849) (lf 9298140883638609985564) (lf 3825655849) (lf 3825655849)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 107762072190996) (lf 1958111) (lf 1958111))) (node (node (lf 990879889489084564) (lf 837769597188259894) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 14496235583) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 828760191729549348) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241189) (lf 119859854442586) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941707) (lf 864791190456238134) (lf 1941707) (lf 1941707)) (node (lf 8389599349) (lf 945863680263340100) (lf 8389599349) (lf 8389599349)) (node (lf 3391835) (lf 129753781469226) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p30658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48560df9214a46b050c346842d096948ce34a833e9dcf3b9c7d18ee508a63e9a918c49b092e30ea27ec4e909f948be24d849716c548b61bd810105e148ae404883f908220fa914c4e90372136427c52278aae15f2912cf3521ce113487052238dd21bc436244418be61102910c147013a05ea90fc4f30c6e0ee4247521d89e644fc9018637091d486e6838e4708ae384290ccf2d218a115c85f5217a0963c3c22b905e8883038c220521589d21c6c27c9197070d484e09e842d09650d061bc8340a423066c0d28128a41f16140388505045e20643c4c7ad0f1148360d181af0251482e8fd9209838206940bf520781ba110a902d1ff24053ebe7d7844f088e3e927d7cfaf08b63e8a901c04b03e9480627884f3087947fe2af855b0e0947f6119833ea3f7070409451f984be3aca8fbc3a501ba1102775c69506813b9e8fb8ee7089e3baa8fbc46908ae3ec21c7c71f071d47d61d28440a3e71524021857100ca207e40f873d90061cf28b3c1cf0aae07c23c6d1670f191cd6057827a8a9b15342ed82df0a0a078c39a881886870de41a151f186f21a541a151ef829206028f6c5990112091a8f5c7090c021aca144c37d051147a61bb81c30715479e2958570a3cb171c2e28522a3c707340388230a3c30ef41f151df8de21b9c33b51dd8e161aca8edc103091947660cd81a50255475e1bc85e50bd20cfa3e2c8030f8947560cd81a50261474e0e980ff01be07d4289829ea27f158489f51d181d605a240ac49b09f11e1638f86ca8e9f06f438b84e90b820dd40578327100a202c42c88330ebe1e3442b874f1062473c13d80c9019617442e982230a96010403880210b0a149c11887870f0a200c41c8731102a1de4004850503c603d431281990dca04d433d8342a39f17041ba80af04f1473638f8390a39717042d285d0a3931c3c1c251c789d21c5c27d51c5872e14c41d451c3a34a1c74382466b874213cc1de465d8cba19ac38251c180ee08ba878d1c10a6e14cc87851c19f5614bc7d641339eda07f47e6412f825e0674099444581c61112172c37305c9018601383a900c21ce639c87bea32b0dbc8ca51bf804e0ea28dec3a100a20ef28ddc2e9227d46e63d791b790b21e328dac4e909f6059c8d9c8072363213c3ab51af838a46b60818130a3571c5c27485bf085246a62e991a7a2ce1f728d2c6910d1e148a2c9c5930b9107ce0e781f2a27f073c89f439386ee1c8418a8392a3470ddc1c951a18a7a199c2be519f827a12da8cec5c10ba5466e2e081db04f5466627481bf232a13ec8cbc7b7101b203c4065195837e0e228c9c03901ae007a8c8c101038a0c4c098518f8d1a050c19a518d89e20de434f8704a31717cc071829e830b178c291862d0c29060e0c1819b0309460628291810b5146262a78045076921263b6873990921ce233cc05707c519d633c86e90ce9461e412876ea30b082c0eb51838e4e1ef28c0c823108e204a8bfc1c1025945f6053817102ea06c28bdc3a90b5245e63e08825907220928bbc63b021a0bd23e9c7d3108e1ef28bac117021e06c28b9c5f10d3e0a828b8c63b021a12328b7c1b9033213e43af8859100945b63e988470e8145ae32b865f0e0945860cf819d05121be417b515f8f32216441d515d8d26130a8acc07d014d0bb62ab821505da014c0fa5153823204440d8512f8b0616a240ec5230b92179438240d781b2035c0d846cf8d9e20742088027082e412240ed15f081e008476a46cf8d9e2072765c37d050d1b3e208915c8d9b1b3437386ce8efb074c8974005800a000c8b047358e6a1df23e8c8030fa12076058915f22b20084002800300020fec1df8ecb103a3b223c1d1530f0545a637285d310ae459e42c882c8f93211c3e947278e4e1f228b2c7c9108e206a8b1c8470f0520762c183ef0a920ecc3e587d48fd7040c0d8472f8e5e1faa395c72b10391f2e39587caa2c3160c1f7515f804e008476347e98fae20e43f4515d804e00947b6515b8e661e1a8acc027004a008475a83d31d71455e2d491558fa6454e42388228fb71c2c2e9477790921dda141c37d05051cce39987daa2a31c443274775908e1dd28a7c8390f09453606e80f0a297202c8a4c8330e9d451e083810b003d04160848105003d451607f80fd003d0e461bb8390a2871a4c0a584c2a28302bc065513f80ae07d289ec1c3072144ee3d1885910950e1e1b78386a273036c14f46198dde1bac11a82868c2718642858612967f44e418582fd06122cfa89cd13918060bfc5ab513986020c3459b51379d7e09747ff51359d663dec899c2571eb9305e12e8ed6972f305c1ad8347172e132c5cc4c17982e0d3c5d284cb174d305e60c84cb182d44c6898844708b64272898d09f089e429a897c0db0bd20a7a896c19d034a0602895c1c1225304040985127833e069c0c041d78392075a7c0c1cf0a260a5c0fb4f7f9efe41ec7c08fa1054e421a7bfcf7f057a0a9415c8f8ca247448c15e82b91ef9449637786e702920d027c0c2ab05823e02890cf6b056a403a83dd1211eff41ec15882c71efd41ee7cc82ad20f5448e7b482c7205544867c79075056a426a88fc04f00a606c288ec6ed0dce0554261511b807203c2755c44908b63cea72dd11b1cb600840128eaa9cb7446c731802b1cb5446e0118029005e397288cc25504b63d7288bc1bf0709) (ReplayFast.packedGroup 6 0x2549339289101606448a480c8a59b18a407d8484a597040417a52938b7e4a4a964c38725460322962c5c125894b1e1198ecaa58b4aac42ad28d0ba11d763ae8854a587050c3468336a583088c13452bf833e06ac09552bd82020bda95dc04b03e54ae693984faa56f155c0f952b5a5460e1a959c14b09894ac62df8426a55f1a0425b52ad816216fc065820b0ba54a7e8c385a8a51306e494f485d8d0621742e08225105a46dc3d1928904f11b560aa869f0989175637c848e8b9f175436a85cea55706dc954c719070d4a9e0588387254b032c951c7510f6d4a8638d8386a53f499c94ed1b302d54a6e4068792a5331c6c94a8386a52f04bc0808324a52b465c27d52938162109a948d28b0ba54a3e41885d2a51b1ee441b528ba4fe13f2944c191066d4a1e09e8681250b10b425a52838b7e174a940c4fb24ff203441a527d8fba1d2a93dc5c304f549e60659225a44a174a93bc681096949d60d58130a4e71ad4938c82b100d49be933926da296032a935c2051ef149a61d492638f8a1d9a3c4c7890ed101260238049036149860048766a4ab14ec2be523b8332206291ac0c90ba248963a98836a43b14ec91352138162032a907c70d09b613e2902c4551dfd47f641885d0a3f31eac40851d381c617cc15051cb8016005407851c98d6614bc35a474f86f21d3a8e0c37d24c145f601c917ca37f0734907516f89d245ba8bdc39722f50a1e0e78286a36b073c931519f839e48728ccc61f247515360e5854ca2c3073c9025117837246d2030c39700c1218e0e7925490c3491c912485f89d6484a40ac7131029217638591ca90b30dbc8cc484f89d648d2426c25b23f11cd61ba8734908f0df48fe48418202474a41cc36f239120ce1cb91be901f162c8e0480389d6467a1f9c1a122c10e261b7838884f30dd413c4231839a08c2117c1cd045d0e6e1cd83f2900306ec8a044fb89d213ea1d7c399075d0ed61cc83b485cf0dcc17341e38396078a0f0c1cb03c109ee1ba827a87df0e6c1f742e386e60b8a199c371066509de1ba82768f770dbc88b438586de0e121c1c36f07050e061b7838087530e5c1d443b187320ec21d9c39907650ede1cc83b6886f0e7421b44b389d612ca25bc4eb096d109e27784268ec71eec3b147b98f761ee23d5c7bb0f551e863dd87a08f031eec3c047538f761d4a0ccc80f03311d6e407875a8fc7203c3f147ad901e20023a8c80f0ea11dce3d687728e931eb43a4473f8f5a1cfa004c80300111d1e40187468fdb200c3f64831906620c23f0c8330fc11e4641987908fe321043f8479790821e5a3fac8410fe920ae427884c8fff213c3ff47ef909e1fba3d2c84f0f491e2e427878a90272164409473190b21cc23fec8590ff91f7642c87dc8f4721643d1479990b21e623fdc82b0ff51f5e41c87d68e8b20e43a24505908e1412392c8470e491b9642f86e490b7218c372485790b61b9240cc8610dc9205e42e86e49027215c3724505902614123b4c8190a091d9e40b850483331d9c0cc47658eca06623b1c76903311d7e3b181988e631d7c0cc40098e620022396c72d00111ca639480088e4b1c940044757837213a427d8807109e1d5c09d8169109a1a0c359880510b21e8c15b833486630dc4198433586e20cd219bc371066d12d627584b4890313b4240448389da120a242c4ed090910962778424885313bc21443ed87360fb21f8c39b07e10fae1cd83ea89f313a427c44f589d213d227bc4e909ed3aae2318eaaa49706fc925523386f248ca8aec4f122b90e3e1bb838ea407073c90151db89e6476a775c3791dd5481e1d29206a37715848dd5267837a471a8cac71b232911162f98444a2e7074c8b9518f86e2463a8c4c3992311450e2719142850b0df4142428b86fa0a2a120c1d1048109160e882448487074412144bf89e212fa1fcc3a307f144e60e9913885e70dec17942f786f60bda17cc37b05f110f61d2843c868b0de41a2433f86f20cfa19ec379067907d60e781f483e3073c0f841f7839e07da123c1d1048d0a6e0e9829a853f074c14f443f874a10fa0f7c1cf03dd12462798490891f13cc247448d89e61232178c37b05e10bd61bd82f48c3302ec30c513d86f244f2151c1d305450a760e9829c8543074c150424983a209221dec3a10779110e1d28442891313cc244448b89e6122a1c6c37707190e2e1bb838a898f13c426344c389e2130a260c4f10981131627884c4a4a70e84929524d86364932920c4a1248148061d29200a3db07448f651cd838647328b8c4f322e1462e0e9918aa2ef0dec8bb42ed839e0bb2932c53d0c210a1e0f781f50ab60a1a931d13f03ea155c1f147618ec20662930c0dd01ae476c8de525f8a7a15f492ec5130c211dfe420877ea43b040c90e812a8fef203c3fb479b90821e6a92dc14902f549660e18390a4af07141c85255809e49440f94679809619e2929c0570ac20ef2928c0bd0176007a927c515002e07ca926c37b0c62040417a524b89d21c6c27c52499e1240d40ae8ed0a48f491c225846508c23cba921c34b2485491e923845908aa3cc2923cf3908da436a220c3a5088149161b0924389b24852920c103243d48fe0db834b247b04ec0b4523b8e2613b491a842d0ffa1ffc42c884f100a1fcc40a8189090548e6389849b09b248a491bc1b9102205a43aec7bb0eb9)) (q (ReplayFast.packedGroup 6 0x1464308472ba8661cac68d8da5055a3762395c72b1a151db62f391f68e5750e439582ad05660a9c3b685411b5236fc67581211bce112430b85e71bc536a63618dbf19d637b4090845b1bcd341610993fa8edb1db401994211c4634146eb93fd042632bc0218d57a84a0ea23b6c1f927f637c41058c868e5750cca108dbb1b5236dc39581f904164fec645472b8eda00cc39581d68edb092c97a8d57049a3682395c5410eda1cac8f3863d0c2a184c2f386c31b5e113c6d953fd86f60ddc9fe5439a86650de15a8d5ca86b010c032543386f20dec1be9431853a0a6c289942f802a07da6d4c37906f636a4a058e228def01f4124459b8dee0de4380837b06fa092ca1685110b3607dc0098240a85b0de41be824b04a2090c6a9542b8a2207daa14c025284f010ca124df3855a37caa12c7c70e7e0192424c84903ad508e294864323e550861bd837d283f158402b81f6a83b144400981f6a77701cc9dd8098a8374cdc0b454198a920ebaa0bc0770b160fc2a0ac0730131504e0bd841b02fd50462f3860ea81f0234960540d86f20df4a0152f586f20df497a540b8bd20a72a04c0710131501e3b887c5075150160bc911aa80701f412043b58a92010c1da540187ae04c28f3c54923cd4ff69fe8324a7ff179c90353fd8dde1bf433881210cdd4fee1bd837d27f3012c0f753f78b8217429fac35f10714fce1b8868310254e060cf81a727014fc638c92c983764b22972d2e503ad4fbe0e881cf050917b62f885eca7db1a0c35a5361803e49449b0536b8aca4dac1f1531d81724c729f5c10302554fa626686810e1a06e4983836b26e94e160de80b1270a13f29f3c1c507154f960aa869f09854dde3869376a7c74a8c1c453e182761a0c19a53df8e1a133427d53dd837a4c029edc62901f60b9a9e9c31f27a544f614492e70dd644f242bc4db02d51e963d28856a7b31dcc3b453d7840e3de29ead2710d714f4e39091a2a7a33a14813820b1ed14f3e404880b107e20c432986df0b99464e03e81d123254a7694e84f8a79b188417353cb9d8609747b453c9a7922f042678acaa793133426d8ac2a50715bc94153c79eea419412e8ecea78b043424853c38d024ae29e0c61f0c9d4efe0a2817aa77b06048f78147048d4eee26a83f0a7730de40a481b0a76f05241a153b5838205fa9d9cd532763093c68543c59ed63b141278ff687870f141e1821ca6df03ec9b752c38692089496153af80fa4eb23dfc7bf07514eb62c88244a54306fc95053ab8b6a029413753a982923baa9d3c5e90c294e960dd91cf0e3246dc3d78388a657204c9955323836a1c5c26c9322a74702c40da93a1a60e4e7e8a580c8a73b0524999539b84660d0a9ccc0bd03da0a2288ec6e722394e5e01a80a6a70f4e1c0a7829aa72b150430853938082078a9c8c28303560be29c3d18b270e0a729c7c60920e54e3634086b4a7174bfc3a75367a6ce05a29c4c6f10c6a18ec8fb84c2a70f17c426151738de245cc17a537b89ae4dea9c2c4270fc31f844055383814a47ba9c0c0a502f5463e147918ea6ff036c14d537d821a123a9bdd1dd24e2499a9bcc103091d4dde27c9375a4e21aca3d0c2e50f42216a5f6c0b1015e2fb295cc70d25714dce1d283a309814dc6147900ea6df18a4172536d8e1606d42d2809524694dae02d80caa4fb49f40654c258d061a0461253598622468c37486eb26b14da63ae816aa6cf1d6c3d451fd8b4a1c34933927310161b6c8fe5365807245629b1c039014d1d5e26d8756a6c308d4765535f851a0bd29aec13d09694bde0f2828505061be497b53118852109c2a4931107e14d6e1fe84c6a6b3079414492f783560bda88ec15525ee44729abc13f06694b463e383a8801308c402080090f0d03a607492d0a6ab1f5c39647bf8ae21cac3df53538b4247ca9a8c1d9043f159410f534f8dee1b2a9a6c1870969012601b8049003d4d2e8658f2908da42ea9a4d27109f14d1e29e8614a68b04040965343837e4a629a0c5090a32185214ac23905294cfe3fa8808a67b07040c0533b8ffe201a99cc38702d64cde3ad87b6a60302c406452fba60208cc1c8819b033e4bea963c6f3258d4cd60cf8390852b0a5400f5333846647c297cc13b25f14cc62e0919b0f1a1742997c145028e007a97cc35925f14cb60a58180a65720b42e85329829247c2993c5430c294c5e2e080af100a202c8db91491062473c98b80c8a64b1ba437886ca90531d244145323a5fe499a990c2251fed4c7e3198704a63b170c21345ed8bda1c1298dc5c304f14c660e191eea62f095c2e853158e561db2989c7b7101a13f297ec14925f94c463998766a61f178c30a530d86ca1c3c1c3530b815e0322984c6f905154c1e26d93058e1a13ea981c71f24ad4c0611986e70dd60d0c0d392c6a5ff202c4189149100a46dc05785c1233a1cd410280caa5fb08cc97dd2c70de60d0a97cc683066d4bde8c58340a5eb164412147eb89e61faa979c70f070e1ad4978c82b0f614bbe07780ed003d1d0e04c85710e561d0a976d28b0ba14bae2ce841ea4e71c5c9399266a5c3025497052e983b20872973c2830512171412352e58ee61f1a971d14b09f94b8605782250192473c96fd1b70e954b760d58128a5b708dc2cd52d9820a0bda96bc0b908514b5634f84c6a5a7071418e91a2a5a304dc0b452cf8372) (ReplayFast.packedGroup 6 0x348c1538e4524a60bdc3be8d3ea41b016c073920c9b5b15242a583c11b5a46166a08e458a92348c15c8de09c6f0b046914dad9bf60f042a4854b1c4a329c33485430c2a17a46d682b31a4538961658d229bf704846704dcb9a8e3706109804b1bed35266d692531a7d32662798d4924a63852335c66b007a0192641c4f31932494c6414d9f9ae6350e27992531a8535062798dcb24a635026cac2132405348e2798d229afb01f41224cbb8e56105c65d4d799af20a9c15c8da29af337041568d9e87f313c403f83f89a9f38dc2548e449913058c04c476f803203c23a3c4f30a9615246a7472b99c21cac6be83fb07fa37ea395c72b19c234343b7802b1b1e14b46bc8d9504ba32242c180730e8d322663a8e210412322408e8d628edf35a41638d9b055a34ec6af474789e21dc43b78747104a02642d48157289d388629691849c3314b40eb4d4f9c42494c6a74e098b22091a691c54b0a92342668492531a4534ee2f48d3a99e706fc38d8389232e492a395c72b19c1339e7048ce699bb13cc2a5854919ba494c6794e09856a336a395c72b1b1638241e894291c32111c22e8e469c3339442288e3a9c13362c3958d6f2852113c2338e469afb50a46be4dfba5a2362a6a8c0b1037a351697180ca895b13cc2a585491a8a494c6fd44ab895a12ac91d4d4b89e6352c9298e18994f13cc6a892531c491cae6c792010e56517471f8e090a5600b42248e4b07ba329c1d487c70ee634bc10581d704b237baa2ece3125a3113c6b74e31a40235f2714c02d01321d249684d858b2216da395d2011b1e103c1e883d5077e1cac7148e2d088e38c2395d2011b161cac2238d848e57391464f8e150a4e0084021945d28be1f5c395545f8e760192395c7450e5551761058d26a8b70c8c098472b904a1caa64ac0db05411cae03985830e560fc464a825d1a4d32560398c94a8b31df46dc5457a456194a3afc7f50ebd0136026866aa2f714c48bd5455811216641fc545381b651462f482a0a89f1a84273544d8026029aa25c5e90c2d4c6e05c931aa8931294309544783725116a1d84faa8871d1439d54418e3216fc0dd943fa51e0e22a1ec71724ce50ee93f85d28e5b1d1439647a58d1a1e948c754398e320e0a947d28f0f6950ce0df871b0d0213341af93f5285b4bc4359542989e613c4a1252018bce4802a12c0dd087d50861d28444a83b1c3435c54078d3e05541a15401838a0c848d153fd839e086a9e2c4e909ae17fc40a922b0c9d4eee32482030ae13e061748f81053d4ece02281e0a7271a4c25f5339848a14440f952e5a62a075a8f3c14b098d461e0398e229cc3152402183b29c47160c1f74e0f8b0a095c8f14df785d207d26f9c6950d8d37c62a593928eef15242b847298eee1ca26f6c2e9053d379e31d93c49bb301cc2c1915707dd375e01580251cc1370e11c8151067912e625c92069b4b1c541c28cd90c9d35d629e85e70cca18526adc1b7267134ee3618d378a82185a68bc53900660ea2645c73d191534162c285a899d31c543278ce3871233663dc8844997b1c541c44cb78a1233aa642cc8506f20dec9bf829d0bd234dc66c82c91a2d32ae1bc837b281532461bc837b26fd322e0208064990b0de41bd937f19be0de41bd82cb053a17a46cb4c7584ba075a395c07309520fc2154c2a91aba50cc69d459ba30e169a154c2a90822166c6458d0b1a7607e41058c848b37322c2cd8c751a1614b40eb876b0ee21dbc3e48747104a1cac2cd82a918ea342c645852d19720fec2068d751922361a64ac09909aa44ba648d12f0b064eea395cd91081e0aa22cdc2a9074e342c69d8c910b363252154c2a90e5632e4648cd3b049636a49d9472b98ea342c645852d1a765084395820b03ae1dc439e87c519c650d46fb472b98ea342c645852d1a761cac0eb81f9055a4fec648472b98ea342c645852d0ee21f141d48d6a855335ac1548c751a16322c296872b04164b94671472b855231d46858c8b0a5a34ec39581d703f232169fd8c868e57342c645852d280d0aa66858d3b06f60df4642804b03ee1444a168d0b191614b41548d3b0e563642642cc751ad634ec1258da91a16322c29683a9196e32141288417195532de69d824b1b52342c645852d0552508410594291ab61cac1288df2992b34ec1258da91a1632dc1288ce88b371074202859b19d131d66858025005600cc69d82a7056a31d465e8411192932f61548d3b0dde0dec37e837d009634140fb8dc31bae141c28983d90cee185263acc751a0a32f26cec07307dd338e68580250751322e6c682a99a760dec1be9167042a322c6718d1305523362671cc8b1a760dec1be9167042a338a674cd3b049636a46b58d911aa610741278cb899c750cc6718ce905663672671c2bf19c5346e2f391f49917342c64582c106f634ec1be9167042a3582657c1ad034204c2645c37b1a760df48b38217034208540d69401191634ec1bd837d22ce085468d8dc31c1e1df41538da4991734ec1bd837d22ce085410b8d0b1bb2323c657877d054e322a6eccd0b0a720dec69d837d22ce085c6ec855703ee00f40fc8d569bc719940984dd98066009c63f4dbf8bce148a671c2a72866338a154c2a92866343a6ddc26f04ca16441244db7a80e075a6d9c7d10ecd36be1068027284936a61bc837b06fa090ca0e824099d7))) (q (q (ReplayFast.packedGroup 6 0x5072a50c7130c024f52a4fc0fb09054f5626d927306d64f52a35d46b25cd48de02d821c8f4b0dcc3d24fc1a46e13ea7c5d1b309f13bb63898b749ba337447768f8b1f814ece415941c9f170adc1658f8a8ef71dec9d9549d8e1a135c27c45cd8e221732a4dc107088552660d282f8a3eb131425f814f23e9525e1ad9312a52b1c6c94a87baa92b1c5c27e54938e2e13d2776cdd11dd952468b191e2a4970d7492543b78a9e0edaa47c155029a110aa46c10d05ed36de0198db6818b452c06253b38a9e4eca9c6c1b726d30d9441c416f827a4da49c6416d82da061c0b7523981d648e2a45c3210c25522626d9273236605ba3abc70d0ead521e37592d2a90b00041d44c01860e3002a41cb55060a2cf2a40c05303e951fe08a81b0a8fb137c362547b82aa0d12a3cc05703e551ae05d946aa8ef0e1466c8652a8eb18847255473851e3912167c5f5059d51c638486010c9d5136005944ca8db51b45c782fd17551f4639e87868ef71dec3e89188a62706fc989546f804639caa36c30106162e22a35c07d050551a6310864ea497492c8cb87baa6271c6c98987baa8cf152c3df54658032029a3bcd45709f91ce63a287788137188432940978136000c04b4063804e018c39c8832a8c748ac27e45cd8b9a194c41f882ea8c30d7c590545f84fe1722a2ed45d06be0d1c5cf545d97260d4c5d654018c1218145e653fb81be0a7a9f0cb5906da2a9a9ebc58322f51d1e17487471bed1efe29587bea6c34fbc9b051bf84ae46fa669c4cb19a54f0e01683a89c971c2472553af899a4f0a42bc1b910ad4b1638c92c490bb0d5c42e5199893246623abc3530ead45869fd91609c4b15447124dbd837a36f263ac02b18e94df6298912ea61706ec9855299837a4a62943c4d3250d217e269885e902b13a440a519b86ea466a848c257212107ae08481eaa61b0d849554e21804a38826f8c2051be1375e0198dd6a60f0d649f052e3836e4c32939c1b9260d203e0e6880e8f771c6c3dd521b84c64eba8a1c4f122854836906921b136e0d2c471521b869a0d94463520d933e277c1ac88caa30b14ac419509180e216141174f49a5ce090206bc0d701e1395e31d937c9ca315442a987049c9f136c9394e4b89364f12722c62105c938fe11994069c6f13ec3f084289c63052c2614e2d834a06740be4e258b1a14ec291410b8e021be4279810b091e381602881b083d707ac17b4dfb80b64f446f7c20d27ad37566ea8f15055a3ba26eac2c5055e3e1a6e8cdd121220b2c78b4dd1856a0acc7a44dcb855207f4643457f893215fa6e3c42d09a63cea6e0c28f05a136f6057939f24cd216638d88589b5b169438585d09b3f02c42df84289a9701f41234d3d8e3a19ba697c7212801348e0e191a29a2b16fca1e4cd3892a213c99d84f6994f06f49ef457f8e264f02222c8110f7246521fcc2cb056e34420e4cd15039248041fc8445199e38ec20685650e56114c7254445888a0fe40e485650afe039c395840d19a515fe0e4840d19c234540e48445074e32646918d2e888b111c1fc81c9240234542b28ccb0e560f5465343f98822072668a866b073201342b28d4b0a5611143958ce1197650a469e8d9f199e34ac7278e3b1b62072401985e124d215fc2c183f91c59367e69e8565088a3384a148d150cd6352c1d683e31b7a04746bc4d3d9a2a352c2228ce11a7a1df417494291b3e36b42248dcc9b5b34546a5844519c250a469e877d05d2367c6d68dbd8892349a6d6c6490a56013401982090f7d367e6958dd1057237aa6b9c313025935be2f48dec9a97345433583ad0aca0f8c6a58d231a3d352e68a8e050cd6338468f94291c0211e433583ad0aca0f8c70286ed09e61bec2b2811d0cee371c324820900de2d9a6a4c4a50c29345668a83d11add34566a48d150aca352c3958cb5057233026a5c2bf057634626a4cd491ac534567188d151a9304842228ce09a83338468682bf1ac53456222844f19c234546a08dd5057237ba6a0c03902f2320c6bc4d158072345469781791a3203c415280db1a21348e16283d51bb911166918d49088a0b146ee920108ae3792222cd491a4611141658e10888b352469180e709e613c4236921b074a11146a04d499a46352468f846d1a7135266a492011a4d35266918d4788ae347a691c40d07a2348a6a1cd391a830acc6de4d239a4648046a08e5708ca392a6a0c46b08be3942691cd231a7f117c2298e3a9a4738fc2268e4a9a1313cc6844cdd88220f8a653c0e7193306bc0d1812a9907036c078466b9ae613cc9298d3c895b0474670404d8a8a152c2a484ad190601346538ce119ba3264335811d1a8133762a2854b0a9212b4641804d230a01346e54ca78a9615242568c830a8a351c69182b3057e32646e08d40895b38dc2a58549194e351c2568c991a460ab46a14ca78a9213cc9298d728cd70a9c69144ad895a124c02d81af034619ac0984747802a0a7a335c4ad0926016c0d781a30cd6039c095466b8a92152c27f856519c232ec6918747004a3374653877d05d2351c335877103ae096c6a1466b8a8a1cf43354cdd9a46152c2a482c71b3d12b62a4854b1a9634fc6fd85490a9612b47128ca6993313cc6a444ad8a92152c6a58d3f024233746d684ad2402115c64c4e378416348a69fc5490a9606bc27986fb1a8238dc653920d19c2) (ReplayFast.packedGroup 6 0x55ce08082f8aae31f8c3c941c98392363a42ac71910aa0e0aab7c0850301197629d85110b1e19742be54478e2e511aab6c15f02c63bf2ab3c3a12acd55ae5758c1306b230daab4caa716b20d645a14b09869a2c22aa9c7170e1a314a577c4d909962bbaaa8cb6916e613545574aad89b22ab29e1c531278546662659198a51b16549464fbf8a723efaa83c59d2aa552363889506a5af170c96b4c758a6631d2959c693256551e631d948ca6631584a3c44ab89d612aa8f0c375266142bea9e91e09fe35544a4a4fd59faa07ec7bc4fe1a15e3e440ff8fe09f6f07fc7e44f579f6e08241018f569f6f3edc0fd8ff0aacf156429155658e2613e289bd5470c8e19248385135a26a3eec89b824f1da95576aad846108c63c3a899c25d22653d06430924708c611247a0545f9eea418c0ff8fd09d633ac41298f4aa42f433c7f381ff1f414816aae9205242d3d667ac90369fe73fcc78784671dfd3fce235846920953d667b581ff1f951736310856f0b9939ee7ac8303061e302a73ace751cf6082c0fe8ff2a523156c0f847898b161e2440752818e2e4a042e84ea99d52553a946c55b28bd3f8e0df92909f7744d412891369f2b41bc749820b1ef517262ac85c89eb73aa49544f59989a0c1c5ff4f5196a62cec1828b709e3b06fc0dc8aa69d7b2c4c9898b1a9d534a34aa44ea7889a117c8854e9b88ca11742258f3a9d0309641268ebc9cff119c2278ea69ceb39fc73a81ff1d512ab62658aac9cf73eec1028f589cf307441334e779e363c8c22a8f1c9cdf081c73c4e6b9ea239ec73b8e6b040639ba73dce7b041207ec7404e7b9cf63a6a7a8cf51041a08041038f5a9ea33f8c7a882051f293f8e10581fd1fc53efe298852b1f7d43b629685330a7243b273dc1ff1cf5558eab1846d08ae42aaab1d0a308b242727fdcffb04a24192ab0d06708da3c1aaadd04b2086119477f4e91a4d63a44aad8e6ca4d755849358f4caac3082c0fe8fd4aabf3a441048e6caabb485c22c846d2081556e10581ff1cf139f6aad8e9d1ce207fc73e555baab63e7c1028f52aab707f41058fe487df1f4c1f755599d1a3f440fe8f74aaaf3a3483182051fa151167468f750416418a7e3c71728893d967b2820504163d2a7b2cf6503fa3f1aaaad1450261544e2f995129ccf00bc73355538a6243c288cd0671eea0b048114fff9ffe554a7fccff904a23db27ffd1191ffe09347bd55539fee40e41288f6aaaa31c5ca1d528f8e324a3c955554f8e320e22aa6d0432a9736dc7ba55498e321742902d2051e0949fe93f85ceaa8f408c831864520cd551638b92ecaa8706fcaa0c71b09fa465c950553fa51a4aa2a9ec3a1073e0f8a35ac68302761ad23aec681027a135425a46b58eba1ad28fcd27323f24be2585cb0b069a0d945734b0b96160d2c615553b8f2e37029e2c71327894ba603792e8a8c71c4c24c94630afd54e614f851f2289022e0d281ab01164512722ce452a6f063c19a553580de0862a99c5ff0936135c9bb5271a4e247aaa98ccd928e154be0e88264aa5b0dac546551d86be5472a8cc6f30dd61394a8c513ba2764be2a95c35106a62bdaa94c0b1015e2faaa93c36b184d549666c93c0aa4713345775521837e13f2a8fc343192954761a98c1aaa3720ac35755198b6a1b2aa8bc2210436019c0fb55158b6a1e12062c0c509f51de6389861f09321de2a89c0e308852f4e17e8bd29b6f14e46db43b7808a0edaa88c70d1c6d543e1af835d146951de0db9476909321240324a718c3e29c2a3bc35d28ed54361a88c1ca693136c9a4550b8ab20ef2a84c5e9053d53e6a7c8c1b06a22bcaa83c7130e2a312aa3bc71528ed301e30f8621180d54162698c42aa07314c57983591835540657b84cf18912ba61a3835d06be2ba2a7fc1d104d153f62988062a9f706dc1ae94dd266e0592a7cc35d068e2b92a76c35d06be2b6237fc7010de61bfc37594eca9ef01ec03c81b0a9eb165412254f3851e4dbaa78c0850361524e93f9492a9df12849bc54eda3fe07daa44c1b9291153ae25091aca987187ca6154e9834e0d1291bc565246d44ee89d93eca9cf03cc17c54e5827a06628b7c4cf027a45ba7c5c4db1f16215a596c4cd16594b9e00980bd25cd4e460e881cf03a64e42a71c1db27b553863f187b6a9bf036ca0254dd836e0d741c254db8942476aa6cc1bd09f9535e24d84d924970c2c92554d58a2614642e454d3a74e0bd2a68c35d068e2aeaa67c6111efd042617a82f3021207caa66c19b0721529e26e94a6a9571c240dc94aaa99704ec1a891d0a99316342db54c7839e074c1794651a4561942a55c36b295553161e39170a957136c30094ab09f1530e9f9868306b2212c35945518aa215f29b3d30706b204ec9b354c1958e0d945e547a58e321e92a5fc36b157901660f38058a9731bac37c857b297152f61d283a109114d660e983a50be6148a188c31126b207941f949439282250c291409b860a026aa5dc2b71f0d1b4e3468143096919562f386148ca319543698650a9730c8c2528676a96f052c0be54b580de0882a59c1b9145552c626f84c4a95f1824a56c0eb08e152ae4048807107e20ac32786d923d5526e247949b091152a60408244a94f1acc3aec75d02d14d269a493eca567138c959472d8e5a0262a52c71309f9528e08682f8a9130daca44541da692)) (q (ReplayFast.packedGroup 6 0xabc1648f8c955b2ab4aa856458bd6110ab21c313245959068ba817cac632e64b008b8aa76706e42678fc0a573136c0dc92b8a6d3136c9b4836527661ec26dfc3a1077236fcb18458f8b1a163c3824f158a82215a774cf451dd20ad478a563f8b6616bc291563d8dd2468aa81d1e50a461644765513b8e3a19da614c70d09b644ea584d50316122b941b28c2896130d2c584563b833e1bac7655639820e58c2876c6770e3a185a7dfc5e708853eae37c86eb0ced3ea68768fbf1f56149c7d455fd8c161834291534b8e4257f2796d34b2c723c942308f2cac73118c23290beac6f0dac60f5635893612545b34df38e3e37ca84ed09d0896428ab19cf3508ba3cca120c2450482165c1a056318c5e1232b16c5912c5958be137807d04cd58b6704824301020a22b15c1030c5e128c24656298d0a4d72b07c13d2c1d589e0dc84cf09f558962ab9620ac4716441318d4aa94b06f4a52562182025202426c84d1ef6096476a54a38c76528ab0fc1c52ac14eee2a593baac3b0104b0e443580860e743938725086a0ed2a9dd53b24a558761008064a10f150c30b4f11856a0b1c1658f109e333c6415982c5210d3c6679682ad1e31586e21686db26b9585e2528728a9cb02c40db836f09de553ca2087b729ca585aad4c6312b51586624b8652ac2f1ed441887b70fc61d4438c81bb2b5a16fc0588527084e03242c18095011e16a48aa95ccac2b136442c52b583760d8404a92b4ac270c749f3561186964aaa0b5c13b06b205aa0b7c4d502dd583e0dc84cf238e4cec25a55d18a12146430b53ed95d254ac56f531f814a0602644c0731911215e2f3861686670a3c83a42e389e64c7a142c28f101220143cd87a3066a0ccc0c7822305c6076414246278f46136c341813b25f20d649f993ed2392215c3128627237d55be896912703824ee4ab740cd806e5742063c0c703160332ad0c7110f661ed441f88312b42194a0d6c1a1035a04aa3f7c4f908ea1fbc4034d5b8e1e04f426a8d5aa7e302c49f8527d816249f46cf44b789f64cec25b560d86ce4b3aabcc5a52af1582e34a8784ac130adc7be5607ab024952b02c5070a26185ab01c36923f949fe93f9266ac030d4c3ca54f184820204a7855ff861e465296fc1db015e170439a92df01953f260fd81fd1d0939be7378fc8abfb0c543188676abf71704afcc71728765692ab1c717262e5692970c1b525c139deab18e768af315d42bc8522abef1444284857cab271454286857c8a2f145c287857caadb0744ac9553ba2e244faa3cce57266251e2a0ed32f02f51ca6037812e83c31ca40f0459b8a66166c63a5315806e035c0b9917482c355b475681611d89391623c83b487df0fbc68b4dc18e1a50723ccc52d0416388498a87768f2b0c0414786210d061c2430087990f2a20ec4258dc128e2117c35947998f321e8c72247a7aa761e9aafac4db03724dda8cbd5a5232e553aaf9c4d1109d4d76269935c8fe71ffc3f955f186fa171c382529d83724a72af7c5e723b557b601b80f0abc7137c309415382a6578aaf5c1032bd307040954e318bca179c71855e582aa4b5422095e4abcf0554af2c69f0681578e0a7801ea5ab055496a55e189be12faaefc6970d36148a001c4ef09d6000aaeec4671c91576e3fd849cabb31f2ca0c439b805a574c3e983a880ef13bc27580770b160e6aaebc4ef09d613a462d40038f9a1c9c3eb87bd07da000c1d455d389de13acae955d589de13ac2c183eaa83313bc2769418aba701cc1f655d181ba007a09fc043076101d68b18075046204fc392557b89ca55eaae7c71f071957362c183f09b5f01046d755cb8b7e1364a23533f89465672242d495267e1212ae4c4db06ca4a623c4c1cd0f114a560df9294ab8f0dec31887049f2f07542d28f96a23f447c0fb55c58c6e123aadcd5b90509570e2f6829cab8318243028a1e8bd717bc2f58704ab7f18cc38285ef09213e8e2288fa2ab7b11547d855bb8cce4d1aadcc0bb048d56de2ab81f4ab6b17942f18704aa4b06ec38a9525071156ce0da836d012a05aaad8c68109a21aba9bac70d09ae1824341927ba6ea13d205cc0b924f556be316862b0a4556b62df85d0ab4f06ecad3509fa14e42c422a909eab5706ec05887190b7e49e2ad4c31b2579569e9f180caa33715cc8cd549b8d261a3c378849f1a7a1834a4d83b92349569638b94d899c71c4c1858ce30afd466e2bb91a48f1b15bc38880af233a1e348cd55a38e225364404880b107e20c432595a18dbe174a6c3cd6b1b02116c6c3559f8c1634f2acec62f091d10ee21d84c6ab37419c836845b20953ede7db8fd59faa08241018f4c8abb157438255958c0a5652accd1d902f9443622784672219565e07780ed06fa49440d8814725dd37462b78dd0ab2b18245bc5593839e0a2a02cc06700b156461d1839f083d4c2698482f8ab1f0c5c895558d83760e1aac5c4d1085a442aac4d3e301915586080812899d7150467585b6aabb179c21e555baaba5584aad55878a3244e295ad2b5019956167f9904520da11b4784558388d24102ac0c5070a2216da7dbd0271f6e3da2a9cc1d301fa0404a9c557fa0b6411c22b8f0aaafb411482c84571e1155ee2da86ccaaf306d41b6809502dd55be6a5956f048d54de2c785b685cb1ecc3d7879b0f4654dc1725577814a060aabac08d04d5) (ReplayFast.packedGroup 6 0x70c97d83910e423b54491831313293b5618989909247499c403882b062626744c089990d060d4c8f548bb8626248a443c51f003a231444392fb0542251a443c8dd11ca132445d836923fa23623cac71f239a23140e29550814f175c18a8887014d1d562bd953c814f029c97d83930eaa02c44f889a51a5e1e54b0089ee8eab029c97d839309921d543cac1b50a3e007469782a10f2a251c4cc899d13021c244d8c68306b223ea4a3c1c506260404b1e82f48f2b00741d183a5026a04f409d89a91302131c189810122e51d563ca92fb07460e941b98755026a04f409d89a9137226942638d2f0cf626d41b587090c4247ac42588130b7e26c23cac4e909de27a23aad2fb036a251c40888451a5e1d5407980fb1daa24dc69783590f2a49cc5084ed587420e944dc89b5134e0c0431094710926122a3aac3730e6206643aa879f0f523b544dc836b23a13b56b358a1f060251ca4a3c37325f606d43b180fb126e34bc97589a72c0227ea49bd2eb13f9029e1c981b50a3e143428d851507420e94053893712a613bc05889470622248c1b9894324e6201476a873101e603ec96989390dd2124276ac3a3074a04f409d893f25aa24aa4a3c393014e254c264851f0a1a146c28a894311da24dc05881b5073e0e84939880b2292251c68a856f26d612944a540a7872602540ab801b0022029c0da84c90a1a146c2db91091daa16944f880b10192452440592671429442604a89ed14364e8c50648ab941a28544ff870b2af1221e98185d690ff26446f389f48727228445283931a5e229a313c8871bce22621c9c87f11160dc438b84c9072621dc0dc889709f6201c41591b1101a20142df84ef04e20e5491c887b0622221c31386211156206426f868d113921fe1c9887725f6442443f52398ade511a884c3a507464b5444e813d06ce48e21c9c89709de13241d183a50726221c1b99109114e1c4c31088a50b7e515c40288130cf6479c44e868109ca22aaa2bc71309ea12649758898a2131c8492c4393838644241c988a6a2130e841d28de71132187c24c8713062221ec18688a50ade515c27a43158bae0c5469791092c26564a884c8a7114a225c884856f10f60c44b3788a10926229c38884ef110e0dcc2df8621299a204c402966d09e959be037953ca99b147c00e83a3074a19ec25f889d0d1a1a0444588ab053e5332b36d66d11414426450851f0a1a0e7c1d2966d221243a422a8615222959b626c84cb0eb321dcb25889c862b175c3ac8314a6e74dcc5088717142d4dce388871314194c06b008990a27b070c1c7428ba24e0a2a3acc8d10386005c28a875903ea0c4c1c5475983860e2c3ac801b227a23440d381c3073e0e8492c817f0e420474ac98c2982420f8a468c1c3063a0e2a3acd613014a496437581c30716005c28a912705120c4c0fa43158bae006c0088c29011a029c97d88d12c264dcc3ac83152cd234bc98043158a3e005c28685150e3e16d4a8a95cf07221bcc366819f051207d418a8614acd359a450a5301ab26247450d8a1f0ade41a23acd65f036a1d640b589ad274626923acc1b50eb246c48a4880724e64c044f4566b851e4c1a468c01b002230a405388d125f60c4446288c92cd64c0cb0088e491a330a404688d111ba16fc45988d90e2e4f743a888350ba615bcb35cd2f11c130a6ac8930318522394468859d11ba16fc38585d1106a203446c81bd2cba13ea614d3032b221674286851b0b6e4bec9b981b504ca088c614537387460e949b94c29acda30a4b358a1b0eae26c2b35c5bf2cd530a64d289f106b230a2b36ca152cbe0dac81a566ba502136cb34c4cf14110aae7de8f8905563e4ab33d01520da0ad47bb566587460e949c956638b7e5512b30c71f25a5533638f94cd1dd54dce9b984bf03361b9c1c8565facbe135426d89feacbf236426688d4acbb137426b88d8acb71c9439b8064acb3040c2455655893e18bca5e498587420e94310861f130a379c4e24ca7ac9627224e0c25f27b923ee0758609294d175e2eb89d51382224c653805b11f659542bd84a52a7959564e88717037a16fc435839513ba4bac4e2861f093213f49c28809100a202c3fa87dd2292367c9ee804300e60084032873708631c9407b843109054bae1d083a523bb040c250848a994f27044ea889323ba329c4f051dd912627544e089d12bc2272405896588baf224cb2a89e113aa27040588271073e0e844e881bd0bae27249ef84cd2cb6202c68a914926d5175e0de85bf073e0e8c2eb964b119a4e8c26d808d25d64a022ebc3a507464b544d08683037a1c2c2df84ef072a132427084fb250234544668805100e16842b493a306b247e49f9882b237e175c8ee5655acaa57844e45655acaa275444989c1073e0e844e8965b07c615942658d14acb712944ee84cb0ade3452b2ac9d511262704058805b2caa27844e895e1139259660de80cb2292202c2659266abc30e8c1d286932bc1595e270964aacab016c4ea89c1194f329c4e8565393421a0496a89c8994f02c40de80cb2292202c9338ca724e613244e4964b119959461cf83a52c9f440c871845522215936052841eac97052c9b95125a24a4962b24c2c71f0d17be2f7843ca68b0c6c9a2564783824ee2aa8c313234552de0e094b69f1b0d34a994eef9dde0b1c78c4eef9f1a3bbc1588ee09f1b)))) (q (q (q (ReplayFast.packedGroup 6 0x254e4bb851f0a1a0e944ee89c513a2254c23084490c2e43124eec49513ab139446c49d19362272624a84971421271624a8a14936334bc4cec35f072525de4bb849712ee24fc4c2c49b13e925de0ab893f003a00441d28985133a254c4bb844901e23c9a4d0cd2f26860e4a4cec49514222666697835d0725261626489fb13ea34bc1c9835d1a5e0e4c38d8977130a27cc4cac13d276526160dc83a3074a4b544d393672bc227f24bbc39f074a258622684632171254e1cf83a1074a42e423c90b69297506cac6493f8926248a499c9a725aa27ca495c6810e1e1aca491c3a1074a596248ecffb1ee923de46c92b5114123b67ba81fb1fa10bce31882f2919b052419e48a589da13ac21b48939a5e0e4a254cf750952224c45283a521820e7c85d801d002203c422b8f28914b0e94860839f2176147c286861709ca113c863489380c6432c16082cb212a047479444a989523dd416282c70572147c00e850d1106375478f8f450c2a0c6c14f4883803a0044078483380c60e9441944a99eea018c1d1888309520ae416290a5023a3cda441c063074a0ae41628833a14e047479c44a99eea12a415c82c7058a018c28f850d09ca185c7a2811d216112a61cf83a32c9620cc254893f014a107c2da89ff09ae2822419c06305720b14856811d1e8512be10b924e87e71c841c64063873e0e841f180631d1a3dd40fc80170a2a081c0fe90231fa20fcc6fb901287e714548d082b520cd026e2df89ee80c70e841cf83e3119a15ec2b283a526e6018c50688a5142e53640de8809107e0fcc04d89951bce27e4185877887e70e841cf83e3114a15ec9b989ed141a53644059149100a1f748db80a712ee4c741cf83a51d1a410c82b93dd2636162c1f990650826113c83043f38a62095c2d391791065018e1d0839f07c623342bd93730aca018c1f980a711062594449897287e70e84466904f1d1a010c1cf904307c615ec9b98565095e0fcc44b88a129fa16fc0df9544895f27bc50885bf1fc50fce03183a1119a413c7468043073e410c1f18565095e27a41f98305288112be01395a30a6a355a1f9c9e912e62644a2081e505f60fcc8944063874223348278e8d00860e7c82183e30af64dcc2b285c10ba620bc41f84af114e018c47685350c9512be2b285c10ba620b48db83a320aa0e9482b8d831afe147c286851b0a2a57ec8e78a1111ee250c11289ad25aa27fc25791690c36187ca5e89f491ef0e7c479d0430496552a476c61b0c3e52f444c48cd87420e7c1f18565121621ec48788b311f9232637886e70ce522ce38b8893ab4a16fca1d486b9e8a115c8834803933a379c4fe47598992136c2668758872727441c989e110d659944e48803011a029c4ea8961112602bc00d851b037a36f406484cf0e9623348db80a5239e0914499822511d921ae401808d13aa224c0538961099236f44e8480393a2275444980a712c223242648dbd0726278440184df1391200e44980a713aa06f44b085c109924a04459871724ce4c5c1c9943d0a4e376440291b70e6a152c8e785850ffa2784435839509ca46044668685100523b699489a0919327541c989e12cca56444e4859d09962322459c893037a275438b80a712c21704057839313c221ac1ca84c92502499ca1e8e37100a202c98b85270a9246dc3ee87fd2292473c95880cb00e2162c01091810b52139426f8823119a272421a96288d5f124c7a043938d5e27441c988cd0992133465346af93a21c340538961112602bc0de84fb10164524357808d01911abe4e8870d112606f427d8805236e029c4b086af0b3a27542d291cf258224ca443c1bd273e13ea357c9d107262334479964b13921334459870d09d2221c053896106ea23b440c8813101a1eb442584fb09ea1abc0c3844b096923b64e88393119a23ccb2589c9099a1c34443861b11da13d4403882b11ed23ce4e8870d110e132447988f78c121aba479c4c91166274438684e9110e029c4b0837510a6212c406881309ea186c476c493092a52f44e248c9814e25842e08893117706f4940439387262742443c3a3074a1a0cb29439391660e4c4ee8709130a029c4b0837507460e9427481b909b6221c27c8805101a20649f996529167029c4b085c113a9221e24c92eb13890e4e4e881b90e1a0e8c1d2839325aa26842ebc13b13610e4e4e889c9062a59544e2431589b606e43868495250e4cec27c428591922394b0088c483ab597cb3488e4814f175c18a80a703aa221c1c984c907460e9445988bb25f647a48e6925905f61b9c375872123ce0a1446ed61312390a1614296012c2623da142ca17142226d4612926706a60a1245dc8b30386147c16b801d053e22ec47691cd27a6254c4a59601224a24aa45dc4e50a1a070c1c9851f0a3616dc27088dd0c2e0e7c1d288bb02f2481246eca1b121e2834501836927a606f43409533142d22ee0e188bb123a4f4c42695c1207522ee2d2938e9167005c16b851503f207d4286851f003a0a7c45991e924b21c84ac98e91023a47343088f111e3122ce286851f09ca185c92c87212b823df2443d6131a5e4c0c47288b311ba147c28688e12b2618442b7860120e1075605385d703aa0c523cac0b10b7e15bc93c41d5872613243ca888723d2248c45d83130a3e14344ce83691a5e0c74308899911e618040ea8fa09247) (ReplayFast.packedGroup 6 0x1a2a439c683037e3e32437c689013621b4980468b90da1a2404d847d0d1627d443f89ff132212443f995f290db0e841d28de713e6026c34487090d06147c28681890c1e0dc41d185ff10da27d443f89ff2be610b43d690fd21ea206421089e890db0e841d28de70d171a2c344868301360d4ca9981bd11311a2e344809b06a646643419533037a2272344c1890c4e2394b2b8189142a0624504809b233224da313c51f0a1a0624307839f074a48140ab88828c3b13b4a614189abc206222a3c39f074616d4b2644339d023ac20c4c09b03122834501919925d627e20c4d373013606244ff89e509d2151c1b8847d0b7e10cc40986870d16187446a81b909b248a4311c8072362532a30ec5bf10de1a84480847d2a4220443dc880b106206fc1ca83872a8a174c1a485670ad64602219c47d100a48a4a90890111a906269b98371013611f41d083a509d61a34219887f12a6204c40c87af0fee1eb430e89911bce27d4216935d090623640c4862307260c2caa746239daa44f230ec4eb26e6254c04d887f10321fdc23e8607892212de97589f4892310b4a4f4433a6e610cc34684eb06e2026c8cc84cb0c4e18842488813100a515a248c5bf112d10ce0a1868d06e206f4669809b08fa569440287fd037a13ac35084cb096e12d4219849110da181c31088130b7e278a303c47d2b4a202c4188805037a0e5431188130ba250f430e85830ad619048c091971afe029c4ab449188fa56944088805037a0e841d286070c46204c30d849101e61d8c05889868c4716fc4c3460788fa569440281bd0c42204c2df85c112ca029c18291968a8f0e841d2861f0c422622211d1650eed026e4708a1109d221cc23e8395142e4dcc04d8607100a202c8db87dd229220c43448813084625ec45381bd239e4fdc05795fb25fe161406585270a8e15c44f7881b25ae1c9c28286230769108e5088a170136108c5028607100a1f744059149106220443dc80a713de229c0df84cb2a9e55249ee80b11b3e50f40658527004208348f946898c0e202c4189149100a1f745088423140a132c50b809b10e60e5434086890d0a26d405389ef114e55249ee92991b3e50f412f85490a4e46024dac97b0846281434689b50c0e285c9b98a1110e6229c23e8395037a35fc9c548e186de0dd4053897a8c0f28442118a0509964dcc23e84f48847108cb2b88e088472844af08a1f09ae0e941d192d5136a1a0c2538a1701364dcc439847d072a0e7c1d081b924520d6409d8805100e4ddc9a48f8b0f461f748d886070bf616942cf92f913c212a4038845908da0f6c86f90d521a227bc21193109d4b1114a904dd99fea3da412890289aff06f4ab14ca786264f9a612c35f06161eea455c3a3074a204c9f9868112ed07560ea851f0a1a146c28a8943114222ac46c4a1b837a49b24fec6e9257921fe1d083a50c3e188443f49f389da13ac4f949fb816227a24f0c3592479261e1d083a5130e379c4f1462787420e943134969828249da401c71308fa0e841d2864f0afe1884401495787420e944ab8de712d1272623e891d095126264f98de71319248ea8d880688fb124c491847c920347341c9447d939211f44f08a1488fb272423e890111b20074008966513fe134c4c449e192020074008965d1311272624a89c893bb0bfca7149c993ea2404469801d002213644c4c0f108fa0e7c1d28eab1e66261622690dc9203124c4c2847d139212c44fa964b13e6132c4ee898912020bfc4f0832110b20e4a4f0c47d073e0e9485484492141277625889012b52493c053830910b1272623e964b139211f4249839f074a12544ff842d0962242c4ee831b2b52493c0538309226242a24eec90b08fa005c28a83a5132207d417f89dd21523ec47f7811d03fa3a924eec493073e0e9422d8faf22623fa408e81fd1d41272623e964b073e0e9424a8eab13fe10b4797845f21b926164e48984938b16fc7ad49b1888e3cba4d0c2890ded24fe7b48db7203d11f620a847c92734274230844921551d560e0817b034a04b2258c06f0ea912be191961688fb12c423e8939133212bc276893f051a124c1cf83a107c6104c02d88a113d202c44d08a1513aa57840da89ff092e04f4508924d019626443a580fb0e612686058899912a612bc276893f051a132438589a111b213844ff8497085a1a04508924d132218a440988190e961eb49a680ca934302c40da89a1014e4a9497149a1836a02c44a9851f0a1a146c28a897326da032c4a1874b236e4b0413c499986de0dd40538972896312bc24a8a0c88fb24e423e8413096125de4ff92d5135912c628f850d0036146c28a826f1286091489a447f8e32174a23ec939095e2284053871906de27a44a9856509da124c1d183a50376510405885d305f60f7c41a882d0fc6367c95891d508fa11fc8b487310cf612c426389fe92a716fc4f44939892a12be249892313ea132424d89fb095e234c4cc89a0895f126c4fd8939095e26c249cc49b13f613246978939072524fe49f897712a6234c27289c5130a26c64d889fc930b26144fd49c589ca27f428f850d073e0e944e289fb0c1e17fc4e8d0c5089242fa4e2cd2f072613244fa8939a5322262257c51f092627d424d89fb1a5e0e4c38e81c1003a006c008835b068e24e44d3939d27520a7ca9c8631063656a409884af0ced)) (q (ReplayFast.packedGroup 6 0x184449801110221ee4210801709021c641ad8382802301841d2962b0842092c00e850d0a3600440ea81570726006c2db95e113ea27fc07880eb0826371a00dc1d5072610840ab824b002e11f400d851b0966018c4e4805b048a029c38c88f68727005c23e81b929290756210848306d2005c2d2850d0a36092c1d185b7090212a40ea895310a907562108017090201841c983211f2e075448544a9802e120c385847d2b4a1d6427a448387461084240806108fa2854a4b889287471084240847d09060e8c46080a7292e23621d1c48300c21c742108017090211f41d192b31a5e0e4ca4b835b12a612a442a86950b3a275436544a980c2147c00e82a1249a0e94b1589f30842005c4a9897313ea27fc4d68991014e18a41a787a4890710841258017090211f400d851b074609c4122848307261c64a4b835b07061ebc3d188d925664ca44ff92c31359120e697806083ab0e4c210824b00c20c7c0ea442188fa12cc25440178906005c258851503ea243c2108061094a0f7c23e945e896f1c6c75244b3894a0182258c0610636120423e84a520451086030847d08411246314849088df10540bd439589b2532a0eac06107261c8405383a3074a0e5496a846f1a460752240c4810907018425284b08903018423e84a500c6016c240887b1216243c0de8717054623f2240c47d00c212940318f7504120f7c8314421894a018a1d0c3492a810e5628f850d0a3614544d688a112e6250c50692e110ba236489e8a14854702c46a241898af6088207ccfc91cdd026e38684f880c31084af08189013611f400d851b07420e8c1d2806109ca151c1518869135a26a44458395048e1c4c26581bd25d643ec8799009102a269c2c58809100a187c3fa87fd0906063c25a868501f10a8e030842109ca151c04d847d0036146c9948245014e0a8c45084b7073f181418595248547108403084e50a8e0e7c6c5801b0a361084994824502921a541bc847d0a3e14340e082a32ade05fc080861522fa5944364827d024227f21cfc42100c213942a3801b0a364ca412280a7037e062404d84cb25d61fdc3028ce280c31084af08061073e132c26c88d4873f236426989fe80c31084af0809b08fa0184240899910fe228446c89ff13f612dc09e81b509d60e7c4c8849101f61d7a1cfc8a10842026c23e816707260e7c17d86052a490e7e21081670726026c28f801d0a1a0e7c00883a50c2a03c41858e76890311f43898815245206f443b4167838a0c4c1c7406182ce018421095e1013610b446a860501361084af089ff101220fc23e857f05f6492c237d5cf0725059e0c492eb0fee4bac44c88d3027a12cc07584b7037a026c389880b1062201c8d888050fba20243f884210d4211f423a8167012202544fc89e3016216fc2e893d725610e5621095e1031226a421692eb134d03e6302883f0fe2026c23e839508dd018604d806110124bac469860501f1018640287fd101220fc3f887f50842578404d847d072a187c240806110e223644ff885f26ba161c3688685096611be325847108de1524295803124d112ce302809a80c3026c21095e100c22354302880901f31fc423e94ac80c3026c389847d10121fd430f8483031e20143fe801d00220e9425984b50b0e1a142e1860708da018432280f907b603c479e40f988fa0e9403183df22090186236809b0c0611f440487f50c3e120c07c8481107e58642a4883308421a841ca83a507ba220c79d8e69082610540138061230a3cfc75787bd22f6141404a88648d13009c6ab4607874a0e7c82045c388fa026c30f8809107e1c4c3fa84810c96152440287fd0906063c25a86850966161c3f8839508e211bc018852b07521ef428280eb10c910864018a150b86026c2ff870910061a2c277851f0a1a183c0c483a107460e944d6899910fe4b544ff84d12b6221cc42588ab08421a2420991008b87200c0c483a3074a170c26889768b87181c2e147f787460e9449945c3813617fc38488030d1613bc0c4847d07460e944d6899910fe4b544ff86810d662144425883f115651c42e189730616029a303c8030d4a22744c8899d10060e941d18189135a4b544ff809b10fe2664384868b09de11f41bf80a712e6170c40c87f70c0d22761d083a51bce026c2ff88030a3e14343078189002e006c1d189ad13ea4b5408089ff2b1610b42738e472c8e02fc1af80a690e743dc20990f8900711f404d880309ae189c40887b9101220fcae081890a3e00741d183a5184a0e4c439829f112e260496a898d27d2449446248978c420c04a38487388fa026c40184d70c4e20443dc8c25194e0e4a401d5c10312026c23e83a3074a26e496a8a090996189c404883f10060c2c18688dd07251a2e04d868b0bfe27c2345c189013611f41d183a513e226944f4870925aa13a426b862713ca20244028807101a1a043fa883f0ffa20acad8868b130e187c437c42d10db120c0c792768d171c2423e83730c42192c40c85cb13d91a261cf83a3074a436487d845521fd189e38984f48547147c00e829f27510a1685e845521850626344862703120c9c04d851f003a0a8c46c887307260a844a3828485471a2cb25886f0d16592c04d86890e121a0c28f850d0312183c193847d003a006c28d85ff09ae21cc43680a705460924847900b065249ea345c4e125d6) (ReplayFast.packedGroup 6 0x56a43a987dd1016260c4e192b124ce0dcc07d862907ca13243988813095604d433d84c5138d1e2628b83c90ef71d4c24a89c28ea7040c99f46b98126087c2d188f90d5f073c7484659937a16fc38b80b1037a124c0e783e3075a367c8d58e370fca1f743a9882d01964ab4102845b1ea9177e38b85bf244a4f722edc21f111e168e11783a1839e07449f782830dd64cd216dc0cb03a6073c0e885bf1b3e56b495892ad0ba60e642b285270ad208147b28f4f0f12176c2ef8812843f1c6c0df8093045e073c0e893ef05061be42dc86f30152069c0d5939125421edc3da87511062087c96480cb011a016c16d89eb121a264c18187ba85b7073c0e885d31eb615942ce8fbb1d2253fc474421f845e4fbc37c939103a2073c14181a701521bcc2dc889511460b6c442409381261fdc0e7821f26260bec10c83df27f9087e3f9822f0fee087c0df837f0b1622241d086ae843f06fca4a880b0e2e08bc0e891972a820bec10f84330b45087e4189149039e16fc90985d300b6087a049c7f7037e1fcc38b822f039e07449f782830b7202a435c809325924a847ad808d0f6e1ed42ce91350ea220c4a7f8935242648dc2e9409383a608bc9f786f303a2073c14181a7068a024c219c267082e54ba049c1f90cb2024c21946b983a608bc9f786f303a2073c14181a7068a1be49c880a90b721fdc1bf87f3112a221444482db06921abe35c887c85b7074c0e88345111206fc35788a905b621d43bd880310fa16947ad4803814a53fa3bdc59d08260ffc9d784c511351abe9a192a10f6e1f8c21383e5099652c444d45a38b161962219c22f0b160d1c493409381260d6c9f840938b7e06fc38b81cf03a2024c21985a304be097412b92a11e961edc3da87510fc620c49098d9f0ba61dec24c91f2886702341bf822f03a6073c0e88f5b1d521abc1a483550866094c12c84c90b16449c8968f5f26120b644bf47f7845e073c9f786f90fee200c44781bd10660bec03794b9043a27642b283c90ef24de44e14803900608ba3fbc1cf07ba0f6c10e47f3845e228c9f786eb0fe64b4c4e947f3845e1fcc19393ef13d60dfc3fb834d0696192c50c951911b50b6e34181bf06e613a409d927309b6201494a87a30e620b6c19a46b98b861ae2419c1cf2a69200ea4393ee8517073c0e884e52a32029414547f7816206f40e781d127de0a0c37c85b90de6069c0d5939113261eec17d95348f771c6c1b787bb252a4c4c3db84c909261f8c2148427075a0f9424784c513ee280431480fb09551fce0e981cf03a24fbc14186f329d226ba16fc32d05ba0b7c91d47a5893652723afc61b05f11d6605895a68d930c8428b44b383a6073c364834b0966233a364c1d3039e268c259d3dd22921ed48ca84b305f648b235cc88f11120d2c43a46b789b64d0a357c22f0b161abc4a0834913551abe0df92808d170d3449343558b16198449788cb06aa267a330c661116e0d2c493466186920d844634357925e277c1ab899e8cb324d41a489a28c9725144e98349135d181e187856f002d162e0e981d1067a0cfc0d386f32ad912ce18184b28b0f06ec4e244f9869a56321c2c7f3109d08be4ba864b070a13e44ae858707021ed4418822f0b3a258c2c4c5bf2a9108be117891f0b12074489a458992de13e44ae8881070a161c32583810f6e1d4404693dd12c5161e27c895d037e25ba2bfc1d10a6e105c7ff453783a20f121c2c22f123e13e41ad895c82df074413382650b3a02340b743318b3a53fa117c58b0afe08bcabd88be845f03ac27c895d06ba06dc4ba87190c960e143da88310f5e1e8c3d987970afe181c4ac813b0d42092c2c394fb066a0b3416883310db6162429b8071045e458c4118d052a91181e0e981d12465161e27c895d06ba06dc4ba87190c960e143db875b247e0a3c4aa81d3039e13242bf858b0b6a040491182f88aff162c27c895d12fa181c45f81b706ca15fc3db87af0eb61e8c2c3896b00362564983865901ce0adc28a458789f225740db857f0f6220ac3db87ad0eb61ecc3cd864b06ca073c09e84d50d02161c8f58169096a25e415b842b2b5258ac4aa936f12cd196627c895d06ca06dc09d8165011a54ba325c4f912ba073c18582fd12f256a44aa460792fa13e44ae854712b20d34440896f09ae4a622e1c0a52a5d162e28f85210a1e185a2c3c4d5125515fe27c895d06be074c0e7883905f60bf491689548a8f074c0e888cc8a3f07442da82668a37073c7e544f983a6073c27c964312a913e6697851b09f225640e989790a3e0a3c18090748a3f0c744ba84f912b225e414788ef0a36074c2b785172109146e27c895906a20d4c4be91cd117d143608e8e7c89f3074c0e888cd117e14842879233067a0cfc4be819b0dce0dac8d184f90a1a185c28ac1d31e323e82286c97d09f222fc1b585210a1e073c08e8d2f063a18444778fe71f4207f474f44f98c020c844bc401b82aa006a259c97f2c22230a258c71b2b4d12a635c86d10d6d120e2ab82172405120632c86610e0911f67ba844d1ee510862a5852d03fe15c21d2c5390a563de21d1c6f90dd619ba1c9d24710c21abc43543838e1e50b41c141d5a24240ea0b0c46108964372053c45d08b6111c870406389a6137426c8c6a80c30584924401d837206dc0da8a868037074c0e8869f0689005e38c943e8023))) (q (q (ReplayFast.packedGroup 6 0x92c0e381d303a20d8c1b68357119a232a00dc16f038e074c0e889df00360d241b089b7119a238a00dc16f0126074400d89190a36076c4cd83a1264226da00dc16f012614840e9850f03a2006c4db822520023d8414782b51336401c1798610803707447fb82d905f6071c4ef809303a6074419e814911c606dc1c087af0036281c27583a113360cfc33d8375039e0c8c50e87150c42204c13a8fca85b305bc04981c713be074c0e882d9044a26dc00d833d0742052450381351336238c27581b705fa0b743db838085b3074c0e781d11f8a400480182d9245a266a18cc97f05e626ca16dc7b510621edc3a8809303a2552416d930a860720c49fb42e1868e0b8216ec09306ea074c0e781d105fa41d47ee900305ba09cc0cc42a3866a0a8c19b42e185fa0cca0b7c1c703a607441708303129e05bc28a8365067a052445b416f82de0c6419185210a1e184427c903a863320cc0b7430385c205bc18c8303063d0c66290850f0632170c471835d09f240ec1918610863354bc052831889f3074c890431985f60d7c27c81d104ce074c890938d0f6220ac0db870f0b3a4da418c86b089f30d7c19185210a1e184427c88de8633074c0e8867b0d060cfc4d542e182de0b8418c83230a190c66181850c85e7074c0e7831905e514360e389df0a42143c4ec861109f3180481d438383a6403a181c57b27f90b860e3892f0606071c4ef854706d6232a0b7c1c702de0b844ef899f06a6071c1c188f885c30b840b781c709f2253c493887d0a2a1c3c0dd958d1ace143227cc1c72a5e0e0c052920c8707073c7e58f6b1eb207f41ef8e8685c305bc049837503a6073c0e8891911ea0e0c38788791f96359c7fb900f015e06ec27c827506561edc3d7819927e603cc170861b05f223c228ac68b125d14363db87af01260dd40e981cf03a23f2c7fb900f03b609d4139832b12424fcc0cc84b38c36539a1c1c919069a23d2181c5c3241905be0b789190742266c0e981d1067a0524471809303b6071c4ef81cf06ba3f2a0b7c1d303a20cf40a481c702de0c0c1af88ca86070dac0b7c1c701260e0c18181db02de23a21c1c1d303a20cf40a4833f0cf60e8400d89831242262c46181b709aa0e0a181c1cf1ea6074c7ed81d1067a052419f867b0742006c0e3830302de0bfc15a82b31fba3f9c77a83250cce14320b7c1d303a20cf40a4801b11f2240c457870f036e05ba1c1cd5b05b64bca181c92f11d224ec45b830309aa0ad41c143a183a6073c0e8833f067a1bc4a4c433183a23ffa0e3c1c7063a0a2c18fc52103a6143ca67428b863e0fca0e3c28b038e073c69785171d2108be0e1932c838f0e84125822f0126074443c890d123206f42e081c711ea0cc445781c3096636f416d928089671324266890302964c7a198c68303a20d6426d813b1c9e4a2416dc59d2ae9071e433809303a6071c0e888cd0e9e49cc457428b8a42074c2878d2f0662145c30882db1232244c300828b1efe047428a42db8a1e148430881d31efe0b6c08e8a1d1ba2286216dc09303a6073c7bf811d1dde485c3008f1105b6265a1d0c22f0126143c28e81cf03a216dc7ff88e9129e21f44a2870d037a4bfc933927327be132445b893b038647a40a586c902fe0474748433183a6073cb2142db83b63d4a151c22d0a990a2e0e981d106a60dac47a88cd115d08be509822f03a607441a9836b1356233446b422f920e073c505822f1a5e283c28b856f1fc908be483809303a6073c0ed9643131d087e0fe8e868127024c117821f0742273210fc21f045e024c4f381d105164fbc44f85b9141606ec9f891331eb50a2e10f809313ce250444f81bb141616fc9f88f5b011a0cc210fc093045e162c4d585a3139a0d241a6834b1282284c14588d68127024c151821f0b46176a10fc093054621e40de821f0b46550447c42a3843e12cc16d864b05461594aa1821f111e26f445989d28547073c748821f09660b6c32581cf00b60f747ab9313111e26f40de82a30e2e274a325c1cf0c960f741ef83211eae3f82325c6af07b63a347ba81cf03fa3f4216dc22f0742087c16d871b2a4220443dc830923290b6e117858b043e13a444789bd133e06f4058837113a61c5cad285bf100a202c97687dd229220c44e082da8967087c04985a30966176c325888f137a276438994a5101620c494189d28c97024c2d184b30bb6145c10f81cf037e1c6c27e88110f72465417d8f5707ba39aa2edc22f0bb623e2259c0930a2e168c10f81d3039e12cc47c891326260bec182922d11e112ce0e78e910b46087c0e7805b07ba3d5c989888f137a27640de948d0545087e2d1821e86ab0d544938367118d0d561a78351116d087e10f8355045e162c25994f9045e162c145951d143112ce117858b0c9512ae184834711e90d56117821f0b160d54447834711110d56117821f0926024c0e781d10956176c35c85bf0cb212cc2b283df06aa51040e0828305f649d235cc22f0b160d1c4d14659845e024c2ed8717039e3f549358758896706f4117858b03a212cc052826d0612167475444b3a41a12cc2da808d29fd176e2c588f506920d341a588e912320a2c45744ab91f21e2425583bf07961962255c77b0936276210fc09309d2073c10f85db037a168c4de88f90162274c38b85bf0f121ae402d83cb0f2a484c4ec874b2292) (ReplayFast.packedGroup 6 0x1bec30987bb0ced220e17d8d4091030bec37d81af03b20bdc435887f90fa0af669c82bd1a3121f616082b91be921ae17d877d1af234441528d1889e334ac15f8cfc87f311e48c443cd89e213cc1fc942110d633e21c8c3cd07a60f341c8844708a61cac1e88411199d0f3696883918722480443e8e0108d2116c67c8e3b0242373408f8c9f079a363c0e48daf230921f61c8920110fa0f4c208872b199521f61c8920107a234fa1c8c6ed0dea13241c8887d0d890e461c884f100c621fc26584d1160921fe278806315fe135c57e487d910221f4a14887f08d6338243fcd0708d221fa440c451089e21fe2078e1090fb391c233840f1c0121ee01f965a90f306bc0d183e1025121d6072887180d2007a2e1c1bf0932187c2e143918992068c0d484f1030202944388875072221de26b84cb17810e460d484c9034606040bf887110ea21dc26b84cb0dda068c278835b0722312243bd42910f6379243ac1a90992068c0c080a510ee21e443a887b8822113c6ee487989e613c45da842d177921d6438887706d221d243bc8710992068c0d4817f285206040528de510ee100420b8d4f0d5a2f1c12d8d2690ef13c45de836918d521d627984f118ce10b4635487389ae2a4a438c4c9034606a40c086f50dda105c36543cda852380471d8d270a7200cc1d48121079a0f843e38dcd1c2a327c39f8043040e0192435ce470596349a1fcc3f919ce341a1fcc3f91a8519ae02080430cd521a624d922890cf0c6c31895a90cee155c95d81f3025e44ac8e548658c12137435948638c52527a430c5ab0b621482345c085024651fa1dac3b5041a108a083c68b020e122a42fd18b25a91d0e3da88310e161704ae493f70e86174a33dc1350cf60d1242ec095274121469ec8c7490731a4ca3e48338e82502239ece21004a1cf43b848279e863aac799481d837a0322401c7170ba51cf639e80648e8716842d285c1037a02bc38b84e906ea1edc3d7880d0ea246dcad284fb019603248e7827b0d46008410280710a96204c31f87428fef3c3c77c82b51dbd1fce8d895b28fdb170400b47e5881604aa3ddc53d0c2d1e9e29d85b680ab015470247958aee15cc1d046b18e16180418586b125e250e23c4c1550d3e4f9422083408ef713c45b08b63027a1c6c9d9475f812a4b220bec54702f90226044859904891b260e0921102f512ae1508f7e888b2d8c222871d239a2d3c47f81c101de03b436482fb05fa2ce41bd81012b5249340ec94530d2a4ca40a487590b4612ac11f81b12576378c0e4475983b247fc2ab81c88d9307043b6914316c211148e68b4f0bea039c27291950f661e5c364835b068e2c5c9c18b448d930b4414693a9249a2d143648b38888b47345a781bf0eda450c5b08b67245e132c18584452ac91b263d3918e8d7306f4a9946b5837a49ba357c53d0bce199c30a468b8912395c319829e876736cc1d946618fda209a32cc6f90dd619c2325c4952a8518ae2ab81cf0a7a197c8b595b50b2e0e82308c02300c915762ac855c870b0e1424845db86d247aa2e1c30b2a624fd2008c0112a05168e00895fc8b170044b1f40cd802203322bcc0110af115fe00895de82a700440a9454d802250722a3c011265d14de008919a8a470044a4d4521802256ba28fc0112b2d147600892d88a370044aaa408b8022022a14ac011052914560088e248a1f00449b0450d80224bba27cc011232512ce00891e48093004402444ab8022218a23fc011238506160088184887700448d2443380222072082c0110209102e008914487df00448a3401f8022007a1d0c0110a450e561a9918e870758247b343578566405a1aac56f2b410d2630484d70d6509d60dc8274866f06ec1c4433583720e520b0c45d02c10cce2e0847e817b06fc8cb4059817a0162198c71b2a410cb66e58d0a86571a4ca58431f8626587a18cc1bb2a9d053e0a7843a85e718acacf42df8e36554a16ec01104e2024c92842db86b21ad216cc1b91f8103160de80c484eb1c349a4422985f644da113c30b28ed089638693d4838f1194753416f868e54aa07cc0f91e9a3da41008e6c803705bc00d91cd03a210cc0e341dba062113c81641c7838e0e0c11281db01260dd40e981cf03a221f44a2892f015e17040dd871925523fdc7e58d670f5e0cac196873105be204c079875f124108960ed81c70126074499041db838e074c0e8801b2466024c44481db124e26bc112899f1ed63ffc29b8ff70376167420e840b0452089c4e2902d07de40ba139cebf049a3aca0e3c16f003647340e34225803647340b741c7838e0d1c11281c703a6074400d9233012622244d781bb0b820d6c49382db2a9e0c2c17e8318844b071c0e981d1003648cc0498225111226bc0dd85c106b612ac49382db2a9d08961a381c782de074c0e8801b2466267c1a785c3125d05be0b7801b0b6a39e40b7c16f03a6074400d92330126073c0e38927116e250409d81b905b20e0c7e5832d04ea09cc1478921044a4c0c49742d983a6074400d923306a90896274809306ea074c0e7871b25421edc3d781990966204a0e3c1d303a2006c91983550afd05be00d930302de074c0e8801b2466076c0e3892e83b7147c00d416f8496074c0e8801b24660d540b741c78cc23fda0b7c1d11fed006e00d8417066205ba00dc01b0a6e05ba00dc01b02de)) (q (ReplayFast.packedGroup 6 0xf14139825904a63d724cbc24b25ea265a4ccc84d1ed63b1412e9038932f354c9d88cb8932714ac2939048932318e417a498f8c724b2a4bdc1c506ee46448ea897a931b1384a5b498b92f608624c4c1af12391a7634e86990f29261e01c812e93071c4432949818e261c24637497f8a6a14e4a838fc292fb24ac7a3497b8aae1c0a4bcc27f043125de37c86eb0ce525d6290866e92e7136ca91496f8b1e16da4b5c69f28f52206390888092cf16c42d5863892cb006405f41afa45e06ba4b1c89b03dd257623f870292b350bc14f49579b52067ca5485110e05255631c82d692a7013c0fa494f894257aa31bc71d0df5041e8c5810685c70b8c31b83a0919f233c62649478c420c049e248af9dd222bca5d8fb8928b14641234943837a1ae436c8e4a92831344621493b8996135c6244873899621ca32cc5a30cb10ed632283b4926f071406b493586fa15748de4933926611a423590a29267428423690b2925f119c790492b88c6119422f90ea924f3c848598459215118e631c8635074124860a984c4923f1c1430a49198cb6198c16b487d838221f2489c5910741243e0428e08920f020405f4647920e243c86786472191243e3228649219524360e0817a92173aac86384691e5119c62908670920f426c84c86432129240e373834092031c7436348ff834e067c0bf48fd804e23e6a13918491ef01f447b936286c74f841b08363156923de03e84ad02ea014c27c48f583821faa14cc299074123c6290843291df102c43548e98246045439548e5824604540d848e3862e507a470d3ad0d17020434548df8a8e06c246ec0db003d231635386ad20750e0e462838290af150c42b48db91b63aec2938eb891b714b42998edc91b31c7421d86c491af16fc94748d5857e0b0c7be48d3881645fa467c30117fd23367be8c1720e5232e5298a4f060a297a463c57f097d23161658f1884a33ddc7fe825120d5021e9e590288107021c04186f48bdb17b414f48c38afe1312460cf751e0e0acc80948bfa3a61b54a1048b3858a0b1c78748af9dd20b2c159908c91570ae4153900e915322a477b81fb1e3d22a615982bf20ed229e0a888a3829a007a450c19f25b9227e1bd81010361219e18d8631094a1c7489d86730ae615dc2bd85a308661714433489da9060c3c60044a98bfe1374254489b80a6013c0d845f381c617cc6f6489981ae05c40d84895891e567498748938e220c1c2b7936f22be1932447c0850361222e34183592be922260e1925a910b3df4838820b1d29220e191812e910318bc24f867680ab0f2c1ee848e809b013402a462b809a18aa2aec04d0ab91a2e026868a89030134240487f809a570a43ec04d2c81163e026858e90f30134b22486b809a591a410c04d29e11dee02695f08eb3013498a473d809a56fa28fc04d0a3d1cae02694f68bd701342f54705809a56d2381c04d223d1976026865c8df70134ae340d7809a035a37ac04d22e91bb60268e508bdb01342f6466b809a4ee227cc04d09f10126026804889e701348e044ad809a45f223fc04d23fd111602691608867013423f43cd809a45aa1c8c04d22a50bde026843285af013438241b1809a06c215ecdef2abd080e0258217256d0726285857c8353144c30a41a384ba36da026c1a3009a06a46b482c5095906a60d182bd009a1bb417b83cd1a4e049c2268d2a809b0af40d184450722362c0268c931902323416285e918fa036ca028c792b761caa026c6ed009a068c22283911b1607240d4872b19c204846d894df199d06a615e83cd034611141628de51bd619a40d4854308ae37720e4c2bd079a068c2228d111a4e0bdc6958669274e150c6a3404d8dda0af40d1804d05ee039c37a404d8dda363c15e81c9040a01340d184450a5a1bd40738203197613cc2b8881b10421dd43b98df11c420b5c12d945889e7081433581a3088a13cc91783170efa1cf412d8db88deb124c64c46ed857a14f40d18667088a4e9c6af42bd9b360af46b444f1804a01040fe8064857b13c416382bd08aa347a278c3cd1a4e391c1638de4879b10ac90094290799068e0d18d62888b35a41568d0c85ef0e446c5920119c21cac6938121196a34ac20d84491a3d0af61c8840d1b15080e67681211bd60e446c594291bca1cac660841b089237720d7d63516e106a630a85e91b45068e15e887f0346363c10181c883470bec0d48879034613c20d4c87f0a7a0af40fc82fb0e061bd40d786ed03521bec43594c705ea0bdc2f49453274e1d641d083430cca08fc43341a3892621fc17d81af03461bec22281d905ee220a222c87f05f606bc0d181c90a7a04b443f82bd03f20bec38186f5035e1bb40d486fb10d6531c17a82f70bd24e9ca2987590742219c11f8342857b111415e887d088b220417d81af0df6072429e84450cca21e4a69886a888b0bec0d781a3088a039c09644459102072417d86fb035e222417b8557298e14f417a85e907420e446c592010dea13cc0d181a9088a34ac6938cdb1a12036ca298d3b08f23464a0283431a6a32d411d825f162e085c098444589e60bec37d81af11120bdc92982f50bd20ae4445888524021bb427981a3234635046f58de11bca11e42228b4f0ef62aaa445c2fb0df606bc44482f51102072429e857b274d222617d81af0346220e435812c9103220444148858dda) (q (ReplayFast.packedGroup 6 0x2334920857d0a7e021c58f8b13161e0c1449f48cd92ee1594100808716362c7c5898b0f162e28dc0dd88cc895b074401c807d281a102c25649f98bd627e24bbc201038a46bc8d1871f039206bc9329118919b0c143bc462b833e49d2100c2bd1a8203e42ab9621026207041008015001603c40974087967e021a100c0f90aae5884098819f0402073cadb92b7119a49342bb862b1a7e25da315cecb0c5634ae8918d2b1a7240ea466c0f9256e56dc2ab96210262067c8ea812f0392233476586f9259623de379951e919b03e42ab857d0a7a356c90e95b72c4204c40cf812f11ee23341e48e5713b1233650f8461119935066a090229abf2c7458a95cb153d356e29f92269aa744fc1f14d4f9d2639b412e8e5e9a8f1e546a2c5950b2e0f326a1d581215d350674682071ee934fe2f484b2886715dc219455fa27e5204ace44338cbe195c21987050f7512268b8913f0912122c2af94809a771704aa24d3985823daa69acf91212a0b1c85842a181be0a82695d1232039347e9f2918b2bcd228e19f8341047a228a584ca031612347c2b789b098db553c1c4948d18d926d603184d71369341e34e833e9363341c60e835918a92616a318ba2904f3aac413845f1361209e7558985104d242e48590ba92fb1d44909492b92fa24aa63cc51918f1349e62984cd1889348e60c8353189d347e5018b090ade2c2a68cd5292b4d344e24f8e56870b2ffc6218c3b070a3062688c5c10b7e2b3a686c2ad21153426230844b2171341e5858af499fb42fc1658f2492ab1afc35d895496cf06945b3415382a6131a50bc2af20190b261648ede81bf037c50b4cf98dfa1bbc33b4ced8d2a1bb22dbc5410b1e1aec2db4ce79dfe113c7824ce3aa1217a44dec0e101be26f414e42b79df640ac15b900c99c30b1466dc2b3201d270e2a089c2999f07249a34ccb8b46139a476d3c711d92bfe2318efa91ab235457f49ed8e3e27b24e2d4d50e0922be4e288ae99830ba41c14c6b98d600c40168eac9977198c38248d591aa3b7c1608f0e85930b247be4cb5884214b497247f78fee3de264fc6bd0cdd326630684329927165c2ca8918938757442db47f793863c2a39ec6c319d50e0e1c187f68bab175439e4c8f8db64bca338c71d0ce125561bd89548cdf1bc4373866e991b103483041c98a260722640c44f220d31fe8158efb08da407a63ed59b18fa410c233906092eb1c744ba4c7d88c21174822447d88fa3b7a63cc50b0b6d319e6339046845308a4aa390270c8640aa63ac4b3051131ae76380291dfd0b6e26e82da98cf3f340ff8f6c95cf15bc5734c179eea3b3c12c9032980340cc83382c91e0d2f065e082c5055a3c5a5e0d08505663caa1abcf0b06ae3de2407c80f22b6505a5b3c19d02f525ee101897a91ef36a447b486786f6219a449c62911251d7e1b0875e96c31374a57439f892e0e7a432c36b10c90d2638683488023006c008454d8036153228fc1c10a3d278e1ad94d0878b0f144f1495784fa255a291c5370a4507ee0fd8d6093031c444c048698372483a34bc71310d1016607f8058829f1a5c0a7447f83b211fa4a5c1b512952d1e6df959c83c3072c0f048fb8e224f3a281c36b11f510d6281843480eb073403a4b458e224a0a2cdc25d0b352ce61a993748cbb0704acc458d8b1a197214ac1d305292bfe77d8f69059640aa549cb3f1bb1267e4cf9032943f3db4824825d1d8d0a660a6829892fb116c4be492b943e24acb194a1fa1c6439c2358f30943b3bfc7b682b3202125f6230897c93f73da477d82b3201923b68218f7511da36da4c8c5e913f50bd616382b11f11041617a94c702090bc64c881cf05e128668fb84c68a3b531c28e429980360a641a14a1781c206c20fdc2a903f6342a50ac10326f21bf439e4a1394260d741a88c1894272bc41a38ae294232cec5b98b712c022d1a507d33702d928365b9836b155d0a6611d8299068105be0b7963694170fbc24649f993f2476a504c0850491281e30f9618940b3a3c7e981fd1eed280e574956892471c3449184fa94030c2c58f49ff85fa2c3a1e7c7530206128c1e7813093fb18bc89d42e385c60b5a1c1c0e70705278e4f194bf175909d61ac8274843f3dac10f8fca93f7179c07249f98de20b8a4bac52112ea1aec16b49f7861a0c245d549f5913607ca4f9cedf03fe3bc2476c8ed204527c638986050ca221a24f7c705268d27b634982d693d712dc5e249e98de61b2a4f2d1b70171278e1af835d1595277e4ef89e31f3e081c74e49e38412083473849dfa1323e3c1058e9693b327645e284971769276624d84951771080615489d9040207ec63f49d98552323c0fe8d1293ab4f94220896a93a707640f8847f855211fa4e6c4d1177927267ef82051d31271e0a984c084a73adc1298f62849b09641268ec0938b11041c945ed868605342f6833e849f401476c824f1f39270e16590709383136426b8ab4857b0af49e8473d8e7a57141d049bd86f206c2099c1331d111b1e00d85a30d8d26e601c80d6936f2acc5518305154d26d62658afe9367141c92e4987930e146a4d7cb5306c22aba4d6c597048526ae2cb82d6935340747b4825b2051269e65c8d9104ba342a4d2cff92091268e7b5903704163a1a4cfd06504b63dd24cecf6b20760b2c77e499b9ed622ac80e43c586b60d9c1b48af684e7) (ReplayFast.packedGroup 6 0x41126c7cf7720d2082c7474d579aae0f8a6c5d1d7272936161bb837902dd2ba61d68d9e82df4fb4574816e9af307bc8b386789ad3170440c4d639b86007a6afcd112a89356e4c0870d0e2e31ca6abc58f0b920b5a485c8271215350e3108ce898d355cc1924c0f9f5e3ed2603cc07181e18a46344d238b8216fc594414f829e0a6a0bbc17702e606c2686c2c5058e3cd22e6ca73148a173454b4c81960a3434b334b059a862c122f8d37f227217c49db45ef8d2617ba605cc811816355a0b0d10d1a45029e05381609613357c6a18b091ab6116c22e90ee9abf2c14584910f222a11848744d5ba226119c8724d579f463eb2691d0df08a243ba640cfbd2b7a3e9a142c2852199283e73f8ea108a23a8a053c0a71902119c5074c81814e32048734d0d9526116c22e8d0d1f59309e691835f068e309a6a1cd4308b6117485f4d43a196119c85d4d0f8382343a69fd62b22e20c920b0d64f02c243ac224910a960b431c866846121792bf62b785ce9283250462744d1960a134457e48fb8ade23ea69cc45b08ba3eb475181fd1fd934d689c829f01fa04aa687c18323de32524fcc9f90b1532260de92fe9817119c2278fb297831a049954b358b6a184a585cb3517822c2c6054b3597820b1459a4b0b856641f45858fda98173bd47718b0b1e492cd61568ef31e262c2e0ff8db695c72c141a98ae29557462c1c142f585ea3ef4156908e95272a4c1589648952742341568fb885c71bc437c86fd05c526f64de829e941f114486d49f78aba0e824d5c9f71355183e30785a694030a9415c8d0e92ef25dc36444c78afe131a4dbc0270082355a4d8c4dd155d26be54684db145521760de885c834740a480f8f6903463b0a4d5ca01162526965d38bc5060a2e2a4c4c04d0362020400f48cf919e0bf41858c0a92ef028404e8975881647ea49cc4d919e5223e040888e801f003ca3249338146027c205492f8e564d8a47bcb3516722d0247ac5eb28c22c4a237c46f02fd1a9e81d90390d4e40d2476d50f2a5a28aa46bca3f14420d9452548cd92663c6c4978f22906f50344d58d4a8fdb294c25b8a5a8c1f45e41d445eb86d20d6c5ac45df9272427a1b1c5eb08790a1e2088268844f2dc41858b528403424c6db8f8e81172c2c4d84087844e021c04586750a823eac6578201003616ac4ba4201844e021c04589c30ce9022e100808b163e177c5898b1b146e0a1ca6b8a9e850f08040458b1f0bbe2c4c657862b23aa23d41cf8b168117177c657862b0402475404583630bbe089c04382010c1e04041438541274e16ac178460f8bbe021c100828700360d8c2ef8227195e080435f86bb0a821b0c2d585d5035e408c8308f5109b226da2eac10305c6175437c95ef2acd0d8e2ef8227010e32bc3158201025e039c8ea8363225623d459f81af0c2634d21b1c3630fda191c2a094110c1e178c8ed81af20651fb61b18b71156629245ab8b79012a136c50792a08bbf34bc3f6913d0c2608048d785de8fdb07141c781c5026203fc8d78227010e32bc315812f1a86094601d80d6844f20dc113812f23aa44ac043820104a219d48ef877d06821fb4170cb13161e0b845884251906e089c3158caf23aa23d48958201035e2cfc1288b1b096e2c4a41bc227227a18ac65791d511ea080469786130bbf06bc88c42519ffe09449e342278bbe34bc04391df1f5608043f68b1b153e2c4c1138637161e0bf4b0a47ed9ffe09444cc467389b24a622efc20123aa4f9c2ef8fff16362c7c54f8b13044e47c4588849b2485177e9f38087040204bc073825113322c6c58f8a9f1e3a523411485f5093613643f790651d9e068c7ba428784522dc45248b57156613641b0929884a318ac256812e8343071428d408ba25623d40d0408784a2021c0978caf0402177c697801b0ce60a1c0e080ef02620ffc0454287803619cc2ce8565119a09cc58e8a37162a2c4c1438a9f24fe058c2c346738a7616446c285210e3a19cc2db86ed0b45177e20b8251810e34bc2ef85650402094489a8b1b163a28dc58a8b13050e1c5c0de85bf016256ac68a80210ba646ac41a88370fc61ee494992a9286a510c6444251803609440e0809f130d094610080871a5e02342ef8565119a0a1c48e8411082a269422d82508bbf0f4c2ef87ed038204c407f912b2b6e04bc31584ad040223b44cc884d909a2c6a3f6c12f0c5612b404385df040234bc3f691ed28aa0f4c1fe93e50eda31f23f6c56507a61fb2426c495162d1fb646688d7278e213420f84c90fd9235e6af88cd96362dbc5578b53135e235c5ad47ed8fda12545b292cf15551fb65238a412b9628822efc08707921d4a113cb1b162628dc54f95c91641021e1008977010e487492a92410aa64af40d0c1af167e408a043cd3912ee04bc2b2862b04024754043912b034244d446682268343159404681a113122c6c143cb1d146e177c58a41a1839251e48bb88f71d95021e4bb8d390aca18ac10080871a7e46b40d981a103825134143828315262c7c5898b0f163a2c3418287ec9a7f2a4c58d8b1f16262c3c58b83050932408a69cc62b23aa07440e48d392c0e487492a85152c5a0a242a993ad257a3bac00c829e9a7325dc09785650c56080425680872256233469c822796362c7c5898b17153e126430f82269a7306bc9e348cd8792395a043c9770402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda460f478d8f1a0d9c1ae8ba68f1b2b141ad8af08f1327448194723957a2b1456380bd1445038614f829d01c247c2380c281295118d618b956085630ac47b3424d849a093a084c5130c6a04222e6c2dd0a3b12cc76541eda73207b437c851c8b8f07042e392210142234a2e3c1c112ee48849df85b380da21c2171c6e905c516be0de94b28a9f0a7c14c829c88b30f741ed822081bf037c14d43f98db621521cec3bf07a2395a1c9cf4322221164881417d82fa41a21b1d4250296230a141c27d03dd0786207804482fb3a3c7bb879920a104961548d7107f235ea022c12507be01120a6ca0f0649039677e8cdb1ed5033e6f685131bed01161b186eb24ae0d8c2da8045019e535469b40cf824a104c0938c7c808b16cc1b18701024a006c2e685b5049609c42e384b3023a0454091812700d201bc0368413082e0ffc0be82830bce17a41c981f503c2033c072814d02de3d64413804487270c6c309428386c604942e686f929de049c209811d0e45078600d801f0d160a0a022cc0f1b6e436c8698edb1fd6435c1ce854f008a00ac03981e086c704940938125003616d420984170f1a0d8c59a8663024601a4036817d07261c1469b43939b0a35921b1c78d08260d8c189839286c71e34092801b082e01a4209806d024605f403785b30b5e0d8c18d83928e4724ac4574363803617342da8723142a0d8a1c9c3931e5a24ac8c58a9286c72c241bc878906c60e4a3c6c11d02491d6611a82828c733e9484482ad217517361e5812482f71d640bd45559efa3f640fe8e94824b1554092451790be0a72092c5171a5e04942da85cd243a495420989b30496490431c95591a72281231cc1af2a99173618e85168aab0f6c0924517824a0f6c28b81250aa7199c6d145178b9a16d4092925f024a17342da92550aaa0ffcafb853b0826154c2a8921d0a2e1c8c50a8c69117e029a2e6c1250af616d43098da2895335ac6db8d0a860718e414b94991dd509d66608e90824b105c092418b8db64a02092c12524ae1bac0e296130626062c13a84a909260c0a254c3e3227e104c89381810512051c6dd4303824a062c13a85b52916495c3839613062634bc2ce82fb060612a42e68121082655da2e6cd532aad12a650884a916f22ce45a544a9942206f427e8809107e5654327862111ed0c0e54c8a7306062a7459c8a7c86070c0c26b84f5101223ec41f889714e90c0e53b8a9b14fe18142b7828f2226224c2508a9084eb104c98c418b824a495cb0983131a5e16d42ce818b04ea124c1f1913f08263a443838b7116762dbc5b98a1116b60dcc310911d09de16fc5e08b6884eb584c1898d2f0b6a167417d82750b9a0c0c581836b20660484209948b2b090c0e17d8d2f0626584c92b87070b9a0c0c300878d18122c04310836b28e220f441584a88f1b15bca45907086072dc459d8b6f1422188497d9471165e0c0c42145cd96e630346378c710f1a2c1497d8bf684eb2a5c2e692fb1411062e0929613062634bc2ce82fb0316124c1f1913f04ea3a4424d8d09156509d62da8e9109362de20c5d2570e0e584c69785b50b3a062c0de8a2704ea28a46848b06945352ac9e2862115b909d60de84fd101620c49fb827511f65514b3186db15f60dac95c427594522acc598827525f62d2a514d4ab278a18845514a27837a13f4404883f0b6a16745138c7318221884302864e944f06f427e8809107e289c47d966318c5289e5bc8b410c425654327418b946a32ec0c581b9146628845138a312c02478451492fb144932ee27e8d09197628c2684c609044932ee51988fb144128d65258a9d146a2a6c47d9228960b23ec2b794a515c640da141c2dd05052b8e57183512a4d2a6651e8a4b1672291253dcb7916e2136c5594a73952e282654c8a732c0229ea4fcc7130c9d17365338a950b8217324e8cd0913a125968e580d712ca03c24aed04f20c61e6474645c9a05a36dc7b5458b830247bc504443da082412c2289044874755f419dc4532b05058601380311cc504966e6824b024a0e8c19d86eb0e021bcc37c8d57093e19a431e85910b920ffc209928d29aa47d46dc8e91087a058219dc1250dd61c0437986f90746355c2da824b08260cec6dc43a39b9a049413f85c703a2092c209858b12ba129474883a30bce36ba4aec1251b9a104c13f82330df216d410e861312ba31a48e981212409257610e8c6923a6029a092c1250826092c6dc85b5094a0cee30981211fe50496125812506760f8c9988e910b6a104c6d18f151b5d0cee6e6823306fa04942da826306763a4414481a7033e104c0c08a03160a184c65d8d36867737341f1812503a246ec2b084130b1654ec2f38c80824b373410e85b513f2374425281d905521c8c3098121024a0c5c1c18ce106720cec4ae4dd193f2373410e81d9055216d411981e5094a1c8c309887f02420e0a4fcc3231b9a08741f186790b6a1c8c2b081d9055216440e885b313f20ef204ec09d0142007a670c2e928610abe1578ce11ecd373620b82649b971afc6e3c9c50c29238e471821c98170d1c5524a0f8c7231a2461d1f7284a144c461416182c2283c60587991b8736dc81e4dbf83ca08726dccd8f1b211ce66f880210e7250226d9c1a7033e05ea6d8c67903ed36beaa68d9108b636a622390409b47104c63e4d9b85ba3b2a6c8cf771b6e) (ReplayFast.packedGroup 6 0x2ada218cac50dd62afc51180b1037a28a421880c88dd72b1c5198ac715921bcc37585b90df21294511867705f60c8455e81bb158a216475484c9118616743654a33944615942dc86f9158a06f47f8849515820f24a7747138e2e4a2c5a24431893606f4514921301621c4c2dc94a5270a20143ee8429075a010ca5288090fea01cc01086f9117222d4a778ac10c3e02642188740945302c42dc86f90e9645243ee880b085252941d6849929de2b024bbc977010d289e51387171dd9289e5b7871116e11e9e2c282308b1b16343d34a19aa7e0cca4f4c6eb13d1285e50c811d142d286608e954d03f2556450c90671eea0b1c8194a198aae468250bd4452a9919462ff8651293921260128848848b07442058247048a0b744354a15874233b46a540bf87a60152023c047017d281680b8e8304163d9a500c3d100a927de7598e5f04163b4a4f8c40f00a927ae27286cc93a34b5cab8931a8b2f165c12249c1a25a47bc41049bd86821bda4d8ccfd1f35217e283850b12b1164e577885e8ab315642c949a785d226f2462c9eb1755210ea608ba88ef7278c421877a8d571aac46290728d5341ac354906c9337152c0f1498b8cca333a4bfc0dd280925ce8768674921f2664487827290e321c45594967a456260a4aac0732b99251677e903108ae40b249acb1316362c5c5888b19037e334a495c98b0441230e46184d909ae2b2a47cc97f21e1231e0e78057003d230e5e384dd1589228e18482ff171106a628381a885431a7c150433989b20b62150d35b27c902160428339128a0a8242fd50515e11bbe377934e8ef72e4c1a88abc8cdb011413445b78de21b9c2db44d5a79213522a9c62114e111165428a87099a2a321d2c9732a0109661d28f6d0a5a411a083ce57020d015602a806f04b10f2e81982ad20250d8e1568ef886772aac90242598796111419d82590d861aec35f854100aa006c2bd865b0c160f8c6c385c684b3015419d81090796150430a85e30bce111420b91db0d8607e41b189d904b2112422d9058867711141e586c30a8201540fc83db078e19a430a85e7082e0484635957d2afe0cec7328eff11f23c02222c10918f234dc1e5c41318fa048442f4303ac622f120a6c681188501560a680550cda154a02ac30307961aec3bd814d0cc6042418d8445022a0474361866905e6196c2a0801b00aa0ffc20b85ab23ea0eacaae88c308fa03841398b0a8ef7053418183cb0cd20bcc35d865b0cc6150400d83e30b8e32ac6b28d5d055a342a2e3c58f13ed0f2e0848c791a6e0c0e0a684a51b450bde233844f20bd0a2649a828883b701e405f414d8036171c463877b0a82053417b95f70aa22554192414d918e1dec35d86c30a82171c084814d00360474034806d07960c941bd8e5707fe24849d38dcb2aba228cabe8b9703b50bde463877b0d7e1aec2a085c70212053400d83e3064a0dec2ae85ab12ce25542ea83a105ee542c929830325cd231e0848c79272a1dee0a68da28c732c445908b0f2c022c7a2e3c1090b8e4c0c67545c7882605340848313260631e42e391391901171e4958c00829b105c2e38639082604842d885ab0212124c17d801b00c2060c391885f0d7e4e9c1928615029a244c139895504fe271231cd3030b8f04240908ceb10bd16d627484ed09de3162203c9c113622dca201c0690fc904262da81088757168c290877a86fb425c7c982ad20f104264f881e1021201bc0c48612821304241be81e113e2006c1d58613094a100c05280ed01de09944d382dd046a102c0bb440393e2078408483ab1a6e17942f488472ba2150400d898f1e2a184c252960527ce0df48e5816f03ea171c4e881a7080e130c1ef8fb70805171e00d91d501f2101c2618403955a26d21d5c1e127ce04244f8801b141e01a403686131a6e12942f285e90b8e228c0b780e4821307844f885410036184c25295d11e2a34dcb0285e50bd204242018419083a0eac4638265053218e44d380f08c734f9c5078a0500d2358a084c9f12c0a34dc2f481e1021207c42f2824b27ce184c78a95d1094a150400d8a1500d201b45008639021e285c13180a523ae05bc4cd4a1784ca0a64078801f134e02040bb4639a7ce171c07286392bce05ba500cd611402359214cc0190532092231cc24b0b8e139c31c4a1581f2104c6d74a0fa89204ba504ca171df52816abb806102de134481a495d92ba3dd2061c1bb27c6030a22ad05908aa41b24f8c1e11a5527b62528976915309f448346399dce209c4548638880f101c26384e693a301b408b80d6936b3e7484182a7212d269e0e080ef225a215403481308403277c100499795da0d4460a4639981e36dc31c49778af619d2495c4931255209e249882692af006c63a47998f325172141c04f050524de1bb89ec9227265c4d348fb834e255a380c5950e0123760e988dc8db3074448942a38db20a8a47bc717271523862bf8a1887670e641d948c3a5ea238244cc03911311ac61af86b0917f127c5a348af893627c2363c71d0d8d224e1bb893689a326d4268487196da133c5b844d5978e2ef426a8ac484b309647b64363982e5532129c3630a1647da127c38d2c760e2a126c24d04a6093a42fc41307a2561212cd02d04b23b1a008d58118f200421b3c36b06ce2c8242ac5470301210e1b389e3069e2b7a3ccc35b069e)) (q (ReplayFast.packedGroup 6 0x14e42a193a71d060ab4736453b84b639b229cc6c11d1e3a1c38e8e6d0a723a24285853d089e3a2c06e8e6d1d120ae41568e851d0637b47488db68a734e9c1568e828a5b047416444a98a5a319c7488fb7024e517c23184a8859705bc16583c48a5b0f5474844a99d223edc08e89f31e151106763815d20590f0e250844086f719ac9734379838215321bbc1250a76197c32b85750b1e168c4b742999a1e320a124c01b0742092434c8298867b0ae415282bb1dc104a60338128805700ac2998738865b0dd46b442cb84660cf40d38846858714cc296906e855314e47bd41fb815e2072092c2cb024a29dc6cb41259a1607ec196891314ea32e401583791b1a38643b587270586358425482a903b20dec1bb8543024219541928d810786049253bcd0b192250da53ac2a906f236341968cb90c7a07fa1bcc3d309510b0e1bc837b14ea3574a058a751aba32441618cde94eb0a9c68542c38586365a539c60514e318844fc4045808a09ba254c4a90597337c5388cab1b2e0b2c6854a719aba0acc68544a983f60cb448984a88cef1bb433b4487890e346a51ac71929b91bf624c9564838f1bf40e3846b08a6441a519caa515ce2b924e6cd232a8922ae80e8d2b1ed622ac15f94531df909ee2e0827a91330b5416982fb26bd10ee1d0843b0b1e1b2a297c32d1131134e269852e89f30cb427c48a9809e22a228ec1f50a26073c283851d03dd16be0df85ae91ef06f447b4989a32a31b24a0c1d1131117b61bc85ec923f150c48f45cd8036173249dc93b128124be196892e8e13006c683422f89c2029411740c5811a0312372c3730e12188437248558036070442a481f84de0f12308c81f0c2122e601d914c90f322e45ac835d15691bf60e383928ddf4eec40f961c8d57083432491f28d5314b40fe4517854e406a0a7d18b0a2e4b540a746a7843611fca8b4687830603221f7c6871641042e00f804d07de042c24546878d4e1aac3544329a06a40541948ffc8b8b17146d490428b8b113c22d905689e314c4344448d8b8a21e2210c48d1a7e1ba492b432d990a108468594371b2d07ee196811d03f5108615486870dde27345198d0b1b1a358464386fd0c7a108440f84f09467273408e8d60939b1bbc343837b06ee0bec4e6811f19f22cfa4e6c68705f632bc1bd8377094a2cfa377c6ef139a199c1ef8cae939b1bbc1ef8687195e1bf61bd877d0552076437e837718d11bbe4c5868785520764a9a89cd0d0e199c3a294050dde184a4e6d2e905511bbe3778877883a0152343c41104960aa46b58d0b0a721a1c0908d8108b6112403781fd193a25fc651468785520764a9a45b3a85609222cbc877139a2f1a149c68705264d5a271c1070881110e140826885e7149c8f9429d853a11a42319060853b3c1c22d8f08835b06b40e084a5244202940e0801b121a4efc2d991d8835b11bc1908081038212949a281ad2816110c07282c50f320ab4179829d1df1110e76f8f7508fa118c22f85e71eda3ddca09885709c60514221446f894a08e60e08238835b129423784a507be07042cb9345010206b406f83828b2f12941ef92be88df199c1ef812e847304b40bd875481030704040814908dd05ee00d89328103052407680ef02f60c6c088886b05ba08e40408a332952165c28c9139068128ce0bd887d814a08f60f0826e847305ec18d890682f70de40a482390dea05ec0e084a501da03bc1018079224d08e611c84a52256241a11cc1c106f2052425280ed01de080c0bd807d010208f411c889f10fa28d2101c01b0092146a0bdc4a50406241c519817901de03b40a483790382006c16e823d02f6146a519c90702f203bc0a483790382006c519866b02f6102c11c8a359256021a519c62b0102011a483c1490be20cf2101c0ef01da12940a48379038256a4895889f11360b74483820323be4eda514c3db2065288e1b9836f171107fe01581ff1969211e96388469417067c0d5812c93c71504a9b94c9123233aa4d8c11d1efd267629688fd8416010c424474581da003a307c5310c1d0266038914f0e8a2094707809906b2341245cc36b06be2a9a164c99d11660b2245bc2d709024d040c248b5a68218540c285e7141521e634892da90534a6c8e74747821209ba362c7150c99115668689b083fb01040fe8848887b4ffc903868f0d890bde21e82f708a91ce6a0488291a09122e247848b0dd21bc426288788e4707049de46eb8a16141c3a346378442021a2fcd18b27ca4e1a297c13d250910c60ec82a9039e3262188c20d11f903265628a23037a032424d849515922b043a983ad157e02c41888acb118654442df8ac6862358ac3178431116e1c7429186fb05ae462c55c837706f22af455d89e3051e3682064cac70c6e2b240648abd06161c8a064c3112cc20322188c0c90d4218dc5648a23037a52544058831117222d454f8afd0ade3fc4ad185bb0b7a14bc2fc9180819318dc5648a23037a525440887b9159628a455c8601184a2af40648311153e15bcad140c9944606f4a4a8a291016452440291b7156e1bac2e091cf015e57ec39a8739019128a656586371592288c0de89468c6f288c0de949510221ee440287fd0c6e2ae46978abd05fa1c8a31bc7170c6e34bc5118abd078a563231bd24d086218dc34a869315762b0ca8984cb109e58ac56046eba282) (ReplayFast.packedGroup 6 0x103c1fd8e6119ae331c3e687d72ba91dde1e3852988ba334422f8ccc88bb11742068cc288bb00c42318ccd08ba119e1ed8cd488bb14ac20983fd19ae1f4c66341978a52119c0cb8d99081a0f44668845d199914a620884679b3214a42338e0708ba11ac7018cef1a3a0b040908dc48dc757546fe44678a52366423386e3135a34b416081211ba501de03f807d00ed14a60cb8d99082a330c2368cb1032e36642308ccd1966065c6cc8121058232fa1dbd5d90fa90e6e27784ed076d065e1cd819707a235b20cbc39b032e36643e78e4d1c1a0efc1e983d51c3e396465694190a52190c393881b0eee082c69947cf873613bc27687cf136a35b41e983d51c3a32a402183b10f9a1f5c8c383fb1c6526d61df83c91c151f3e1cd87cf13430efc6b647cf9b320e6c6c187cf1bf2366422e840d1c351f3e6c1864309da13a4a0c95db0f9d0ed612e8e2087370e6c1da4535934247121cdc9b51b3214d41cd8197137238d423383fd1ca926e629a839b005a47143de87272832384c1fe84671c350ed64da802d032e0ed41ed83dd1c3a396465491c5230604fa1dacd990a6a0e6c1da49b59b3214d41cd83c71b320ed623089ad07fa38aa0cbcd99081e0ed429a859d07fe104c0cb839b08ce38ba1dac41709de13b466183b507be0f2464b8df900860ec43e687d707fe574c6fe40779ab201dc6fe43b5876a380c6cc8e0b0c8613bc27480550cea317a1dacd9909da0f6c1e383dd1c1637e464b8529076a28046e249ad88c257724d0d18328311b8e233846d19fd065e37184ef031a065c36b84e9151e48d462e413f89de13b409f47d387521f4caea47a18fba1ff421486db09690a46148867d0f41068e1e981a292f305240bf4965a52e57a2201c00b0026100a4b1c31929c2367a4abc1c1003648843f249418376562248fc01b05ba08d448f4935803603bc08786869257006c03580670d0d247e205816e92330f24254491388320152066c695223a1b2a041c083019923c62b284a88d170d741ad80c88cb3196434548e98b4a4a023c1c27b237228d22b1d4ef13b110ee299929f03ad0e4e99285630875071e1c981c71d363c3a33bc7831a09114606481b7036a294a1c9c1c707263c3c2288f38824b049433b443b824a10ea472c12511c9042e092810a8407049410148df824a23a2041c1250105223e092888e916f049445b489b824a278a245c12509151636092858c90ff04944e04875824a2852426c1251b8d0216092808484a304941284821824a26e23f5c1251255037e09280de8b8f04942e347bb824a27d20bbc12502ed1dbe09289648e5704944f74705824a2502381c125123d175609285d48def04946a245b7824a16da37ac12513891bce09289188ddb04944b1468b824a23c232fc12511350136092804c8abb04942ae458f824a1a2a240c125090115e6092887e8aeb04942c744d1824a2082219c1250e550f3609287048723049438140d7824a035a16bc1250fd50b2e09286f4852b04943764049824a0122124c125079907be09283908363049416b416f824a06c20a9c61309a2054c01c876f00fa05bca5a812503a2351432f853d0af215d438280f101b209244bc82810de905be09284d102a600e4641816f0a7a3514926807d0ede4f9c0e8960501e2472c21981f501b2092414082cb0dea03e414a416f80fa054c01c87bb03de13449f381d110ea2134b0295d110f21bc437386f30dee05bc8c68cca90eb054c26891ca909b00e403e81d1003e0364ae889bc83df12a415e804b03de237492647bb89a2054c3b7823328a649343dd84a9057a0a0c025811709f11eee9f38a03052b10540b7c4071369054e309875903a201f401a840b0c26054c0b786650f7604b42f3819b10e905be0a995d12c0a184c92681d100fa00d420584a5095e04b48ef8fab2406066c0cf83411341054e01a807d09a2184c3b793e703a217a425284af00d2007c071840923be05bc0a98233052a17e40f78063206a3edc43c4409824a07446a3416f89a24f9c0b7415389ce10240a9416f82de237a268c0a50edd018e03184d08edf01f430995d11a9602049b29397141d05ae26d81b924e646cc0b5424380861a220a8cedf1e023c2c73282c311f902ee05d84a51a7902ee092886700361834305891301761bcc259876f1926090ca7a801902a254241a0476f90ce182c070876e906f213475e40e181c248ca3b7c9130646219c38e80bb0de61834305801b0966274c25489f110ce502c190832306533ffc5898b11161e0d1c9b840bb824a244c19083230cd2219c48c86bb0d261a5464f940b017626b47ff876f09522c6c58c8b1109960ca23b7c8670c7a44fc9fc8753106e24d205dc125122619a448c8c9f0d221a5434986bb06420c8c305860d0e3a219c31e8957227e1d4c3b78ecb1ffe02ec49a8837023a14ec47f9396906f05f45cb89a28edf20dc12387230a760036006876e92af56e44ab4913894a44ea433c01b10ce244c6978799063622aa489c913063634aa489d24d052e185c6978081078a493418d8913203a3dac15f8efd12df00dc64149138a7a0c6c252863691bf3bf480e8847857e3daa3b5c01b10cd1d66252812e8caf003432b46998466099a343c1250382237a32bc0190eb114ee4cc80610d0d14e629c8e651d0e0b1473645398e3a1afc7498e870a76))) (q (q (ReplayFast.packedGroup 6 0x1840cb807f0bce0eec8fb404d80060184014801b00ee03540b8804d0a190356001801b005200e42498077081601840cb892f04960b941df8d1d00fe100417184170bce47dc9ff80dd1bfa1f24706810b104614cc0e9912e80ff00a401c8dff05c61f6439780d51906369a03bc029032e01e403f807b113e0b5c3be876d027e106c03b8dff021a369a09fc4ef09d613b42608c56819b1304aeb4061800200a42088df88007000c030802901ba04fc0668175223504fe014801b01ba00e40008079003e014422d84151c35033601480cd034a14ba066c1970bce0b5c8fb40618052105403040038052112422d84151c79000600080cd00061172066c001019a05a41d6819709de13b4147813f1c8234042f391f71cae000c1cd83b1075e353401e854500de07d209fd419000704fc0668029082a1004001428f827e0334014828f05b711a40c6428f88c604fe000825d1c160edca0c400184ba000417187d50f960a3a000c0290802105406680010007000c09f8e2a80071f343eb84ef09d6000c28083ea827f116c71740018052100427784eb09da04fc1d883af000e000427f83a90f7a1f241f683df193503360b480cd00520b6c2008e2685b705a4066825d1bfe00a416d84171c850b6e27784ed0a62575400187c907621ef4a4240cd84ba033416d8c97027e0ede3e687d705c700a420b84010dc6383216dc0cd04ba00a420b84011c1a37f4aea87d50f9650641f08e0a819b033429582db2831033606687270f7a345c6988d75032d0b6e014872700061ef468b84011a490976208802882d300a4208816900520b8c12e845305b50b9620a802885c70b8c0b48e0308560eb4014841505ca03543f387cb027e0f7464b42e5832e13ac27684e91b4e1df4a298de727ca3192171c1690052111c20882db882a381a147d4190972382a12ec029032710446774169889200a42278169031b10547244169889e115c0b480d50fce1f2c066416982d204fc39387bd230a00a420a81971ca636d429e8665274d05a60c68029023e05a20c6c029082a32920b4c41519fd03361ee83db08b90186231845b19fd00a627584e909de316c03084df00521b742778193031a1b5c27485e10a063182030c4ef09d200a457c80cd00c100a627484ef09d6316c066816907fa0ffc2da8029032e0a3c16d8cff089e116c67b8cfb0872121c678825d07b6340216dc4e909de13ac62d85b50052065c234846308ae38f47248439090e386c1ed825d1ca50a3e06680291a0611a472a416989d613a42778c5b029600a41d38197256613842608f15083d0336147819702d2179c8fb95d7019a039c01483a709de13a44f38c6103a60b8c36a841f098a30842ce8541272a1a6c16d8af9225a22fa16dc18d0dae0b6a171c4e909de575c36e8193031a1b5c270850315f1074e27484ef032e179c2fa86dd0326063436b814b291e2be40e98c20851f065c0b485e723ee575c0668029074e1a4c19584df034a107c2a086bf0b56006c17183a10b8e1284ae24169819a575c01483a7032e05a49c984bf083e179469b4169abae033496a84e10bc2575c26f84c901ce065c2fa86dd09de064c0c686d709d20a3c0b4875b10a61acc630428fabae138426f84e915c504363f480d4819b0edc27484ef021a30142758c5b07fa0ffc1fa83f713ce16d40cb86e10dba064c0c686d707760ee42868af90a06318406686930f0a168c6108c311426233c14782e513110ede27484ef09d6316c1fa83f713ce16d401483a7032e1284b2c80dd097a4de4171853d07c6045c024410d8b6a04342508e56821b0ffc2da810d2946119c0cb85e709d613a42778c5b07ea279c1db8029005a15841d0852507521ef48b184bb0ab24a341388d932122355225dc4ef09d213ac62d83fd07fe065c2da810d2946119c5478c5d07ee037446384bb22ee18ec37986130a6a24dc6108c31068e359a233d4c51bcd074e1ac94a6821b0ff40cb877d28a60a6423385e923ee4ffc25083ff021a487c0e986dd09de064c0c686d709d20fd462e8a8f0a6a168c630850301de178229ac4e909de00a40cb85f50dc2064c0c6861318be582c618830b063203bc3db8ce90bc21d6c22d835d23a1119e9f295d6853317a414c425d876e00a4016853482bf16dca64848119d500a6233802902be13bc27584e9131a316a0afccef09de13a40758af88053119c0af8029099238b40cb83bf07a216d42a188948053119c206815f02ae0edc67f8d2d0052103c1fd8e551c5e0974ae98529a2da50520afc3b7081a14a42f0815f1b11178627784e915f114a629483fb19ea574c3ea87cb027e0efc67845298a520f5463d4529881a0f54652845f07a23282233c3b71342065c27784eb09d2119c6fc83d107f6103462d85b50daa395ca298c21180a0a3c6d544b9827e0f7c64b44679ada0fec1e983d508ba1f343eb95d31aed1176a0c813f19510ede22e8cc3081e335c1fd83bf07a6331c6628cd5076e575222ec46708ba116c668445d88ce14a43fc87c908ba1124664445d88ba32c40cb85e70972331caea841319ad14a60cb845d1962119c27684e9093a112431e8cc92bc64ffa06ac5e101aa2292233cccd08ba32c4233811f18ed119e66683db19aa46143de8727027e0f1c662445d8a52119c22e8cd10eee33143e7846919851f3e27783d518ee) (ReplayFast.packedGroup 6 0x67407e8103035615ec0fc81450c26346c2f2809d03461cf4ae7834106fa130c5cb88aa813b00ac41089fa80a75894176819d042e03f402981ab039e10cc04e882102270f6c097401185da589410b8113020203f414f850b053606ac0ce8ce3034a1fac0fc802b25fa00440d188d5095a17c2089c2ed020206ac0ce8ce32316235412881130bbd10ce0fc810903450cde38a8653108a1ee419b416187f60f8a018c03302c100be018802f28dd10c671691fa88471c543878c72884309bc29d42c18582145a14ac2950aba0f8a1f7c6cd07dd10761b286b686f324d41bc42f1a6b20bc20e1c1c312f1102e2118e44880b182478743ff8c360432158c49b0ca10a4614882c883e30b1c158402d83e212a2013c02d004e00cc72e43f5a0e6191483743ed8056184a0c4c06f03110fae24c95a4879f071419083cf11010f867be8e9503fa3f621e5c45f08d642c21ddc3af023a4f9a1dcc1c5020235ca1dbc4c322ba58142bf43b1807617a464184e5210d0ebe0e291a30e3e34bc30988d48747524c40143a19786550c5d4404f809e076a1cdc29d1dfe117c821407980f2007a1c8c0251ccd0be633085a685df010c3448a1f10910bae7b68e6d04b7090c7b741f383ce147a0f4d3c72a99064e03e9396830b06145538351168506161ae8c0a83030bac1778218828f1be405d41458af64d1a08ac47f03e5024e6db8f7a80cf452cad2405584e2024c259402b8056064a028c1012ac20f74096402b89ca4eac07781c100ce01548e6815700a20a649d4814513d2449c0c0814b028e00ac9de8f490a2210c49a0402b93321a8408a8b9720723dac762802b1fed0516033932480a34eac028817f00ce4c940a2417f822207a20a2c17101de03b40e0806700a24eac02a801b239a10cc297850d00920b7432f8145265202049a0818c828b500ca2882f9065203e4254866718d1019e033887700ce10740e080550d8606140bf814b028a3efc03b418580ce070402a8051275605c4076818503d3043c0898086830b00e42a086bf003610cc29785ab0092261c16e8185131602ec4264067838201543618051275647340c1912d030247bc0a580d50216019c8128b972039019e9ff86c30242108403389d90cb6199c05d41979dbe3c3412d8efc822b3ddc81a82ad202901460f4801b00aa014436186bf0d7615048969127022a1be42f181c1125622dca2d8614822b015402886c303060e6c9949453072207e49d591cd022a179c3058e31074204840cb92cb07ae51b449f43a1a3b62764033411580aa014435d86bf036215d4361854100360e8428a855b02290e6e02a80510d864eac2c887228723015402886c3275607a40c1912d224e03540e0816e8523502c0b441e983d2015402885410d761afc36193ab00360a44305886706460ddc1d786a701da03bc2e6429180aa01440f485410d7e0a4418b92f710990a4602a80510d8607a499493ab00360e441cd829103ce0e8c1d7d20b241223fc49543a39266147a1cdc3910382015402886c300de482c0b887ea872321dc02843638222147a148d46b25ce06ac28f88fe83d3015402885410d7e1b0c9d5801b2436588c2c893a90bd21b6443a81e9022b045410d400180020a42196c00106590b9600086e485c7000491d42db80024caa16bc00122d10b2e00093f2856b000440b42af80021d82147c0010ec90666000819884bb0004398424980021d8a0fbc00110b5074e0008818821b00044094067a0c22e5c8194051a756139403381c1003627a4992819302e2014408684ad113e0b2c76587ea821b05c407780ed038201e416e850d00920432028c05509ca019c992819303a614f407780ed2756070400d91cd06460484088801f0d5e4e9c9a08433031a450c9d4850d1ffe01442b18a29172e41820e9c17101de03b402a93ab038202ec0d481d3062e007c08a82dd0721074e0cb82030442043c21941978242047c110419389ca01540e0817f02920514a28816880cf13940c184e513d24eac07680ef00ce044402a83232682063489a8121023a0c5c27282990382366c0c986e90302052c9ff91db13b20f2c7ba419383521cac3818db1043906360e0888f0489019e07784e500aa0a640e081f92756006c8e6932510aa2664965801300ce146c110866528da068a0bac2490e5505a607282af06c63b7a08ac21d022a047447f892b043904fe1e983d50441041646e8104821b07ac3f5405593d634ac02a840f13d5042e4d58867114627fc58940d582e2052448740cd8c0a126c833407f8cbe07d203bc3a319ce55f2030d0b31f260ad483c4029834e09f40fb85b31dd6581200fc111023214ba001c44920610006000801f0006385c0148061024233c2030c001003e34841628dde8053000400f8dc90002007c69082b91bbd007e00180291342007c1e38060803f000c00f83c71a51007e00f800300ee0f1c6e740778006065c03b8487057237a203bc0dd01c60afc1538ce4803f26840018029078e007c030ce39089e063200fc0030052065c00f8cfb00721db406e897f2236040c08c8171003610cc200810a803f000c16d80288007000c231801e809b07149f5401f84ba000c68e82c51bb5000e01480030326000c014804d02ea007c00c911b0051007e0148175033600e400d82e500c2007c06e807f080a0332030c061077e)) (q (ReplayFast.packedGroup 6 0x2845b3401180920044027c10904cd012600880ed01de0704024891f02e21d1a024c011014a0704008804904de098c2c8858a80930044084801101da50141374011802203b40e0801b02fe013c02c802b014e0524040886b0c264f9c06a8fff111e22a402480f90bd60784302903a81ab184ca00810b2055029e008817f038203b407780a702de0b74268802b00b2013c9f38799203a3ffc08540a780b24f9c0a58173005601640088799014e042c2cb9096814f05c40158059009e00440bf80ed01de44d40c685192ba212aa02cc11d009e00440bf80ed01de0704015805902e605dc16e80a701aa020443384d10f324dfc376821f0651035605380ed01de00440bf805902ee0b74a02804f133205cc015811d02420704309940120ce40ec4ec88f524821eec2aa40a781da03bc008817f00b205dc16e9405009e26640b9802b023a07041908313291650043768f7d20e63a542aa8fd90a660104424405980560474027801102fe03b407781c1014e0c84189948b02f20b740f7866b0296035402c937f0b2e0bd20bcc02b02f23ffca00906d1efa41cc299859702961bb41f0417989a2074498c40a78242013c008817f01da03bc0e080a702de0b740bc8fff133e0634382870109a2022445485110a120204245857d095206ba0bcc179002203b4077817f0382029c0b782dd00560474090804f03e60c94a00906d1efa41cc83385970a6627649c483e12662123a0f9c0ed01de00440bf81c1014e05bc16e802b009e020443387990dda087c1f7417981da03bc008817f0382029c0b782dd0056013c30996050cc6574437a91a10102219c3dd818d192a12a419440a781aa05e2027c04f002205fc07680ef0b220632027c04f014e07cc6978313120e0c4c08e80110056163444d9401110a18e20f9c0a7009e05e40f78913082e449a0bcc02b02e605240a587990b2e40d2053c1c10716013c008810b005640743cc80811b165004815404f882e09ca008c0a7009e244c027840d014e0c8c015861303e603b40778111009e05cca02831d023a0c5c090801103820f8c382890704a501663098178809f029c18e811d064600440e0802b03e601641018265003e013c10e42658c2647bc43f82538f3244d4a00903a840727c4053405980b207ce43e80a682f350042cb90cc80b3029c08880ed01de070400d82dd06c601641bd40a780de00441104079837e06f45454059803607ca008d6130af600ac309806f07b607e40e0801b07a60f240088111017e23e402c850d007a01e40bc8c7c80f30bbc17586891a9d016603c888f226a0baa008c01100de0f6cac781c123aa1faa008c3c901de0f4c2bd802b0c2601bc1ed958f01da070400d842300b2475410194eb086654d400880a7082609944cc946c814f029c21f83f704a5108e07680ef05ba070400d83630222085400f866b0e8e4b9a02cc01b00b2147a132c91f04c9091638e824483e307c489041ed801607b2094c0ff02510496316812487231c64211403380660e4213ac5ad091902160d3808484af09d415e425584ae1ce204cc25501310a860aa82a088a7238c110441986fe2622042c19b0109073e0e7851303ea14642f4898e83c307845b8436d991e3d6a0f0c1e116e90d4e42e927303221fcc40341e186a62de40f08ab308320db458f441986a62de420c8b4b0d060784559813b0e1a06e42814419922224540f0835314f6092c2298b31149210645ba445386a6078497d845286a711745ab835308ae2c7c0f084691c7e21c4559846b86ba4d0a234c35308ae2dd452481e1156624544888b310e9e1364933445d94920d4c22b8b1f0d2a2dd448a891125f62cc43a792670992545222bc1e1156613645ba81e115665834524435383c22acc0dc84d916962dd4524862324cd06ae0d591d483c32dd422e8a4909ae0784b018b1e83c307845ab802b16f2115c117c4d7268507865ba802b16f247a452481bd06a62cc4052822f03c22db413593df044620a2233c0a50e8d0d4e5ba802b16f24bec5a5868306a629245bc959526f5115e22b8b5688bb00ac5bc445786be2de2229cb7916ae2acc5b895c914910db61b681b909b6169447486db2571113e57f902288730afc15c8efc8867029404f88d3038205c43a282028837171482c90610892411220cc74f24cd1016202830b17a510165e7830117cd0f5e6a081e8875700e43a342eb85de36dc17542ef9eda3a24824903d0a660bba19ad1b10669091630683aa83a3074403e803926c6449406d83132b0e09120e8c03903a202948e58c83114e240c92b40cfa396036c4b78841019e04c207ec0fd1332042a013c0271bae39cc0108eb487971c7443081b080c3141c289862d12e5014e0298060876310341f1437d8e2a1c445d443778566399214cc3b105310bb630982c8806b04bc00d8755006a234a160c5430ca90ade25091f68557573c309428f851e1e4413c429b8d860ddc675421782024fea0d5c06900da229a0d1c6c31a5506762d7801d15e103f61e2901c81c70a9c80c409d8c261012029c2fb05820aaa023c01b0966011a00ac09d002a014c07e80e31cee106c49340fd813a0ada00ac09d002a56dc0fc805303460adc0718e770832249a04ec0152b6e0514008848324222642029cefb09920f2c1eb88cc80230044176907b00a6589400882ed034a) (q (ReplayFast.packedGroup 6 0x158a175c6670c260ca433382ea86530f6c35783d308350be63628cd919790bd60dd81bf14b50bbe4c28baa85d71b0439541b7837606dc51842e3816216fc8d492b0805f00bc77242dd851a19ea159c69d23bd0a7600891fa85371b4436d85d284ff004445c42739442291426d8a4a84cb046406b426397fe18a461d42458ef61a541e2409d8d420272094c6bb048901ae00881c102521b24035854c817f01bc05f4261820605fa129c0110cb90896034806d06f1087e0ec88f0840700444a741f38dce0e3206fc29d0736411205fc011110500d600881c1244200d203bc10900360a6c20780bf01be14542f3807681bf15ec0848ceb0d7e1caa05fc57b021233ac35f872b021215ec67580bf2b9e00ac2db801b0df214542f491cb2a6a4b2c37f827f067e037a0e1c0112bd9037e3bd88aa81ab399474182b31cd9028e5b780df16d6291c0518b5503862ddc34080d503c20d7c35c40d583862ddc0518b5501be2dac06a8ab116de07bc17d86092865070e06a81c281472dbc06f8b6b0996291c0de8d2f03c2205424d8809107e028c5bb95cf05f60c4c5398b3c814703545588b6f01be2dac2658a47037a34bc0f08815100e20ac23380a30221037e06a8ab10296138406f40d5948e06d410181e101aa2d245b784d9102a0cd440340d58406078430280eb03e62d9424b8a47036a2dbc51384d9102a492c06a8809100e2d5418087f110562cf42388167085610b45bb8b6b10ca4b5436d83e5270a2d72101c1f316ca2dbc24a84d91a5e087a0f9ca47036a2dbc26c81f316ee080c11281e1144e2054302924b10122d5441f871f038a059c8d18b3d05f651a2112ca47036a2dbc26c81f316ee080c1e784d9043f2d541ae921484072dbc523801b093607841e785230e3a18bc3a98b5d16aa06c41d680b10e3616e471b41f396de1c3426c8103148e06d41b581f303c21d4c1d68b5d016238dc93986db100e20ac1a441f38c1203ac1b584d9148e06d44a188152a66126c1808809100e19fc6e08b3d0f2e46c431d88990b3605b20f7c01108dd074626d8352838700ac55841658e3206ec04a930d06c24ad43af87b72a86016c0c8875b09260594073812e835b16fc38b9384831b237c9cb417f802257a2001d033000640b20bcc011035905de09d868305c505ce33a81e082e3127c33a416f81b60044078412ba3662782088c111019204ac5e1816f176e12540b8816f176e04440648bc3092a29746978bc90c3e529440488050fea1ff40b984e1177e05dc2728bca82ef10b424a84d710d905ce6978bc9178600440b78bb70386037c5cd814b23322efa088c173179629740da816f176e2f0c26c849509ee202441f8111038a059c1c78d2f180e0bec0bb8bc8822305bc5db8bc3092a055c08883a082e72f0c9398807105620243f8870d02de2edc24a84dd14ba03ac3048865044a522423a867f0122183a0b7cbc302e6032426c8179175221640b7886705fa2e320bcc1791a5e2f220bcc0eb02f2136434b849b0c0a20243f884710856536a0bcc61b0c7618bc5c68bc90d2e126c404883f060205de30289f882e700ac5e584d7179605cc0648a5d08ee05e45e4849b02ed05e65e58173079e2ea4421934282ef1c340de84fd100e20ac8d888090fe20dac43280eb0c122d840748dc1132a19f433f87ef086e14c417c417394ba06f40b982fb10b22ea41908313179251d45c641738382004408184a1025905c65d4835f074105be1858bc8825700ac5e541118d162ea2076c20d040a0b9a06fc0112769028605084df146e028425380c9163606e447388eb09922c843869273100a201c40587dd236220ac8a4836b01d2219430480eb23a21b6c1129489032204e404880cb162a109c71b95cd00864d52004c735001209e2050ca371636132458e926710221ee40508b1302160c62050c4c91636139c58e9267101220fc69781e10936573c17d83130c0a2c3c3109150813f1f74574407d82320444497405982de2d4c037816f16a603bc62680ed150e00440e0801b0c6a2ffc3108059044601f404f8ba70142255c4ba802b09260bec627960128e2306441d8233236e2f8c8e78c4a813f00ac6278059044607040b78b53002218d45ff80ef189a03b4046812b112e027c41e882b01bd027e6268c4f0bfe2ffc44b8613107a3c3c3c5809e8257124c9f59230813f0da413082b3203613842fc405981de31340e0816f16a6004431a8bff0c42016445092bf05f6124c04f9329189e51c441e882b02562e9ca0380df989e310c49d80a38d02176a04fc16f16a600440e0863517fe03bc6268c192c02037a02cc1c102de2d4c008863517fe03b400d80a5013e028c4998ba711de016460c834f26e105be09580ef189a03b4015816f07b6313c5d38c4b082e15bc2d2906e82df00ac627812b174e03bc62680ed0022070400d8c4b082e15bc2d2809f014641bc1ef87e48257029407640ef802206b416440ed80560044486814b030613240e093bf24b6309c77e80ed23b20f547968fbf28a2258446040ed989e18246138c431832004424980ed09460e1461d843f249a10b4a2890c481db313c304868d189a184cb0091eb17fe214c3d6884f0da630ec2158de70782486206fc02b189d031605480c51b65035624c93c124561bf2053c01b0805016633580de809300440e0812b12ae) (ReplayFast.packedGroup 6 0x47dc070812da046125450940e185720a947c38f8308923e12014c60d0d7a1c740d883850c5e120437986fb0d86182c015877b01c2088c2cc823f2bca07fc14f8eeb034a066c096802923a90a7e14f800f133107fe0648b7f1446294c2288b8917462e9405780fb027a0abc0ff87ff2c3509ae47b84fa84771bec0d885ed04760e1211cc9f104d5084e008823883db12841fb411f8426047a05fc4a5017d004e00981ec80031894000435b802225920e7c50b039d0d3e0088b6702fd0c4617582f780220b2215bc17b02fd068e008812e833b0dcc1a7406780ce2072019c01d0b5e00cc0ce415f885a2a0a094c63528d9045e90191d500fd025650d95a480ef042403b809518f2103c08b84132b0a0adc17b41178a82057a04ac117025227c420783c300ee167420b83db07ba0f1c0d18095152a2a3c2df95cf003a2a1c1b08f5a834727c47618ec71da6397c1888ec8822f04a401581090b3a28bc580811715e22be43c685868253068c08b83c3005601dc249812915e60d6caa1412980ee0f6c01581a3022e16bc2d584930b3a598c6af8aeb145a04a405e830b15f5068e20b83c300ee27c40d1849309b249147688095037227c4249859d2b9e2a24b318a80878704241e180770926044452d802b019216740dc966314a90f0e01581090192044403b849313e216741e195a5101620c420783dd078e173c0d184d91d1e4094822831120a10f0e084811100ee12945e2871109422ed424989f10b3a103c0d185ab0b622ebcad6882f0fea20fc1e582f708560f0c431839b17150f2e084811100ee12945e2871109422ed424989f10bea573c9e089a5274e0e6a041d1170322221a03bc1090826103c20d8c7d01be4ffc2db8077006e01a404183ca80ef27c404380770c6d04a64f885b102520f321fdd62f021d0fe6097805307c50e1e536825380562892124c0a3070e4d0c3db87b50ea21f8c41882530492135c525425389ae2d7a124d54309264d0c264805b0b7e4f749498589011a008412482531569092603984cd1b5a14a4ae6411b8146046c5108aaf15522a9c16f92a6823709245ac8a4b16be046c9554249849228fc5a68b530162136c35a4249a55610743db8b5b12fa2912082c375015e092200cc3ab0a1e006408243f7838a0c7403791ac806706ec5174031896e518c5a7402f806200cc01743f19f023382049c09320910f8653c8c1b1b3e304a0d5ce651de21aa4785401b803606aa159c01b0565068600d81a08253006c09440838036020a1ebc01b0d0d0f3e00d88b4879b006c33843cb803624821dbc01b098d0ed600d85d48743006c470439b8036263a1ccc01b0f290e5e00d85468727006c29b438f8036148a1c2c01b0a410df67cc820b2169070e06e81c286f7160c3de87c10f9220941f8937d094e513a1bcc39724c64f0a1b4c3090616078219ec5ff0c3e125c6d2428fa4e24c12144c5d90bba0432140c2890e8109d629380210ddd091612283c4849b093408e81271dfa118c819424da06e3a1c8c287c70ee60ed47b541738c8e05ca0ffc375051d07d66cf928f01224d4a0d9c011086104fe00894b682374a8c909411793e2573a031c33d1411018617580f880a709fcb15803b038e07040298c83249a045c08d8119038a066c0d9840d07a601841fd8411077e150c00d827f076e472c01d8c830c7a04fc04381f5049639ac05180630cb23bac13a818502fa25741268593088e28647668f7303fe3f3a126cb27165e192c59540638496150c00d827f076e018c0be4053838e045c08d81190382066c206801b0cea23244bb853f0ae6042446c803b04fe130c0318c8300a5071e206836906460c841bc83d3038e0044208811d06f5071e1b48379002210441df83d304fe58ac090811d00760c8c19089f105f6071c926840d0036150c33180d7239605844e3876f06fa581430b806312a60f3473a8443050221e4126883686fb196c4f8826f01750dee4f886cd04de207c4cc89a307dd0de60e3816886d312941b483d5025d0da61b4803b03de035a1b4c4a507aa18aa0e3c241081a0da4252934506f2462c0e34379a68a338a1b4c4a507aa4afa1b1c6f90e8e02ea1a9c4150da90d3e31081d2869311342258f0e800b4554002418b8316248a122c24512010cfe0158af4866b1ac41af83f885c31c641be8baa853300ec14c407d802201f2144c5830a920e64293850500860e643e48725086a25a4ae6424784420782120c03b02dd047e17493f8821f0eac46e40fda5261f8493340d9815e1ad2023c23312d500a600881171a5e043c497811d0052270c03780fc8053004401b80f10032045c06b801b0c16183402380290d760f2a014c01b0022047408b810f125e219c3be803701ae472c078801901b2037408f96390c16183402380291a5e3bac3bd9135048207e4085901c8483006c008811d022e043c49788670efa00dc06b91cb01e2006406c80dd023e58e4305860d008e00a489a8d2f1dd601bc17040299dd6183438e860b048e00a41208e090dee1a44254828904362664050839283d30f7c17583db03d20f4c6a088f283d30f6c17583df025e07a46a0801107a64d9420b891d2a9907a61e983df07b60bac19a81f900ee07a219ac08702120f5a194c4991afd0bae1e983db0cce14f41758551065207e437c89f1079210540f487471332))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc3a888012616026496240f1826e09ea06ec7172c4e202c4189149100a1e8c8db8811027a133c0de85c1015e041413d91cf03f6036497f93f7287a00fc2a58527013100ee32b82350a39006e05d81ef080e00ec5ac81ef156a03740518a4b02ca2c8448b891b0e2e00cc27d9343140623dc00d82b327362cca06ec0bb16e500ee0f7803301461c2c3508077007622b455788b1144200642d280c901ba280c356801b056609ac9cd8aa081bb2a9c55780330492046a01dc1ef0066028c31e803b083a28fc5a680d7a4e6202c418914909b61c2c2df80b12746345471b92132b5a0244179403b83de00cc350863d014629145a98365255600ec3db85bf27e2161c3f181f5023500ee554841d16b5009e5a98b632a4a2912002c58326fa00148bd401f804e0484175811d19ba009c008911b003e067c8e5803b13e204840ed82650c2606a499284f280771054013c027077e004408c802700760484175811d0ede150c2068161038e184c35086150bc61794128827f048a27c400c80d701e2008406e906320b6111c83440dd81ba3dd47b984471eed03c674685390ac6110c0d840dd8a4e082c47e843b0b06413206bc2eb13e23b4c75988db1cbe23f47644027804e0bac08e8c28804f0044013812105d6091406b83ab142e032408e80dd13ee363c0b189a281bb364406e816304523aca06ec45b2059009e06b83ab048a009c9ff876d09be0484008861329160f141918867028e1722013c3ab002204840138d2f03fe000a013c011048a27c400c8121023a009c8e5861303521a84360925707fa285c06e81f91a7e0ef206ec0dd1ee611247b640dd887636dc2c1903e81af004408c812113e2035c078816f034e03743b78265035213cc37486f124ae09bc1a0877b0005099608c80290cb6581427942479b863dba122c9f1133108a66db8ec6840f1034073840f0841038e1ea80e283ab0f64071c3d10cea033611482bd048d024e4cc826f05ee0b2469580930242075412280e3019a1e320eac0c902c60dac0888d2f26060c745e380e314c20d9c2b78d151765038e34580c917560d441b58b9d1be62f32049ced71d8a0b1c75940578a9601043088570804b07c40ea82ad2035006600c90291ef60ae481c401980323a4c08e83528033009400c90650552081c02d8f9500ae414c1e0809280af0994814820707ea3dec161805b1f2a010c19e826520520aa47bd83530532038a012c01920ca016c1038f7b004a3e54837805720a615243df83d12091015e00c83c720c9006602d820704ca08848148f7b058600947ca906f06a6124c37786490d5618dc7eb81e120a6015c89f93311f5618c400c426586c24194103906f04ca41cc321835306c63dec161805b1f2a09fc82e840b070909961b1836120ca0aa4103805b1f2a0d4c1c7824b04ca44d21c7c363040e3dec161906f11fa0e161df905284cb0e141c7821d11f60994029861284cb00ec0158264871f150c0298613264e0c949a081af0e3e1a3c1da438584fe45c418b8053035d0d8e154820700b63e54049c99901250d8609083528553081c02d8f9506a610441b08092840f0f4c1e490530552081c8148f7b05d641cc1639038840f081c7bd4361802200e412591591ffd0d4e7868f7b058a40e2154d04900860aa4344433d8d124122178c3b70742146417842fda84a481c31994ee85df113c0f442af815a032a14fcb6316a6078419e8b72852b05bc7bf4293975a1804177425f80b22bc2099c323026508fe09f8032847710041a94239878a3a1a0ffc0bb078907a680f83d51d0905f69099441133a258a0afc03f00824f3203ac075106600260578008826f010404c4009827604dc00440f581ea596a04cc58500e20084032965b0e6e1cec8b1850501320a4c3d3415d8b7622ea099c02913d9018603081332ab211842aa41478ea649042af8918828b57e4a4a86df12cd04b6054809481c300a438e947c802f1b7c00b40bb894a00a403b8901072619ba014c71d005202ec03b83930d9502ee252802901c201dc0a2812d0c7a051c32d80bb04960efc0a8817d08be25720a3c0e1025a04ba0a2c12d0052037a096c0290e3a014c03b812d0cd21b2c349843d083504b601480530c1612944fe91f7083503861ee80e1025a0f7c7d5412d8052047406f81158246071a070c3d50e3a0454070831b0de61a542bc811d00520e3c2f7890b104e375208ac71d072605d2070c0290c1627f41ea841b23ee037a014c4a5005203841ef841506c5038635e86c30e3a0384363840d0529038630580290d8616540708115082a08e208ac2eb028d03867d5814504ce021a014c6bd0e3a06c4317802909be1034aae8002805300a420a94b9005603848e58d2f0c16183401480550df21af4361871d022a09bcad480bb0ef644e4204870881c31034305860d00520154361802b0c7a1294a5c876b252210541fe8c6b01c204b40ae8a1f04de03220aec46303d2418c7e884a928cd04b6220815d08c63b3a070cc6b1e1a3bfc7818ead0a620ea4039825f06f5018e0af8a8480531af437980290e3a0e32014c60d0d7a1c740d8862f09021bcc37d802b00521a2c1a3835d04762b8456d82fd025900a635e871d036218b437986fb0c161834014854f00c61af4379848100561c7437d860d005208ec0d8862d0c16153c3178997081a) (ReplayFast.packedGroup 6 0x97c0078ba7150e002406882fb063600043a983ad227e23c406b400197fe0dcc5438c4b0e1630c405885bf003a273c4e58c3b04c603ec0bb80011832014402f879f0f3a1e6c3f1819910620ad409e81392b5a174c33f85a12621017e07d837318961c2c61885bf13ba4dbc0768be3051a0b5c023814c80a303ec1b98a87186202c462585bf24264b7c3a6874b17c61e6c12e810d04660b749b7400980123134a46805101a215bc543805f092648c46188b45105e20d441f87e31b3e0eb472b94ef1cf6186c302864c80bf002402880d1189a017c61d948d0ade30c45a2882f107e043a02fc009189a2a1c02880d10942017c4178835107e1f8c0cb8bff1cae2ba4618405f801231340688051168a30c2004c05101a2003c062800913ae276c5458079188e132c93388050fba05942b68569026a05fc61f8c35085a132c933880b229202cc41888050ffa1c5c90993dd01fa56b402f80730306134c25a81410e5905fe54584a11cae2ba461a413581a2014406287171516002462384cb24ce05942b4856d101620c440287dd10121fd44ed89d7001e300c1b98135187e040c2508c350b7e367c1d6848f2b5a060c1ff41659516002462384cb1a2a30d209ac49509210316062813509ae1364546802b145504d60288a810b7e126c068856f0745043e1868a06818b0144068800f037a15bc24d95a50e2657e4ad1880b0b7616f42ff86030bee20c457e89bf13764602034c565075a016c1d8405198a252346258a89021e2bcc028813518a6135c00882030206016c0368069018a0f5a09ac10f00562bca028c10f15e600ac6288c3d0c3e043c5798c4b151206f46298e4b0022070417d80511139043e628948d1896034426c8a8909365294404883f0fe206f418680eb0c0a518c238864f187a10ac30d94da81af16fc6cf91a70fb501562bb839900aa4b6a068cb53026a034426480d716b2136c2668aa702ca2d4206bc0d1026a13649d58aa681a30344553802b147e028c06b83e501fa2d3206bcb5901a22a9c0518a3f24ce20143fe88090fea04d406b810f16a205fc0529381044a080c0fa8b4e82ff03440088aa6821f03445538077026a029408740d1834a055c0c28077026a05fc13340c181820974068887a834b04d403b8a3f01ae099c0bf8b43034a00ac5ac86830d71069609a807704ce05fc5a180a3147e2a9c09d84d9251202343a3417f844604d406b8a3f014608cc593849b033504d60078b1281af2d4c0bf8b4f03c228fc05184a500360bec18d8b3701ae2a9c0408b4329e61e7c40684952b49035e5a6817f169e0784252801b06362cdc07d837316a601dc0518a3f037a1c5c05880d716b21c7409a8b51092a45ba0bfcb5303c21d4c1d684a3020628fc0518717037a2d3405885bf24fa38dc02d817f0176101a0cdc8292b49064e6228c3d19a6306a044d407011257920a9c60519d1010eb2d803f008612120a4c88900f701ec04081fe80f701ec981800f07ba104420a823b07b613546dc407b82a6052403d93970336069449791d882a708a410981530452021c0c981f2845301f41648d2f2606184a10dcd2f03fd054e468815283ff004498182ec82a70c740a9936326ca01ec0f9c1f30685054e18e88d5063a0e341f986e7063a4c0c0a993030716066c1a18cb71af9054e0a9824e83eb187c24b886e83df08cc4ea41e3861602f20edc30114e1069e30f849728e1067e38b85c1015e07ec4a080670ea2192441a8802800f06f42e086070e2e499c6de819f25322164402880b101a069c1a58305236e20c400341d18b821e4c41a87350ba607642b2821a813315ac04c41b18b3e067c38b87690ece1cfc39981b12746221c0558e228363499c4058831229220143ee81bd012236746cf8b45286a484a0d3c5c1100a202c40891b7229220c43dc873510020ccc2e88275071102de05781bf0b820cc404a95f91a76019c40280210a4e46dc12a91ce8167017415740078e2e17041998d3b0ad6190419685810b52208c8b18775016e08c400380b3133609ea05bc27904ee02dc0f1419f8ace16f4a2341978c420c1c2b789828307160434086852301043e270814b021e060a09ac0291071043e260827f083d01d603781a280e31cd40208071004201d204ec1611d09022e0bc81c1002200360e3955a80132a2c62884a7189a04d462a819715ea074426d800904e2003460e91f9101e03f461a400d801204d462a8a8b189a065c57a81d11756011c075809d239600340874009826a31545458c51189a065c57a81d109b61c5c03c89db13ae2f9c1358c5117ce170409a8c55151631340cb8af524e620148db84db01b2275c4ed81d11b7a0084047880b10621c5c9fb80af04f2161400485a104f6010499187a3183a022c15182ca832f04d462a8a8b18a2313427084d724ce202c4188c350b7e36b45d58165814a04fa09ac33f189a314438b8165026a0554a8680eb067105966288c4d15160cac1f28c3509b203f20b0c05b07ba0bbc0f490230892070c810415f801e04420a3cdb7001f003c03b89990822057c018c41501bd003e03b81610496266401584150d9a0f6c2fa93030066003c05d849302be065c0a38169135254246b78317095207842508031004d05860af94490591057e0088077049626649b28ffe828f0aec423413782be0aba08dc7af0f46)) (q (ReplayFast.packedGroup 6 0x201c40586db10564524909805b04c22194579405f801e0004023805500be01a400e81bd05be002426b849509f620143ee80a5001207040e38011008e124c27080de80d32eb40558c4880bf000400e81bd00aa0b7c023800900be2bdc26c849509f631044028753013e30da02fc001003a0154023800901a2003c03c88050fba1254052805f15d601a4576405f892a01e440391b1100a1f7404b805f017102966178c3900d302d46cf405f892a135c03c880b106201448a48807236220143ee88090fe206f416f92ff092601a4b15875308560eb46cf8bdf13762e8402f80a50db60a6c33f867d0c1203ac2e8856908e60de40b64069837a30b45d18be12426367cae5806903dd025e26b81bd06b2025a05cc3e1182a02d61d68752814b18249bd40978d062784232937a80f3135c933401d808e000400e8495150500760048001003a015454682df01a2003c3a98a81075a2a242df84d7150a294c4468891015600cc51591c725023f1c71b88050b42167c2b48191016a1f7421295cd0e661d9c33e8502803b00745158055151a1a0400084cd008e124c00480790f52020400881c114f24d141ca8a6e80f32a2440687ad238e061c25a8063802205e41a4401d80020154546801d27be20143ee868105be2a24b07842b101a1334023849301a22a042df944700c62a0c24488f080c711e423d8429032a074a023c04700ab02ec004404780aa000402383a50012139c252906080ab011c00082df00ee0344007805501722a34542844509ea201440591b70fba1ff44188051018a2a042df83e7100615a403c806314a602943fe888d1122055c34c8a7906e21b4c14487690e92025c768840d1d8d01e6068807914c9018e05c800f14a6029406880770012000416f815700aa2a340238a85088a13d440287dd0ffa031454083e9101620c40288e2901ae49dc031849f1d9d035e0a18a79046609b2062d2af03224ac454040b980aa0004ad2880b2292002400780b9011a02949ee8ba08173031405482250171031604a805b01710176140941480ab011c00082df00122a240de8c331aa2016c0408203032501462b685a10b9d011e000800f008e0144062805514a628ac27080a509ae3b4202ac05500020144023805b00ba2bcc03380b115d5017602e8008818b014402a805b00122bdc02ec0c5094a0ada028c047000201446298a8d00ce02c461b4051803a011c00082df01a221a402893a300ba30cc97f8bde80bb000402380512746136c007815705be2e8402f888703224a72028c0510001011e02a800105be011c02e801d01ae0004068804701d2017443488050fba46dc02a82df0012043c3ab8be51866306c252931b25ae1a7c0aa82a104460eb42718344821f0344000886909b6007497f8bdf026a3452074c2df18a62a345f48c892b49017602a8047011a000416f805d1456138411f80d7951229942e0800101a213f47f88805040a2794540405d801201540238021094e0004068800f00ba03bc579405d85be06f427e92ff01ae2f7a023c00105be043c02a80470042129c007805d15e6035c575405d8002003c02e811118a61d5c71f8c1a80bb043c023808f00aa00cc01084a700020b7c068800f00ba30dc2df93852cc657e42c189550ada455a02ec00105be00cc27e880b1062201c41591b100aa0344023805d001e136c09a95f9053634542de89bb137e2e8402f95f50b76472407485fd24c104d600084db0012129402d80d10aca08341059023063604d489f88f0826b0ec47da404780660004068800f1512294c51589af150216fcb318047288d043e02a808d00b6031206bc1bd0b7e4e14b31852912a9031600480b9894a0d3a02ac00105be02e46a88c330002015405c80c52b4a202c8a480c7011a138409f40c585be354457540b980aa003c5298a2b0157052c05284e1267901560008055151a0146434880b1062003c5298a89003a0b7c06880ab150216fcb318803008f2a242b48a8d0b4209c443488090f2e22440ab805114f2011c476828d0c1203ac169820905a101468fc888b00a205aa055c80b106220148db8a8901a22994540919d00f3087c05c405580020b7c6a88c37003a000416f84fd1016452406580af1aa203440078bdf05be354426d84fd1016452406581911062055c6198ba100be0b6403c829b2bea11b402a407989b613f44059149019635444dd8c33137e031c04880ab0166201c8d8856d00aa0ea43de80e90e49017e71f956a80ab136c30480eb0fdd01462fd91be8003002400080bb189d000600484a504be003c5d380d100be01445ff82ff0001014602f805104be0dac618801d001e2e9c543800901a218c403c92bd0202494c02a8565041a082433a92130bea1d343cb80eb1131015631892bd03b24b2c1468c4b0e1616fc00e8a8700ee0b8c3ed83e5106a20b43a891b70f46484c05c930700b62f8c60c83f905660a5c02a40798c6230ec625870b186216fc543816120464af43ac91d50202494c1fc85650aee15cc17180d70fb60f9423c883505e21eb43ae8c4280bf014412f836b186200746258a870012034402f8d1322ee0eb414680d71b3e49f42b2820d04161f7c0b88797059d017e23b805100122a1c6258c310c7a03445ff82ff013a0584811849d0ff61d4c3ac87c3075a44fc02980d7230a2722028cc4b1862) (ReplayFast.packedGroup 6 0x2fac68c93f102fa023c04880c105a9005e0c8860106160c643d8882b0f661e5c1ae8719066a005c4a0859f0b42159c0ad815923d60b5433e8850807f1a840318ad314ce0c2c052803f031e53945f5403f80c62b4c1ae802d012e01bc1bf800f1d0e1a8418580a514ce25b44b8803317d60c643db87510f661e5c3d7835d06de4fc4a72817d011e0244060803f059a034cb2d40638172018c01580ad17ed018e05c837f005a025c02e8a6700de080c03140b98176034405c802d012e02fca76929909ae136456c40d1894a029405c81bb017600b404b857b0e320c8c03784af017e0fe407383ad17ee2b4c1b292e309ba252c81b836d0f6e06442e587e308522faa05cc02d012e02fc05d8a6d14ce107451240a5814a2fec5f9802d012e02e456a94d702662fe205cc0a500562fea052c6a101721a845f980a5083a2b5205cc0ad17e502960408bf3013f02e4052809f17d2035c0688ad881af29b41a586728173034404f80a501ae02e43ab8acc8173135c05c40d7814a1d5c51240d1815a00b405f809681730d3494c409f9a5e003c04f80ad01a22e12056c0ad017103460168097014a4b4c3838467013e2fdc5338ad3036a175a052cbd901a22f6c5318bd7011602945ea40d181762f745eb8d2f17aa0d7c11740c7805a0a2c04b40b980ba2ff205ac073013e2f9c0158ad709b20d7494c40ad811601cc02e8be917f6029624d81e2813f1c7c01692d3012d01ce02e8a6b14da022c53294d704a5017602e8073001e2932039c05d14d6022c5328073184a1edc40687a480e706e42338a2480bb01740398467001e2e1a039c07300ba06f401680970022027c05280b9016a569440887b9015a031c2028cbc818f00b404b80ad0172251c5e740c5801e2dfa056c011038204044959560814b027c0de802d012e0bec3009463014a2f840378202814b18040de870d06de32f405e8859066a005c3d786a30c7e029204fc02d012e2f942e1806f04062fc2039c05d08ce057c0168097063a02e423381bd00e6027cad296631012202c3fa91491062173c035808d103a031c056805b0d9e019414e87370206003c3938b7b1706398496640b9805a025c2498074816b02a450588a10926016c04a409f805a025c0398467002205242d28b7d2c022dea039c01102020c7c1dc805b1256124c096405d813e2b5c05a8ad5117a06f405c880510161f743fe9149106203142ff84d703161694567921327ba367c949802100e60172062c70d1a22174a05ccad5005a025c1f581ed15a102d65668ad506de06f4386849b0bfe1e9426b84b72a86062cad188050c821a94052c5cb0219027e045809f083a2f9204fc08b2b922f9c4af84db12b606f41b594a1051e168433e81b101fa2f7a045c02d2c26025a016c1f90059018602f9190805b018404b809f00b64c0c0168dfb00c234bc04b83d324be235402f80f9232235e2016c08b0e8e027c02d809700c234bc9818313005a07141648121014a07248b38d3503e21552052c4a9082235e204fc061012e34bc9f39303062600b42968e871d2a0b1c736402d85d626cc016408b801e025c0458b87001e027c0888b851702126c389409f949a06f45c2408b9a5e0186045800114ce06ec052809f0e32025c252830907121ecc3cd80b506362f4405c84a907a60bac03040b983b24cc49ed875317dd02d602781610579022e0528001012e022c18480ef2c2a2892045c0a5013e000404b8309017a585442c849309ae02ec0458ad8814b027c0008097014a02d45358bed0012025c00080b514d602f4b0a84b109262b5c02d835a816b06fc2b7830f09360ac405e8939070d0296000809f012e299c5fa856f061e51045f5409f8002025c5348bf30376027c5fc95ff0f6e20343d2869717f600ac56a409f894a00045f9808b15aa107405d8bfa801b05e40064061aab604740304097965e02940008097166600ac550846b012e2ccc01584d91541025e0528001013e025c20e8aa1001202ac5968858814b28e405181bd0e2e029455084d909f6202441f87f1012e092c07580831a5e024404781e109361814ad181db08ea11c42b58b23074e0ea421581671666184c59489cd06d60a141bd81ac8163408c02f8efa814b119c04b409f9a5e000404f8aa100562ccc26b9343069a0204592409f883a02ec5994097801e2c32027c57b009e34bc1ee816100f3006c1848000809f1d642bd83db010e0eac14a857b07b6013c20481a3239634bc00d81cf01f1013e2bd83db009e021a034c30902c1011e4c083911ab63132013c1e1008e0da425b8605004d018e5f18bf5073e2fba02fc3dd0242017c1ed800f057a018c1e883c7048e36dc4ce8e8880c70f6c09082bd1cda0f441e3825904b63db202fc3dd07b6003c7bc8121057a0f446db9046802f005c17c4055978a06f452f401d87da0bda004c3690003000400e8009008e015402f806900c6132c93388050ffa1f7424a81bd05be01e45768c41027a1a042814079ac561d4c21583ad1b3e30dc3ae8aea80c7000400e8009008e015402f80690996499c40287fd0fba125404080630da602e2034c4a7037a0b7c6938495187a58ac3a9842b075a30cc27d80b1100a202c3d09149027a484c579805b0405017e000801d037a015416f80470926002402f8c5309ae125461e8753075a30cc27d80b12a22))) (q (q (ReplayFast.packedGroup 6 0x29145b9890512122abc1b28040808f001c02188790086000401f8109000e005c0238a450376003c02a84a1044e0a7a02ad54d080e3232023c0012a86028c46b82670446066a003c043007e003c00b802b00aa04240f08047000e126c015803300320004051890512122abc1ae8041815e1c6450c958d0c92149c2b393a50f06569c020811a800f00ac35080a3000207840038aaf20660d740004007816e001c0cf81632a8501560f08001148a535c510404789261284013403f8086003c00b815f008e1a840158077019200fc00088e711d628dc58d80dd16321a4c07081e109b2001a01fc0470266011c01f8055001e124c4ec806f00ba158c08386e90de21be43198383264e05d41f1405d80de017202ac00f00de015402ec3c908a501564ec849300ee158c8ee86e90df20bf413f88390e560f8a01fc04302be003c170806f008e01dc00c802b019200cc00b803f062e015402e806114a60c2c52f405d802e003c0af802b01920c5c02a8ba706162f1202ac2e12046128402f805514b62e9c5e28bb50c3e549419b85f50aca075463f405580c224e4529403f80aa02bc02e82fb00ca02f403388c5126224b426c803e80cb2e9c5e28b8b0c42054a02ec0af05c201845d38bc5134a2e2c3c1862126a20cda02aca5314b6232c49c40478086057c007801700ba011c02a406180c25692031c2f5017a2f1c5e28b8b0bfe350a023c06f0406070405f80110252011c5d68a61178e2f345dd84990179011e101804714a6296c52f85c314ad011e023820300b20d7c101958d0f661d0c41f8bc5034e2ed202cc059175606f4149405580860174037815f001e005c064845104720f1403180651262294c4968055174d019600b815f0b82003c97187af236e01dc00c85a100d6019439a406b883a296a032c1fd1ed5018e02183c50086003c5308bad178e230c94c4061901a074202ec15f001e005c0008a3703762c8408593f50e862c6a021c017005a010c051800f1636239c4758a371a5e07849818b2109ae0172021d661008501762e088bb007e36f202ac4db00aa0d6403140558e2e02bc1ba84db24e6018c06c8887100a04ec048808f01820b62021cd2f005a057c0168043001e086c0648bc503da01bc18e89d900ba2e2c18080eb0161010e0168043064e07b418e801700aa003c030849300ea032426d806314be126452b40638b8202bc45d80d91b7a499c2cf8021100a46dc13d82790082478c3e8806480c30c9c00b802d00c202bc0de95a500ce066c04a8d3b100a16148f18021236e1e1c645827a80c301ec0f6831d14ae01ac04480c9062a296202ac1ed001e0c9c5dd8bcd14c2126405781bd2bf6019c0cd8d3b0a4e161433b91e28087005c2e081ed005a0dd4030871700aa018c0078bbb129a2f344a88a610c3e126405781bd07d6019c0cd8095100a08ac010810d00860cbc07b825c80c730ac5cf8a7f0652308a02ac017005a018438b85c103da0dd402a800f124a2e544948a51173a12641f580af037a019c30f88051a760434351803e80ab005c007806300de07b418e80730192004414e921100aa13240bd933c80ab276434187170b8201c40de8055149e0674406862680e30a7407987170b82026c4028811236e0b2c04080af00ce066c06c8105011a07341168071028606cc270893c8103154c52f40738e2e0c7426d8359027601cc39480e705b101ce24994011115018e037831d038a040431a9191053a039c249800f0192230c43481b9025501862e0806f03da0c740308101053a003c06488c3178e2f145cc8bb50bfe1c2c30e406180c2003c1814061801e2f1a016d613005901760e280610c6900b6233824b002e028c98180630e2e329c02e8a21156a22c44568aa3037a34bc0f0802d154a101c135402d8c4206f42e080af0e2e0dd434182cb05ca0b5c16d81f70e961e442b585670f5607ec01680ca80bb4c0c6538063002e34bc0dc80a30e2e1704233837503c201cc52582731476188402e8805236e0b2c0868a3d0d02290ca03822326362902039c46700e6028c2e0824b015e020426d92730eae22ec6de80d9100a167c048804100ca46dc39b949104f1020605180af039606e438b85c106ea246c5a0862103be07740408805101646dc3d1810d229220c413c829b03f6032c04c93f68103028c203926680e706e405185c100e602bc39a878f0f2646dc3cd880d0ea220b4ad2927303f6032c40186490c7e246c48b8b41011e0244173813701e901ce05187170b820dd452582731476188402e8805236e0b2c0868277147a1a0411194071485018e00b8ca716762dcc2338a0d00c634bc0f080730d022da4af38d1f07fa053a039c62101462dcc3858a450b820dd4172810d0f22212c8e791eb0446501c55640639a5e284202ed1c7014500fe05785c124ce50f406c88050a4e159c8db87a3005b03c48e74017807e00b404b806300ba0a2c01f806300e6005c04686a1013e01740408acd01d65222039c03f00c6017403b8017018e09bc0624063807e005c0458a6517ca2fa438b8063011a00ac56684d901d6020a031c0170e8e031201fc01701162f8a00bc0b9002e2fd405a80ac802f005c18580a5017201cc24d80bc802f018c185837f0066029438c800f06de00b4533897112da2b4c18c835d0f661edc3d787970ea200fc5fb8601002e) (ReplayFast.packedGroup 6 0x17c00281c50c56464409880ff075612a40d0802d00750126021802900be00140e295cf23aa464403f89b30199010e002831d00520eac00f800506264c0c8e58893008612a4aca8036808700a402f8109236a0a0c143402980520ebc0024029800a4c0c00dd48b0591001600284a50052010400d806f00f1006e25282bd0442006a014c029000a003602984a5003e0032014c005094a12bc00080290eb201a400d4029800a129402e8067005200c608a846300d500a6002810906a601c429384a500ba0c6c257863d008a005c89f83e3082209ba00bc0710952015c0174005800a0beca5a8008800f399477f82431e0100160208005000e00a41e383d1002d00a60378048800f0104002800700220f44015806b00ba11b4a248036800f0104002801106b60f54033806b08c60172002c00500de07e40848007078e0f447d48014802f04247d4806f03f200560228027048601aa003c005047a0c5c037821d0212099c20883e30cf201d400b806d0522046427c400580161d1c002811d07aa00c2002c0010212092c133841104460f8c00c807100aa01ac1d68401000e0d7c00a801713a20012005c4a100be002c02e400d80ce01ac230803680070c94000839d0086019c00187b301ce09fc3cb803908960032001c32500ce06bc12b80290005005e34c8016805b09c4016403f84e200fa01dc03b002d01d613884528007000c23e407384e225ea038c0031ef101b613e801680d7000c7b6406780063dd2030c003041d01760018ede80b7000c7b3405580063daa022c0031cd901060018f688073000c16a403780063df201ac0031d6500be0018f4c804f000c7b740258c32005a00ac0031ee1004e0f28016801b000c7b9400b800200cc20c8493096e009c0758b0106aa2c0a003c34706ba28ca001c077001600bc001800d000e0af407c80411efd001e003800b006d001e005801307a6038c2a18053082200bc003800d0016017c3158011010e0eac073800304d208d411b8893079e0e6c59f81af0161004e005800300a9002e012800b001e000c006803501aa38843b884110f8a0052005c00b001e003472d80190a66075c3b887c5000600d406a9185143a00d41038012804b007c00180248017002c1758003001a00d4502820b06ed00be006802f044207e41e98037828e000c80882a7203d00d6001838305d60d5a017c003005e007c012402f800605a200ad1851439004e2b289f1001e00341df815080170e0c001c0030016000c12082c88017150c02e4003801a003c00989f10006007c175800b03f212a44d191bb058a0542005c01313e2000c1758fa9003e17a4006800b00ce46ec3758d4907c5002e005801313e2000c175800d1b7e462c00f8fa9001a00bc00781d70ee21f144a282c51e1639948c28efe8007000c00982c900be004408c80cf0592004c4f888f9002a01f403040038006004c4f8800b006a017c01b807d012600e48c5878880730c5c009403793e2099c119831726fd00d645984551dfa118c1ed8c008007003400189a3058e2212001c01313e2000c164800f002200d405083ee806b004c16480158022036c88d80448007004c4f8800b001a36fc10e918b03ce0cec02f83fb00fa024c00140138016003400983db00ee00540438267046634aca29812e802b004c005800d04320794695877d2a1210e400a4013801e002c006822100b6017c9f38077010e0fec01a80130ef900d6000800d0cea0da4742803513be0b1c1be403582e600d48ea8185266621e2005c03713e2002c00c853300d60bac01c82c880d700dc4f880190a66002c033801f007305bc01c806181260182033c00f001a018416281aa80c3003c0068e8703fa3f2a005c5f305d2217c02e920501b605bc00583f080bb4e9c05d944a806f003401b8d2b0bd2085c14e4037801a003c01b805d01b6017c0438077223609ba02ec00d0226016a01bc00d04420f6c03b82190aae34ac2f48959030207ac01b83fb10ce4d1a02dc00d08723bec16282008097013c0e440418a7a013c9134037825e003601b800d00ba007c02583d50081012e006805d0386007c02f803700b6027415c82a70095017601b89b1070500de01b800d87aa003c0068db71dfe0b148164029858200a442b4037806e05ba02ac9fb054e0afc77c404ba102112483f404180b607a415c82a720f9003600681f900aa01a4000400d808e010411e804b03f200342c7811d267209f4472808502d1003608e8123024e0bec0fc80550002003c1ea804100b619b4088800d0d1650e43d9877f008e0764108856513e20064816824d1d89015602d8d2f00ba0824478809d023a015202ec3df1a5e12a49f3811d06261fdc0d48d94808f0f7c254404187ba010402d809d008e0634091811d001b003400e405586264c0c6ca89b30591011e02083df0952016c04e8123023a27c402a82671166011c0b4405580b6027408e82c9024604744f8826701ca011e08f85e904fa269a021c381287206da020c1f905f60c241dd8000800f00fc0848043002e028c0008007008200240238055274a088c1334055948a33cc0558872808f00240e080110212078400080a309260d6c053805b00da05841cb88e50152011c24d8a44808f1c649d2940f0185010602381e10936010c0198047000e00fc084801903c20004051800f002e)) (q (ReplayFast.packedGroup 5 0x24697849300160c4c00695a5101220fc00180050056020c02f801280070004007800b001a0f6c1898127092634bc03884a1078e0f440018014801b0004003800f0012002c18982fb00be124c697802f005200b42b78197108a1e0403081d9002212a2005c00100be0eba004d6130001001e0078086800b021c025806d032e013a001c0872b4a202c4188051037a452405988090f361fd438b856f0ad200f401d804909ae03ec43192cd0c5203b42178d510766167c0ae4001800a003c03d804100060c44000808900a9000e002800f010e000403d808b2a9e1ecc3cb8041000e002400e80830112002c033800300d603ac2308038801700140078009003a01ec0054009800a001c022800f00f601044f8801900e2149c000863d0636002402e8023094a005c89f83e3004e071c8f981c10112268a004c005001e01ec0068040800f0014007807b0082047402e8007003a03ac0414007800a003c03d8041023a0174093803100cd00160fc800500de0094003800500de0c8c00780670012080c03c4009800e001417d832300de019c0388045001e07e4019807d003e00d401b80210c86508c0044033801e020c009c0eb00b9001600781f900de0624020821900ea00140094025842a0092003c00f08b20c8c250831705f6124c043807f000e00ac0318058800f116409381f9001e0c8c02f83d1078e0bec249807f01020c5c04380770066020c032814501d6264c003401584b20052002c005007d0196002806480b3001402c4063800a018a045c00505e90226002868a80fb001403e4087800a0442042c0052801020e00280c881030014462407f800a1fb203dc005021501e600289d880eb0014a364073800a28da036c005164101a60028a6080b700145dd4057800a296a029c005178d013e0028b90809700145e64049800a2ee2021c00514bd00f60028948807700145c7402f800a2c6a016c005171500a60028bc4804b0bac1e989f100590026002811114be2eac4b18bb0800b00141ef8025000a00a402782ab001100960178029043200ec004802f0756017c014800525a601cc01281a0805f00ec02f800900520014025802f232244e2017c0291efd0026014802f02c20014027806f001100be0148005009e044c01781f9008200141e9810900320154022806b09e20a9401e83fb00b500ee01488d4805f00240204029805200141d582eb006e05bc0f8402d91f201ac02289b7005d00a6002801185d60b22002c029002200b49f38004805b00a408e800500760c84110802900be00ec00287210642477c092934b0052017c00281c5022e00b201dc0430442010c024802d8052) (q (ReplayFast.packedGroup 2 0x7c01b8d2f0109000e00080090006001417d8313001a06f40089303000e003c00081c51a5e012c036856f0ef2016c026919f008d004600086a1003500360008007001e00140048d2f005e00a42b7800d00a6002e300800b003e00da006d3030001002e35082c924be01c2002d3e70001000e003800f0002) (ReplayFast.packedGroup 1 0xc0078001000e015c6978043001201cc2b7830d000a002c034802b115e020a001c001260600040078003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30658 : (runProg 6 (evenMask 217) (s30658,get4 s30658 0) p30658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R Z7412 u94 94),(R u1 Z3 1)⟩,⟨Z978,(R Z4698 u120 120),Z978,Z978⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5605 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u26 Z2978 26),Z6548,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3990 u72 72),(R Z7583 u94 94),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z4851 u72 72) u103 103),Z1171,Z1171⟩,⟨Z2210,(R Z5964 u82 82),Z2210,Z2210⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4232,Z7817,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1398 26),(R (R Z5187 u112 112) u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2510 49),Z6159,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4424,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5319 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z6382 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3515,(R (R Z7216 u82 82) u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R (R Z7506 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4751 u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1989,(R (R Z5683 u103 103) u112 112),Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z6596,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z290,(R (R Z4036 u72 72) u112 112),Z7648,Z290⟩,⟨(R Z1286 u90 90),Z5058,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6011,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z607 76),Z4262,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1439 76),Z5207,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z7114,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4472,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5365 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,(R Z6406 u94 94),Z2764,Z2764⟩,⟨Z3579,(R (R Z7247 u82 82) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R (R Z7525 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1070,(R (R Z4776 u72 72) u103 103),Z1070,Z1070⟩,⟨(R Z2133 u106 106),Z5742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3080,Z6663,Z3080,Z3080⟩⟩,⟨⟨Z354,Z4132,(R Z7718 u94 94),Z354⟩,⟨(R u26 Z1303 26),Z5082,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2343,(R Z6060 u94 94),Z2343,Z2343⟩,⟨Z3215,Z6942,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z631 15),(R Z4298 u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1496 u94 94),Z5246,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6248,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4524 u103 103),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1846 100),Z5411,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2815 63),(R Z6452 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,(R Z7291 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3885,(R (R Z7557 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1097 u24 24),(R Z4798 u72 72),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u42 Z2150 42),(R (R Z5834 u103 103) u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3109,Z6721,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z449 65),Z4184,Z7758,(R u65 Z449 65)⟩,⟨Z1357,Z5132,Z1357,Z1357⟩,⟨(R u102 Z2383 102),(R (R Z6116 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R Z7040 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,Z4328,Z690,Z690⟩,⟨Z1514,Z5298,Z1514,Z1514⟩,⟨(R u113 Z2636 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R (R Z7191 u82 82) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z940,Z4552,Z940,Z940⟩,⟨(R u100 Z1864 100),Z5458,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2932 49),(R Z6500 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3684,Z7338,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7475,(R u1 Z18 1)⟩,⟨Z985,Z4708,Z985,Z985⟩,⟨(R u102 Z1959 102),(R (R Z5647 u112 112) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6556,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4002 u72 72),Z7592,(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z4856 u72 72) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2236,(R (R Z5976 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u63 Z3138 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4239 u112 112),Z7837,(R u79 Z555 79)⟩,⟨(R u26 Z1405 26),(R Z5191 u120 120),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2526 113),(R Z6172 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4448,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z5341,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2718 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3525,(R Z7223 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R (R Z7510 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1027,(R Z4756 u72 72),Z1027,Z1027⟩,⟨(R Z2002 u40 40),(R Z5706 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),Z6608,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4046 u72 72),Z7674,Z300⟩,⟨(R u26 Z1291 26),(R Z5065 u103 103),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,Z6019,Z2300,Z2300⟩,⟨Z3195,Z6878,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z612 76),Z4267,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1452,(R Z5214 u103 103),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6215 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R Z7123 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z750 79),Z4496,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5370 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6414,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,(R Z7254 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R (R Z7529 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1075,(R Z4782 u72 72),Z1075,Z1075⟩,⟨(R u42 Z2138 42),Z5746,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3091,Z6675,Z3091,Z3091⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4144,(R Z7724 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1307 26),Z5086,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2348,Z6079,Z2348,Z2348⟩,⟨(R Z3226 u94 94),(R (R Z6950 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4305,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1502,(R Z5255 u120 120),Z1502,Z1502⟩,⟨(R u49 Z2597 49),Z6272,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z7171,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4536,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5415 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6459,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3642,(R (R Z7308 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3926,(R (R Z7561 u24 24) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4810 u72 72) u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u42 Z2154 42),(R Z5860 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3113,Z6742,Z3113,Z3113⟩⟩,⟨⟨(R u26 Z465 26),Z4190,Z7763,(R u26 Z465 26)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6122,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7048 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4348,Z694,Z694⟩,⟨(R u26 Z1518 26),(R Z5303 u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2654,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2654,Z2654⟩,⟨Z3467,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z950,(R (R Z4636 u103 103) u112 112),Z950,Z950⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨(R u113 Z2947 113),(R Z6515 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3701,Z7356,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R (R Z7491 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R Z995 u24 24),(R Z4716 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5651 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3013 u90 90),Z6568,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z258,(R Z4007 u72 72),Z7631,Z258⟩,⟨(R u26 Z1239 26),(R Z4893 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2241,(R Z5986 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4245,Z7845,(R u76 Z594 76)⟩,⟨Z1425,Z5196,Z1425,Z1425⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z7096 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4456 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5351,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2733 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R Z7233 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z44 1)⟩,⟨Z1048,(R (R Z4765 u72 72) u120 120),Z1048,Z1048⟩,⟨(R u42 Z2087 42),(R (R Z5728 u103 103) u112 112),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4123,Z7681,(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),(R Z5070 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2315,Z6031,Z2315,Z2315⟩,⟨Z3199,(R Z6901 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z616 76),Z4271,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1468,Z5220,Z1468,Z1468⟩,⟨(R u49 Z2547 49),(R Z6223 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),(R Z4504 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),(R Z5395 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2796 102),Z6432,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3615,(R Z7279 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R (R Z7535 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1083,(R Z4787 u72 72),Z1083,Z1083⟩,⟨(R u42 Z2142 42),(R Z5750 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3095,Z6688,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z408 1),(R Z4160 u103 103),Z7735,(R u1 Z408 1)⟩,⟨(R u26 Z1311 26),Z5096,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u42 Z2354 42),Z6087,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3232 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4311,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),Z5263,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2621 113),Z6292,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z7176 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4540 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5439 u112 112),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6476,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3649,(R (R Z7315 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3958 u112 112),(R (R Z7565 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1129,(R Z4832 u72 72),Z1129,Z1129⟩,⟨(R u42 Z2159 42),(R Z5871 u112 112),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3119,(R (R Z6753 u82 82) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4202,Z7768,(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,(R Z5144 u112 112),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4355 u112 112),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5308 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2671 u36 36),(R (R Z6366 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3495,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z965,(R Z4648 u103 103),Z965,Z965⟩,⟨(R Z1896 u38 38),(R Z5496 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6522 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3710,Z7389,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R (R Z7499 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4726 u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),(R Z5659 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6584,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4028 u72 72),(R Z7640 u94 94),(R Z272 u38 38)⟩,⟨Z1280,(R (R Z4900 u72 72) u112 112),Z1280,Z1280⟩,⟨Z2248,Z5996,Z2248,Z2248⟩,⟨(R u127 Z3163 127),Z6819,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4250,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1429,Z5203,Z1429,Z1429⟩,⟨(R u113 Z2534 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z7106,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4464,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5359 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z7237 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z1057,(R Z4769 u72 72),Z1057,Z1057⟩,⟨Z2122,Z5738,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6655,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4127,(R Z7691 u94 94),(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),Z5075,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2326,(R (R Z6046 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3203,(R Z6914 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z620 15),Z4292,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,Z5241,Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6232 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z4512,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),Z5406,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2806,Z6444,Z2806,Z2806⟩,⟨Z3619,(R Z7286 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R (R Z7553 u24 24) u88 88),Z139⟩,⟨Z1093,(R Z4794 u72 72),Z1093,Z1093⟩,⟨(R u42 Z2146 42),(R (R Z5824 u103 103) u112 112),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3100,Z6703,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u112 112),Z7744,(R u65 Z437 65)⟩,⟨Z1343,Z5101,Z1343,Z1343⟩,⟨(R u42 Z2361 42),(R Z6102 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3237 63),(R Z6988 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4322,Z676,Z676⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6311,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z7184 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z917,Z4546,Z917,Z917⟩,⟨(R u100 Z1859 100),(R Z5451 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2926 49),(R Z6494 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3666,(R (R Z7319 u24 24) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3982 u72 72),Z7574,(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z4838 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z5956,Z2191,Z2191⟩,⟨Z3123,(R (R Z6765 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z530 15),Z4210,Z7796,(R u15 Z530 15)⟩,⟨Z1393,(R (R Z5168 u103 103) u112 112),Z1393,Z1393⟩,⟨Z2477,Z6148,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4362,Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5312,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2688,(R (R Z6372 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3501,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z970,(R Z4684 u120 120),Z970,Z970⟩,⟨(R Z1923 u103 103),(R Z5506 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u26 Z2969 26),Z6535,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3725,(R (R Z7401 u24 24) u88 88),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7423 u94 94),(R u1 Z4 1)⟩,⟨Z979,(R Z4700 u120 120),Z979,Z979⟩,⟨(R u102 Z1956 102),Z5606,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u42 Z2979 42),Z6551,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3992 u72 72),(R Z7584 u94 94),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z4853 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R u63 Z3128 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4234,Z7833,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R Z5188 u112 112),Z1399,Z1399⟩,⟨(R u49 Z2522 49),Z6163,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3262 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4426,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1628 u24 24),Z5321,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7217 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R (R Z7507 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1023,(R Z4752 u72 72),Z1023,Z1023⟩,⟨Z1990,Z5697,Z1990,Z1990⟩,⟨(R u63 Z3030 63),Z6598,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4038 u72 72) u120 120),Z7651,(R u102 Z291 102)⟩,⟨Z1287,Z5060,Z1287,Z1287⟩,⟨(R u76 Z2278 76),Z6014,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3185,Z6847,Z3185,Z3185⟩⟩,⟨⟨(R u76 Z608 76),Z4264,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1440 76),Z5209,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2540 113),(R Z6200 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7117,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4482 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5367,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2766,(R Z6408 u94 94),Z2766,Z2766⟩,⟨Z3589,(R Z7251 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R (R Z7526 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1071,(R Z4779 u72 72),Z1071,Z1071⟩,⟨(R Z2134 u106 106),(R Z5743 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,Z6667,Z3085,Z3085⟩⟩,⟨⟨(R Z374 u24 24),Z4138,(R Z7719 u94 94),(R Z374 u24 24)⟩,⟨(R u26 Z1304 26),Z5083,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2344,Z6063,Z2344,Z2344⟩,⟨Z3220,(R (R Z6947 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),Z5247,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6252 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,Z7163,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z787 79),Z4530,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1847 100),(R (R Z5412 u112 112) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2826 63),Z6454,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R Z7292 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R (R Z7558 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1112,(R Z4801 u72 72),Z1112,Z1112⟩,⟨(R u42 Z2151 42),(R Z5837 u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3110,(R Z6731 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7759,(R u65 Z452 65)⟩,⟨Z1362,(R Z5134 u112 112),Z1362,Z1362⟩,⟨Z2384,Z6118,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,(R Z4338 u103 103),Z691,Z691⟩,⟨Z1515,(R Z5299 u112 112),Z1515,Z1515⟩,⟨Z2645,(R (R Z6356 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3463,(R Z7198 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z941,(R Z4628 u103 103),Z941,Z941⟩,⟨(R u100 Z1868 100),(R Z5460 u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2940 113),(R Z6510 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3686,Z7340,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7485,(R u65 Z19 65)⟩,⟨Z986,(R (R Z4710 u112 112) u120 120),Z986,Z986⟩,⟨(R u102 Z1960 102),(R Z5648 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2992,Z6559,Z2992,Z2992⟩⟩,⟨⟨Z244,(R Z4004 u72 72),Z7596,Z244⟩,⟨Z1181,(R Z4857 u72 72),Z1181,Z1181⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨(R u63 Z3139 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4240 u112 112),Z7839,(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),Z5192,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4450,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5348 u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2719 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R Z7224 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7511 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1037,(R Z4757 u72 72),Z1037,Z1037⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6611,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4048 u72 72),Z7677,(R u15 Z302 15)⟩,⟨(R u26 Z1292 26),Z5067,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2303,Z6022,Z2303,Z2303⟩,⟨Z3196,(R Z6884 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z613 76),Z4268,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1464,Z5216,Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R Z6216 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z7125 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4498 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5371,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2787 102),Z6415,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,(R Z7255 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R (R Z7530 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1076,(R Z4783 u72 72),Z1076,Z1076⟩,⟨(R u42 Z2139 42),(R (R Z5747 u112 112) u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3092,Z6676,Z3092,Z3092⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4146,(R Z7726 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1308 26),Z5087,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u42 Z2349 42),Z6080,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3227 u94 94),(R (R Z6951 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4308,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,Z5256,Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6276,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z7173 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4537 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5416 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2860,Z6460,Z2860,Z2860⟩,⟨Z3644,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3930,(R (R Z7562 u24 24) u88 88),(R u76 Z181 76)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4811 u72 72),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u42 Z2155 42),(R Z5865 u112 112),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3115,(R Z6748 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4191,Z7765,(R u42 (R u26 Z478 26) 42)⟩,⟨Z1371,(R Z5140 u103 103),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6126 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7049 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4350,Z695,Z695⟩,⟨(R u26 Z1519 26),(R Z5304 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2658,(R (R Z6362 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3488,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z951,(R (R Z4638 u103 103) u120 120),Z951,Z951⟩,⟨(R Z1892 u38 38),(R (R Z5484 u103 103) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6516 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3703,Z7357,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R (R Z7496 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1004,(R Z4718 u112 112),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5655 u103 103),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6571,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z259,(R Z4008 u72 72),(R Z7633 u94 94),Z259⟩,⟨Z1254,(R Z4897 u72 72),Z1254,Z1254⟩,⟨Z2242,(R Z5988 u94 94),Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4246,Z7847,(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),Z5197,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2531 113),(R Z6186 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z7097,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4458 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),Z5352,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7234 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R (R (R Z7517 u24 24) u88 88) u94 94),(R u1 Z45 1)⟩,⟨Z1051,(R Z4766 u72 72),Z1051,Z1051⟩,⟨(R u42 Z2089 42),(R (R Z5729 u103 103) u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3056 127),Z6619,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4124,Z7684,(R u15 Z314 15)⟩,⟨(R u26 Z1296 26),Z5071,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2317,(R Z6035 u82 82),Z2317,Z2317⟩,⟨Z3200,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z617 76),Z4272,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1469,Z5221,Z1469,Z1469⟩,⟨(R u49 Z2548 49),(R Z6227 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R Z1788 u36 36),(R Z5396 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2798 102),Z6434,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3616,(R Z7282 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R (R Z7537 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1084,(R Z4788 u72 72),Z1084,Z1084⟩,⟨(R u42 Z2143 42),(R Z5751 u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3096,Z6691,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z420 1),Z4168,Z7736,(R u1 Z420 1)⟩,⟨(R u26 Z1313 26),(R Z5098 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u42 Z2355 42),Z6088,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3233 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4312,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),(R Z5264 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2622 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R (R Z7177 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4542 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5441,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6479,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3661,(R (R Z7316 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3966,(R (R Z7566 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1141,(R (R Z4834 u72 72) u112 112),Z1141,Z1141⟩,⟨(R u42 Z2161 42),(R Z5872 u120 120),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3120,(R Z6754 u82 82),Z3120,Z3120⟩⟩,⟨⟨Z512,Z4204,Z7783,Z512⟩,⟨Z1389,(R Z5145 u120 120),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z7055,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R Z4356 u112 112),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5309 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2681 100),(R (R Z6368 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3496,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z966,Z4676,Z966,Z966⟩,⟨Z1897,(R (R Z5503 u112 112) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z6526 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3718,Z7392,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R (R Z7500 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4728 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),(R Z5660 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3018,Z6587,Z3018,Z3018⟩⟩,⟨⟨(R Z273 u38 38),(R Z4030 u72 72),(R Z7642 u94 94),(R Z273 u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z4902 u72 72) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2254 42),Z5999,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3164 127),Z6826,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4251,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u76 Z1430 76),(R Z5204 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2535 113),(R Z6194 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),Z7108,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5360 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R (R Z6400 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3575,(R (R Z7238 u82 82) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z70 65)⟩,⟨Z1058,(R Z4771 u72 72),Z1058,Z1058⟩,⟨Z2128,(R Z5739 u112 112),Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z6656,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4128,(R Z7692 u94 94),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),Z5076,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2338,(R (R Z6048 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3208,(R Z6915 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),Z4294,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z5243 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,Z7159,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z766 15),(R Z4521 u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1800 100),Z5407,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2808 63),Z6446,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,(R Z7287 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R Z7554 u24 24) u88 88),Z141⟩,⟨Z1094,(R (R Z4795 u72 72) u112 112),Z1094,Z1094⟩,⟨(R u42 Z2147 42),(R (R Z5828 u103 103) u112 112),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3101,Z6713,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),(R Z4178 u120 120),Z7754,(R u65 Z440 65)⟩,⟨Z1344,Z5115,Z1344,Z1344⟩,⟨Z2364,(R Z6104 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z6996,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z680,Z4325,Z680,Z680⟩,⟨(R u26 Z1511 26),(R (R Z5288 u103 103) u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2633 113),Z6314,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7185 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z922,Z4547,Z922,Z922⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5452,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2927 49),(R Z6495 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,(R Z7321 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3984 u72 72),Z7577,(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R (R Z4845 u72 72) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2192,Z5959,Z2192,Z2192⟩,⟨Z3124,Z6767,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4212,Z7804,(R u15 Z531 15)⟩,⟨Z1394,(R Z5170 u103 103),Z1394,Z1394⟩,⟨(R Z2478 u40 40),Z6151,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4364,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5314,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2693 100),(R (R Z6378 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3505,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z972,Z4688,Z972,Z972⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5507 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u42 Z2971 42),Z6536,(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3729,(R (R Z7406 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R Z7440 u94 94),(R u1 Z7 1)⟩,⟨Z980,Z4704,Z980,Z980⟩,⟨(R u102 Z1957 102),(R (R Z5628 u103 103) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6552,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3998 u72 72),(R Z7585 u94 94),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z4854 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2214,Z5970,Z2214,Z2214⟩,⟨(R u63 Z3136 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4237 u112 112),Z7834,(R u79 Z550 79)⟩,⟨Z1401,(R Z5189 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6166,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4428,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1629,(R Z5323 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R Z7221 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R (R Z7508 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1025,(R Z4753 u72 72),Z1025,Z1025⟩,⟨(R Z1998 u40 40),Z5700,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3031 63),Z6600,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4040 u72 72) u120 120),Z7662,(R u102 Z293 102)⟩,⟨(R u26 Z1289 26),Z5061,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6015,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3186,Z6870,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z610 76),Z4265,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1442 u90 90),Z5210,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2541,(R Z6203 u82 82),Z2541,Z2541⟩,⟨Z3317,(R Z7118 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4484 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5368,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,Z6410,Z2768,Z2768⟩,⟨Z3591,(R Z7252 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R (R Z7527 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1072,(R (R Z4780 u72 72) u112 112),Z1072,Z1072⟩,⟨Z2135,(R Z5744 u120 120),Z2135,Z2135⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨(R Z375 u40 40),Z4140,(R Z7722 u94 94),(R Z375 u40 40)⟩,⟨(R u26 Z1305 26),(R Z5084 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2345,Z6067,Z2345,Z2345⟩,⟨Z3224,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),(R Z4302 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,Z5252,Z1499,Z1499⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4532,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1848 100),(R Z5413 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),Z6455,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,(R Z7296 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3902,(R (R Z7559 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4802 u72 72),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u42 Z2152 42),(R Z5853 u112 112),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3111,(R (R Z6734 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨Z455,Z4188,Z7760,Z455⟩,⟨Z1364,(R Z5135 u120 120),Z1364,Z1364⟩,⟨(R u102 Z2394 102),Z6119,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4340 u103 103),Z692,Z692⟩,⟨Z1516,(R Z5300 u120 120),Z1516,Z1516⟩,⟨Z2647,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2647,Z2647⟩,⟨Z3464,(R Z7199 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z948,(R Z4632 u103 103),Z948,Z948⟩,⟨Z1871,(R Z5461 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R Z6512 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3688,(R Z7350 u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R Z7489 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z990,(R (R Z4712 u112 112) u120 120),Z990,Z990⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5649 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3002,Z6563,Z3002,Z3002⟩⟩,⟨⟨Z247,(R Z4005 u72 72),Z7626,Z247⟩,⟨Z1235,(R Z4858 u72 72),Z1235,Z1235⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4242 u120 120),Z7841,(R u79 Z557 79)⟩,⟨(R u26 Z1409 26),Z5193,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2528 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5349 u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2727 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R Z7226 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z4760 u72 72) u103 103),Z1038,Z1038⟩,⟨(R u42 Z2084 42),(R Z5726 u103 103),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3049 127),Z6612,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4121,Z7678,(R u15 Z305 15)⟩,⟨(R u26 Z1293 26),Z5068,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2304,Z6023,Z2304,Z2304⟩,⟨Z3197,(R (R Z6887 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z614 76),Z4269,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1465,Z5217,Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R Z6219 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R Z7127 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),(R Z4500 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2788,Z6416,Z2788,Z2788⟩,⟨Z3613,(R Z7256 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R (R Z7531 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1081,(R Z4784 u72 72),Z1081,Z1081⟩,⟨(R u42 Z2140 42),(R Z5748 u112 112),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3093,Z6683,Z3093,Z3093⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4148,(R Z7729 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1309 26),Z5091,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2351,Z6083,Z2351,Z2351⟩,⟨(R Z3228 u94 94),(R (R Z6953 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4309,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,(R Z5260 u103 103),Z1504,Z1504⟩,⟨(R u49 Z2609 49),Z6283,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3394,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4538 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1852 100),Z5417,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2880 u40 40),Z6472,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3645,(R (R Z7310 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3950,(R (R Z7563 u24 24) u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4812 u72 72),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u42 Z2156 42),(R (R Z5869 u112 112) u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3117,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z486 76),Z4192,Z7766,(R u76 Z486 76)⟩,⟨Z1375,Z5142,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7050 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,(R Z4353 u112 112),Z696,Z696⟩,⟨Z1520,Z5305,Z1520,Z1520⟩,⟨Z2660,(R (R Z6363 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3489,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z960,(R (R Z4640 u103 103) u120 120),Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z5486 u103 103),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6518 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3704,Z7361,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R (R Z7497 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1005,(R Z4720 u112 112),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5657,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6580,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z261,(R (R Z4018 u72 72) u103 103),(R Z7638 u94 94),Z261⟩,⟨Z1273,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1273,Z1273⟩,⟨(R u42 Z2243 42),Z5990,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3154 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4247,Z7850,(R u76 Z599 76)⟩,⟨Z1427,(R Z5200 u103 103),Z1427,Z1427⟩,⟨(R u113 Z2532 113),(R Z6188 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),Z7102,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4460 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1659,Z5357,Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,(R Z7235 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z62 65)⟩,⟨Z1052,(R Z4767 u72 72),Z1052,Z1052⟩,⟨Z2099,(R Z5730 u103 103),Z2099,Z2099⟩,⟨(R u127 Z3057 127),Z6623,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4125,Z7686,(R u15 Z315 15)⟩,⟨(R u26 Z1297 26),Z5072,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2318,(R Z6036 u82 82),Z2318,Z2318⟩,⟨Z3201,(R Z6907 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4282 u103 103),Z618,Z618⟩,⟨Z1470,Z5235,Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z6228 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z7136,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z760 15),Z4508,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R Z5404 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2799 102),Z6435,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3617,(R Z7283 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R (R Z7541 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1085,(R (R Z4791 u72 72) u103 103),Z1085,Z1085⟩,⟨(R u42 Z2144 42),Z5752,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3097,Z6695,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z426 1),Z4172,Z7742,(R u1 Z426 1)⟩,⟨(R u26 Z1314 26),(R Z5099 u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2358,Z6091,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4318,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R Z5265 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2623 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R Z7178 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u26 Z875 26),(R Z4544 u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5443,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6480,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3663,(R (R Z7317 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3978 u72 72),(R Z7567 u94 94),(R u1 Z211 1)⟩,⟨Z1142,(R (R Z4835 u72 72) u120 120),Z1142,Z1142⟩,⟨(R u42 Z2162 42),Z5954,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3121,(R Z6760 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z524 15),Z4206,Z7786,(R u15 Z524 15)⟩,⟨Z1390,Z5146,Z1390,Z1390⟩,⟨(R Z2475 u40 40),Z6139,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),(R Z7057 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,(R Z4358 u120 120),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5310 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,(R (R Z6370 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3498,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z967,(R Z4680 u112 112),Z967,Z967⟩,⟨(R u102 Z1905 102),(R Z5504 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,(R Z6532 u94 94),Z2965,Z2965⟩,⟨Z3719,(R (R Z7399 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u65 Z32 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4730,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),Z5661,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3023 63),Z6591,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z281,(R Z4032 u72 72),Z7646,Z281⟩,⟨(R Z1283 u90 90),(R Z4903 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6006,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3165 127),(R Z6836 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4252,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1437 76),(R Z5205 u120 120),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2536 113),(R Z6195 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z7112,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5361,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z6402,Z2753,Z2753⟩,⟨Z3577,(R (R Z7244 u82 82) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R (R Z7522 u24 24) u88 88),Z88⟩,⟨Z1063,(R Z4772 u72 72),Z1063,Z1063⟩,⟨(R Z2130 u106 106),(R Z5740 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4129,(R Z7693 u94 94),(R u79 Z343 79)⟩,⟨(R u26 Z1301 26),Z5077,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2339,Z6054,Z2339,Z2339⟩,⟨Z3209,Z6917,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),Z4295,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),(R Z5244 u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),(R Z4522 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1817 u103 103),(R Z5408 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2811 63),Z6448,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,(R Z7289 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3883,(R (R Z7555 u24 24) u88 88),Z147⟩,⟨Z1095,(R (R Z4796 u72 72) u120 120),Z1095,Z1095⟩,⟨(R u42 Z2148 42),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3106,(R Z6714 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R Z4180 u120 120),Z7755,(R u65 Z441 65)⟩,⟨Z1355,(R Z5124 u120 120),Z1355,Z1355⟩,⟨(R u42 Z2367 42),Z6108,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3239 63),Z7034,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,Z4326,Z688,Z688⟩,⟨(R u26 Z1512 26),(R (R Z5289 u103 103) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2634 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z934,Z4548,Z934,Z934⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5453,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2929 49),(R Z6496 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3680,(R Z7332 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3986 u72 72),(R Z7578 u94 94),(R u65 Z226 65)⟩,⟨Z1167,(R Z4847 u72 72),Z1167,Z1167⟩,⟨Z2197,Z5960,Z2197,Z2197⟩,⟨(R u63 Z3125 63),(R Z6768 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4224 u103 103),Z7807,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1395 26),(R Z5183 u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2479 u40 40),Z6152,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,Z4366,Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5315,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u120 120),(R (R Z6380 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3506,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z973,Z4692,Z973,Z973⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5508,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u26 Z2972 26),Z6539,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3733,(R (R Z7407 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R Z7443 u94 94),(R u1 Z8 1)⟩,⟨Z984,Z4706,Z984,Z984⟩,⟨(R u102 Z1958 102),(R Z5640 u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u42 Z2982 42),Z6555,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4000 u72 72),(R Z7587 u94 94),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R (R Z4855 u72 72) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2217,(R (R Z5974 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u63 Z3137 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4238 u112 112),Z7836,(R u79 Z551 79)⟩,⟨Z1403,(R Z5190 u120 120),Z1403,Z1403⟩,⟨(R u113 Z2525 113),Z6168,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z7090 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),(R Z4440 u103 103),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z5325,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,(R Z7222 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R (R Z7509 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1026,(R Z4755 u72 72),Z1026,Z1026⟩,⟨(R Z2001 u40 40),(R Z5704 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),Z6607,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4044 u72 72),Z7673,(R Z294 u72 72)⟩,⟨(R u26 Z1290 26),Z5062,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨Z3194,Z6873,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z611 76),Z4266,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6212 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7122 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4492,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5369 u112 112),Z1712,Z1712⟩,⟨(R Z2776 u38 38),Z6411,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,(R Z7253 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R (R Z7528 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1074,(R (R Z4781 u72 72) u120 120),Z1074,Z1074⟩,⟨(R u42 Z2137 42),Z5745,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3087,Z6672,Z3087,Z3087⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4142,(R Z7723 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1306 26),(R Z5085 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2347,Z6071,Z2347,Z2347⟩,⟨(R Z3225 u94 94),(R (R Z6949 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4304 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1501 26),(R Z5254 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2596 49),Z6260,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩,⟨⟨Z811,Z4534,Z811,Z811⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5414 u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z2850 127),Z6456,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,Z7304,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3907,(R (R Z7560 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4809 u72 72) u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u42 Z2153 42),(R Z5859 u112 112),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3112,Z6738,Z3112,Z3112⟩⟩,⟨⟨Z459,Z4189,Z7762,Z459⟩,⟨Z1366,Z5136,Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),Z6120,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z7047 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4346,Z693,Z693⟩,⟨(R u26 Z1517 26),Z5301,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2652,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2652,Z2652⟩,⟨Z3465,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z949,(R (R Z4634 u103 103) u112 112),Z949,Z949⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R Z6514 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3699,(R Z7352 u94 94),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z21 65)⟩,⟨(R Z992 u24 24),(R Z4714 u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5650 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3012 u106 106),Z6566,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,(R Z4006 u72 72),Z7629,Z249⟩,⟨(R u26 Z1236 26),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,Z5982,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4244 u120 120),Z7843,(R u76 Z593 76)⟩,⟨Z1412,Z5195,Z1412,Z1412⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4454 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1655 u94 94),Z5350,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2731 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,(R (R Z7227 u82 82) u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z4764 u72 72) u112 112),Z1046,Z1046⟩,⟨(R u42 Z2086 42),(R Z5727 u103 103),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3050 127),Z6615,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4122,Z7679,(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),(R Z5069 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2312,Z6026,Z2312,Z2312⟩,⟨Z3198,Z6895,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z615 76),Z4270,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1467,(R Z5218 u112 112),Z1467,Z1467⟩,⟨(R u49 Z2546 49),(R Z6220 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z4502 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R (R Z5393 u103 103) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2789 102),Z6426,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3614,(R Z7278 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R (R Z7534 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1082,(R Z4786 u72 72),Z1082,Z1082⟩,⟨(R u42 Z2141 42),(R Z5749 u112 112),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3094,Z6684,Z3094,Z3094⟩⟩,⟨⟨Z406,(R Z4158 u103 103),(R Z7731 u94 94),Z406⟩,⟨(R u26 Z1310 26),(R Z5094 u103 103),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2352,Z6084,Z2352,Z2352⟩,⟨(R Z3229 u94 94),(R (R Z6954 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4310,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),Z5262,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2610 49),Z6288,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7175 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4539 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1854 100),Z5432,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6475,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3647,(R (R Z7314 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3954,(R (R Z7564 u24 24) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4827 u72 72),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u42 Z2157 42),(R (R Z5870 u112 112) u120 120),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3118,(R Z6752 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z496 76),Z4194,Z7767,(R u76 Z496 76)⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7052 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,(R Z4354 u112 112),Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5307 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2665,(R (R Z6364 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3491,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z964,(R Z4644 u103 103),Z964,Z964⟩,⟨(R Z1894 u38 38),(R Z5495 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6520 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3708,Z7384,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R (R Z7498 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1006,(R Z4724 u120 120),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5658,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6583,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4020 u72 72) u103 103),(R Z7639 u94 94),(R Z271 u38 38)⟩,⟨Z1274,(R (R Z4899 u72 72) u112 112),Z1274,Z1274⟩,⟨(R u42 Z2245 42),Z5991,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3162 127),(R Z6818 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4249,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1428 76),Z5202,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2533 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z7104,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4462,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5358,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,(R Z7236 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z63 65)⟩,⟨Z1053,(R Z4768 u72 72),Z1053,Z1053⟩,⟨Z2109,(R Z5731 u103 103),Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z6624,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4126,(R Z7688 u94 94),(R u15 Z317 15)⟩,⟨(R u26 Z1298 26),Z5073,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2319,Z6042,Z2319,Z2319⟩,⟨Z3202,(R Z6913 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z619 15),(R Z4284 u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z5236,Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6230 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,Z7147,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),Z4510,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5405 u120 120),Z1791,Z1791⟩,⟨(R Z2801 u120 120),Z6438,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3618,(R Z7284 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R (R Z7552 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1086,(R Z4793 u72 72),Z1086,Z1086⟩,⟨(R u42 Z2145 42),(R Z5823 u103 103),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3099,Z6700,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),(R Z4174 u112 112),Z7743,(R u65 Z434 65)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨(R u42 Z2360 42),Z6095,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3235 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4320,Z671,Z671⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨(R u113 Z2624 113),Z6298,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z7183 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z887,Z4545,Z887,Z887⟩,⟨(R u100 Z1858 100),(R Z5450 u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2914 49),Z6490,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3665,(R (R Z7318 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3980 u72 72),Z7573,(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),(R Z4837 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,Z5955,Z2189,Z2189⟩,⟨Z3122,(R Z6761 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z525 15),Z4208,Z7793,(R u15 Z525 15)⟩,⟨Z1392,Z5147,Z1392,Z1392⟩,⟨(R Z2476 u40 40),Z6147,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),Z7063,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,(R Z4360 u120 120),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5311 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2687 100),(R (R Z6371 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3500,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z969,(R Z4682 u120 120),Z969,Z969⟩,⟨(R u102 Z1906 102),(R Z5505 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u42 Z2968 42),Z6534,(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3722,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3799,(R (R Z7502 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z1021 u88 88),Z4732,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1975 102),Z5662,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3024 63),Z6595,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4034 u72 72) u112 112),Z7647,(R u102 Z282 102)⟩,⟨(R Z1285 u90 90),Z5057,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u100 Z2276 100),Z6008,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3166 127),(R Z6838 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4254,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1438,Z5206,Z1438,Z1438⟩,⟨(R u113 Z2537 113),(R Z6196 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z7113,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4470,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5362,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,Z6404,Z2755,Z2755⟩,⟨Z3578,(R (R Z7245 u82 82) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R (R Z7523 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1064,(R Z4773 u72 72),Z1064,Z1064⟩,⟨(R Z2131 u106 106),Z5741,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3079,Z6660,Z3079,Z3079⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4130,(R Z7696 u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1302 26),(R Z5080 u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2342,Z6055,Z2342,Z2342⟩,⟨Z3214,(R (R Z6932 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),Z4296,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1495 u94 94),Z5245,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6244,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7161,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z768 15),(R Z4523 u103 103),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5409 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2814 63),(R Z6450 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,(R Z7290 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z153,Z3884,(R (R Z7556 u24 24) u88 88),Z153⟩,⟨Z1096,(R Z4797 u72 72),Z1096,Z1096⟩,⟨(R u42 Z2149 42),(R (R Z5833 u103 103) u112 112),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3108,(R (R Z6717 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),Z4182,Z7756,(R u65 Z446 65)⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R (R Z6114 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4327,Z689,Z689⟩,⟨(R u26 Z1513 26),(R Z5291 u103 103),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2635 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7189 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z935,Z4550,Z935,Z935⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5456 u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2930 49),(R Z6499 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3683,Z7333,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3988 u72 72),(R Z7582 u94 94),(R u65 Z227 65)⟩,⟨Z1168,(R Z4848 u72 72),Z1168,Z1168⟩,⟨Z2198,(R Z5962 u82 82),Z2198,Z2198⟩,⟨(R u63 Z3126 63),Z6775,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4230,Z7814,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1396 26),Z5186,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4422,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1606,Z5316,Z1606,Z1606⟩,⟨Z2700,(R (R Z6381 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3510,(R Z7215 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z974,(R Z4696 u112 112),Z974,Z974⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5604 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u42 Z2977 42),Z6547,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3735,(R (R Z7409 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30658 ok30658)
