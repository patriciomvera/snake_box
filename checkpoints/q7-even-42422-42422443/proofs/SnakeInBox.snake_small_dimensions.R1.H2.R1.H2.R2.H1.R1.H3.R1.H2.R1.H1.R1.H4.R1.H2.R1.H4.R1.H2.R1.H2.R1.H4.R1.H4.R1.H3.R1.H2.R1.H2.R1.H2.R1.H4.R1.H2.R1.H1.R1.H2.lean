import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s32699 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 1044943972181000248) (lf 90117)) (node (lf 15369347237) (lf 7084306408210998558736) (lf 15369347237) (lf 15369347237)) (node (lf 16040714443) (lf 9298086856935755857978) (lf 16040714443) (lf 16040714443)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 3277149) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 8855211860285916020764) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798002144061571270) (lf 9396019212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114419) (lf 972854491232043020) (lf 16712114419) (lf 16712114419))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 9297942731852075089960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1062954526426628132) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 127554355527716) (lf 16980599019) (lf 16980599019))) (node (node (lf 87971467575436) (lf 1080959575597277230) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 9298023798844391161900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 129757338239036) (lf 16577781959) (lf 16577781959)) (node (lf 8657969249) (lf 13153894456) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3350935) (lf 945864778902454332) (lf 1597579)) (node (lf 6715398561535624495238) (lf 6715398548333900709904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63228026216531) (lf 8855419045659984740416) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194287) (lf 7453376393276635529224) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 3178861) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119165653132) (lf 9150404801462079504412) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711950553) (lf 1062926485121916940) (lf 16711950553) (lf 16711950553)) (node (lf 8121147495) (lf 8707809035685718540300) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 878301993364799516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138001260109995) (lf 8855301938875533361192) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 882798991828877354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68726792364093) (lf 8117477209723059650596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 1080971125435793466) (lf 1319067) (lf 1319067)) (node (lf 5973254153) (lf 9298239971626505338924) (lf 5973254153) (lf 5973254153)) (node (lf 136905372803301) (lf 1062958370959122502) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 15838576700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 8043645186436697161744) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14564352197) (lf 9298167932724164952142) (lf 14564352197) (lf 14564352197)) (node (lf 16175194345) (lf 90169349013516) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293049477) (lf 3309941) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 8265069172313467502620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 122608700391444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 491540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563942537) (lf 864783491928686632) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311901) (lf 9150593959243499175976) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 134151559610406) (lf 1056879) (lf 1056879))) (node (node (lf 4362346525) (lf 981897981551394894) (lf 4362346525) (lf 4362346525)) (node (lf 15772278987) (lf 9150449847353957941294) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1099000918718709842) (lf 16040960235) (lf 16040960235)) (node (lf 3522833) (lf 118760812511306) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 8707836089169320017990) (lf 11208417415)) (node (lf 58827831894059) (lf 7084306414808068325404) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587207) (lf 74773166194696) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 97865930522636) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 16443138213) (lf 6862963506918730334248) (lf 16443138213) (lf 16443138213)) (node (lf 16980353243) (lf 12819136548) (lf 16980353243) (lf 16980353243)) (node (lf 141303956283625) (lf 1044942872669356052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 878307491996762156) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922720) (lf 8264961094718503436332) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906676901) (lf 1004410480989077554) (lf 15906676901) (lf 15906676901)) (node (lf 2056415) (lf 134151828045866) (lf 2056415) (lf 2056415))) (node (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 1810629) (lf 7084387493895012302902) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314407980) (lf 738665108095533064) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227941) (lf 134155183489116) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 1044950569250865208) (lf 155659)) (node (lf 88859811120685952419553314) (lf 8264898028930557345808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 9298276008120105762874) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3408225) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 6862972507520915324956) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 76972189777932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 1098955282677465100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 1008913528579162128) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023593) (lf 8264961092519480180776) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 1004400584578973734) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16846315707) (lf 1044925280483213348) (lf 16846315707) (lf 16846315707))) (node (node (lf 120956816408716) (lf 878307492667850806) (lf 120956816408716) (lf 120956816408716)) (node (lf 1035945575865442498) (lf 9298086849239174463532) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 14496235576) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3473729) (lf 945866977925742652) (lf 1089541)) (node (lf 8486322024707295297670) (lf 7895990169053459496976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470404365078690807826) (lf 9150593972437638709312) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 3342701) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 8855274910680699322396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 90166329114644) (lf 1794139) (lf 1794139)) (node (lf 7986896951) (lf 8560280119092047478796) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 963877533110681628) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078634) (lf 8043708250025619996712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 1062972119015325738) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 8707908128071660404772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826977) (lf 963877535526600768) (lf 1826977) (lf 1826977)) (node (lf 1477229060987322376) (lf 8855256906177794457646) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1117024664621465828) (lf 972888576562495562) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 118760409858116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3539273) (lf 7748542345840383574084) (lf 13221798021)) (node (lf 128104447402149) (lf 9298023783451228373008) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443400389) (lf 9298140915524447191126) (lf 16443400389) (lf 16443400389)) (node (lf 17248952553) (lf 7748371178268217606156) (lf 17248952553) (lf 17248952553))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920813158002606098) (lf 9298122869240100470812) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 122609103093780) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621122617) (lf 14093533204) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14496743560) (lf 981891932425502760) (lf 14496743560) (lf 14496743560)) (node (lf 516151) (lf 9298275998224501112872) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 14967079004) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 990883183661121574) (lf 1007711) (lf 1007711))) (node (node (lf 6510092321) (lf 1135020368882270286) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 9150512897748741242926) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1044956066809110620) (lf 16040943819) (lf 16040943819)) (node (lf 3277077) (lf 134153975529546) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3359063) (lf 7969939306820854759498) (lf 1122313)) (node (lf 96218878664843) (lf 8264898035527627112476) (lf 96218878664843) (lf 96218878664843)) (node (lf 47834326425623) (lf 1004411577682149384) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 108861046964236) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 3506559) (lf 13892968591) (lf 13892968591)) (node (lf 1999012) (lf 8043555127638289121320) (lf 1999012) (lf 1999012)) (node (lf 16980386013) (lf 1004410480049553444) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812360920) (lf 91270471270436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698373275) (lf 1008900885470511148) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 7084387488397454164012) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 107764957872184) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2023615) (lf 7969885246033140170794) (lf 2023615) (lf 2023615))) (node (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 1810573) (lf 9150449851752004452406) (lf 1810573) (lf 1810573)) (node (lf 16175177963) (lf 90169080578056) (lf 16175177963) (lf 16175177963)) (node (lf 3162407) (lf 909824986230259762) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 1062970465587003448) (lf 1138821)) (node (lf 96218610196615) (lf 6420241635954756255760) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079631) (lf 8855365002464456196160) (lf 16175079631) (lf 16175079631)) (node (lf 7584210991) (lf 74770817679368) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 8043564128240474112028) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901719) (lf 909804096918732812) (lf 8120901719) (lf 8120901719)) (node (lf 16712114405) (lf 7748524300655548481548) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 878294296783290396) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487963) (lf 8264979106917989695528) (lf 33539064487963) (lf 33539064487963)) (node (lf 17248821465) (lf 1004418176765280294) (lf 17248821465) (lf 17248821465)) (node (lf 9298289549712696230074) (lf 990882084149493796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 1008913531129298998) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 9298122878036193493036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 1062957277017636932) (lf 8121098345) (lf 8121098345)) (node (lf 17249018081) (lf 16375513144) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1098989367538040892) (lf 4630585349)) (node (lf 57727112241189) (lf 9297942718657935556624) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 9298276011418640646208) (lf 16309215443) (lf 16309215443)) (node (lf 13577380161132323242088) (lf 8560280116893024223240) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 3441009) (lf 9731940491) (lf 9731940491)) (node (lf 11142112669538808283150) (lf 7896071240443822080028) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608357357961242) (lf 122606955347988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 882795691481792532) (lf 16712130791) (lf 16712130791))) (node (node (lf 1499287) (lf 1116999920441557020) (lf 1499287) (lf 1499287)) (node (lf 35738222026797) (lf 8855401018067335692328) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 1826872) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 11140562982) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826971) (lf 1008913531800387648) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 8264979110216524578862) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465768) (lf 1062960569982378058) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178765) (lf 134153572876356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 8707854102468317904964) (lf 4764803079)) (node (lf 127554691580068) (lf 8265123208911926280208) (lf 127554691580068) (lf 127554691580068)) (node (lf 16443482309) (lf 8855446081551400173658) (lf 16443482309) (lf 16443482309)) (node (lf 7852679219) (lf 91268860657676) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3187075) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 8855446047466539712540) (lf 16308953267) (lf 16308953267)) (node (lf 12839492374438441861148) (lf 122610042732564) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 66527500640313) (lf 15838576660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946378259) (lf 1116985074618007587) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 7600842279266732589100) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 15839256684) (lf 7852564517) (lf 7852564517)) (node (lf 115457138689183988937637950) (lf 11408965674) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813469) (lf 1117010366271782998) (lf 15100813469) (lf 15100813469)) (node (lf 1810635) (lf 9298122879135705120814) (lf 1810635) (lf 1810635)) (node (lf 15772246187) (lf 1099008066416705644) (lf 15772246187) (lf 15772246187)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751602697) (lf 3539287) (lf 9003002010946742485066) (lf 2751602697)) (node (lf 129204227498123) (lf 6420241642551826022428) (lf 129204227498123) (lf 129204227498123)) (node (lf 103367511432038939215151126) (lf 76972189450252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 120955675049996) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 138551552344099) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 9297933724652820332584) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 909817291058266148) (lf 16980353181) (lf 16980353181)) (node (lf 1153058410315186392) (lf 11006312484) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537050976269) (lf 1116999921515298860) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 8855274919476792344620) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 129757338239032) (lf 7986798631) (lf 7986798631)) (node (lf 2105473) (lf 11945869362) (lf 2105473) (lf 2105473))) (node (node (lf 10773348923201055662114) (lf 6862891436130552741904) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1062970471896088716) (lf 9150593966940080570422) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726061) (lf 747672308961034248) (lf 15906726061) (lf 15906726061)) (node (lf 3424553) (lf 118753161871416) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 990899676335603772) (lf 1204359)) (node (lf 100617059360903) (lf 8043555114444149587984) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974417) (lf 8855401031261475225664) (lf 1974417) (lf 1974417)) (node (lf 7449731119) (lf 7305793433487435923464) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3260771) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723149) (lf 9297942725255005323292) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777879) (lf 1004418175020449804) (lf 1777879) (lf 1777879)) (node (lf 2072821) (lf 8117477196528920117260) (lf 2072821) (lf 2072821))) (node (node (lf 1243008891726479364) (lf 878296495806578716) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550665754) (lf 7600923341861002149928) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1099000915765919782) (lf 876645) (lf 876645)) (node (lf 70926889492573) (lf 8707745998485074772004) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 778267) (lf 878307492936286266) (lf 778267) (lf 778267)) (node (lf 7047159879) (lf 8855446056262632734764) (lf 7047159879) (lf 7047159879)) (node (lf 108807751488355205487820840) (lf 909835982755938374) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17248821441) (lf 14093533244) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 1062970465587003452) (lf 2483200005)) (node (lf 31338833158153) (lf 7084387473004291375120) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309182611) (lf 9298122896727891165262) (lf 16309182611) (lf 16309182611)) (node (lf 1657395039200723048) (lf 9395404812) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940485) (lf 3539313) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 9150449837458353291292) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 122607492284436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880247) (lf 990883183660941332) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 878296496611885096) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 8855419032465845207080) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 14966882372) (lf 1990851) (lf 1990851)) (node (lf 1153060609606910172) (lf 118758396592166) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564815) (lf 1116998268757762112) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 7896071250339426730030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 990907373118521426) (lf 7315742763) (lf 7315742763)) (node (lf 3326221) (lf 127556637229126) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 8117477228414757322822) (lf 11208302727)) (node (lf 1400875) (lf 6346436651858344083484) (lf 1400875) (lf 1400875)) (node (lf 134154915823812) (lf 9298276025712291807322) (lf 134154915823812) (lf 134154915823812)) (node (lf 16577896691) (lf 8117315066942334484492) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 9298239962830412316700) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103322218715) (lf 129757338238996) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445145505848) (lf 120952453529620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 1135014319756378152) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 6863008545114027376684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 16375513183) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 111062083518506) (lf 2105567) (lf 2105567))) (node (node (lf 12953329809) (lf 1117012567442522202) (lf 12953329809) (lf 12953329809)) (node (lf 13624713357) (lf 9298167915131978907694) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930661) (lf 76974940848136) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473695) (lf 129756868477016) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9731907717) (lf 3473755) (lf 9003074085033454960744) (lf 9731907717)) (node (lf 129205167022219) (lf 7600833263271384809500) (lf 129205167022219) (lf 129205167022219)) (node (lf 119311441649815) (lf 860280996711710732) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675407238955417700) (lf 76969840934924) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 855784546461073558) (lf 8043564134837543878696) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778319) (lf 1004418176631062564) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 111061680865316) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 878307492130979886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1876165) (lf 7896071249239915102252) (lf 1876165) (lf 1876165)) (node (lf 15638257863) (lf 111057050353724) (lf 15638257863) (lf 15638257863)) (node (lf 8658067521) (lf 120958225186866) (lf 8658067521) (lf 8658067521))) (node (node (lf 11611218085) (lf 6346436645261274316816) (lf 11611218085) (lf 11611218085)) (node (lf 12322848423038629232654) (lf 8265006138411358617658) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980517101) (lf 97865662087176) (lf 16980517101) (lf 16980517101)) (node (lf 3260715) (lf 891820483057057848) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 1062958370958917688) (lf 155653)) (node (lf 8412490009117514285188) (lf 7600815242275805528080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197967) (lf 8265105217603160948794) (lf 13893197967) (lf 13893197967)) (node (lf 15906676909) (lf 111059801817096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 3342685) (lf 1006739467) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 9150359765465805717532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191327264458147414166) (lf 14966423564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549875) (lf 990868890009960460) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 927848735286345744) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 6863008542915004121128) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 1062939679261450276) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 129753378816036) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 1080971124630487086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 8265069181109560524844) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 134155384815676) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 13288128568) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3375425) (lf 972886377069330492) (lf 1335443)) (node (lf 8486322024707362447522) (lf 6862972500923845558288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618214931) (lf 9150566950839874437184) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 7748524298456525225992) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (node (lf 129753983303844) (lf 9297978754052024352796) (lf 129753983303844) (lf 129753983303844)) (node (lf 1843417) (lf 1062972117002059788) (lf 1843417) (lf 1843417)) (node (lf 8121147479) (lf 9002956940865608237068) (lf 8121147479) (lf 8121147479))) (node (node (lf 151734483853316) (lf 878304192388087836) (lf 151734483853316) (lf 151734483853316)) (node (lf 138001260109979) (lf 9150449844055423057960) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419804) (lf 8560199067492894195748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 1116999922454822970) (lf 1319063) (lf 1319063)) (node (lf 7046995977) (lf 9298276000423524368428) (lf 7046995977) (lf 7046995977)) (node (lf 132506789388457) (lf 1062972120894373958) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227907) (lf 16375513148) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 8117459212916736180292) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 8265006115321614434320) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443449555) (lf 9298276019115222040654) (lf 16443449555) (lf 16443449555)) (node (lf 141303419347177) (lf 738667308729532428) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 9298086840443081441308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 108858027065364) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 13153894420) (lf 2039929) (lf 2039929))) (node (node (lf 10738647176) (lf 878307491728326696) (lf 10738647176) (lf 10738647176)) (node (lf 68723570745373) (lf 9298167911833444024360) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 14094426194) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 8117369124431514189862) (lf 1056863) (lf 1056863))) (node (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 9298023799943902789678) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 990910671653404760) (lf 16846266603) (lf 16846266603)) (node (lf 3178773) (lf 120959835799626) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 8707854103567829532742) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 7600815248872875294748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426915254355) (lf 1004392885984198664) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880243) (lf 9395699724) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 3408255) (lf 13892706443) (lf 13892706443)) (node (lf 1458340) (lf 7084324435803647606824) (lf 1458340) (lf 1458340)) (node (lf 14832853149) (lf 11006631972) (lf 14832853149) (lf 14832853149)) (node (lf 141303956283609) (lf 1062957271447273492) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111123) (lf 927848737165393964) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 8855256905078282829868) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 882798990016872490) (lf 2056383) (lf 2056383))) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 1941701) (lf 9297996782744185028662) (lf 1941701) (lf 1941701)) (node (lf 13429788191944845590572) (lf 9126969352) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260709) (lf 129757942218856) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 1062964968028782648) (lf 286739)) (node (lf 88859811084653856798556166) (lf 8855193839290336739344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1843407) (lf 7896134310629814681664) (lf 1843407) (lf 1843407)) (node (lf 7584211051) (lf 127552476479496) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 7084333436405832597532) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777753) (lf 122604942229516) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 7305793435686459179020) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 1080971122617221136) (lf 5570453523) (lf 5570453523)) (node (lf 1405158271937331240) (lf 8855256902879259574312) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 12987084341976450695200) (lf 122606687027238) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846250203) (lf 1062939679261130788) (lf 16846250203) (lf 16846250203))) (node (node (lf 120957017759884) (lf 927848737836482614) (lf 120957017759884) (lf 120957017759884)) (node (lf 963883583311200390) (lf 8265105209906579554348) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454227497) (lf 1004418178778546244) (lf 62129454227497) (lf 62129454227497)) (node (lf 17249050849) (lf 14764703800) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3506497) (lf 972888576092618812) (lf 872488965)) (node (lf 1384489) (lf 8264925050528321617936) (lf 1384489) (lf 1384489)) (node (lf 12470512451469747699730) (lf 9298167925027583557696) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16040714415) (lf 8117477194329896861704) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605194) (lf 3285391) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129753983254668) (lf 9150422815860589019164) (lf 129753983254668) (lf 129753983254668)) (node (lf 51133398278219) (lf 122606552645652) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798647) (lf 9003074034455920082956) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 8855364989270316662824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 1099000916034355242) (lf 1876131) (lf 1876131)) (node (lf 139105067180253) (lf 9003074047650059616292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 981891934036115520) (lf 1269911) (lf 1269911)) (node (lf 1477237857080344584) (lf 9297978763947629002798) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 9150666052579048063144) (lf 1004421477716131914) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326211) (lf 120959433146436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 882795696314450053) (lf 3162443) (lf 9002920942854914785348) (lf 882795696314450053)) (node (lf 128104447402121) (lf 8265069165716397735952) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832836805) (lf 8855446079352376918102) (lf 14832836805) (lf 14832836805)) (node (lf 1153054011731837160) (lf 8560027917512914272268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 8265123215508996046876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 115455096930324) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528306077785) (lf 14496235540) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 118757994446984) (lf 1008913530189774888) (lf 118757994446984) (lf 118757994446984)) (node (lf 516143) (lf 6715398563727063498796) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 15570108479) (lf 7315693637) (lf 7315693637)) (node (lf 974959) (lf 1044926379994873894) (lf 974959) (lf 974959))) (node (node (lf 1319069) (lf 1008923975214694486) (lf 1319069) (lf 1319069)) (node (lf 129207314800843) (lf 9298086850338686091310) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1062970465587028060) (lf 16040943787) (lf 16040943787)) (node (lf 3293461) (lf 118761349382226) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293831) (lf 3424599) (lf 8707809069770579001418) (lf 22541129293831)) (node (lf 129204361732267) (lf 8855193845887406506012) (lf 129204361732267) (lf 129204361732267)) (node (lf 65426781003799) (lf 909801897895477256) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 111060070252556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 891817740586237988) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410315284712) (lf 7231871364596804927524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 1008913530458210348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 7600896322462261133356) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122608700391480) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8707755008982864412714) (lf 1958111) (lf 1958111))) (node (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 1941645) (lf 9298023804341949300790) (lf 1941645) (lf 1941645)) (node (lf 132507057873069) (lf 7231862342004387381256) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211559) (lf 8117477217419641045042) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1062977062656868408) (lf 1204357)) (node (lf 127005338443943) (lf 6715389541134645952528) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174932113) (lf 9150512907644345892928) (lf 16174932113) (lf 16174932113)) (node (lf 7449960527) (lf 882780298319200264) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 8264925057125391384604) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120967257) (lf 1004413776973873164) (lf 8120967257) (lf 8120967257)) (node (lf 2040053) (lf 7969885229540465754124) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 774704900767768604) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232299) (lf 8855274917277769089064) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272225) (lf 990883183862710310) (lf 15101272225) (lf 15101272225)) (node (lf 2072701) (lf 7305793448880598712356) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 1080971125167358006) (lf 778273) (lf 778273)) (node (lf 5973270597) (lf 8265123224305089069100) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642281) (lf 1062957271447494724) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018049) (lf 13153894460) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1044953867785797692) (lf 1409392645)) (node (lf 31338833174537) (lf 7084369458605781860368) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 8043744299713359953998) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 9003001974662858768392) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049483) (lf 3457393) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 8043645193033766928412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 1564692) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 891802890870751252) (lf 16712130775) (lf 16712130775))) (node (node (lf 1761431) (lf 1135014318951071772) (lf 1761431) (lf 1761431)) (node (lf 35738222026781) (lf 9150548923247225389096) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1564732) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 107763280150566) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 1080969471201902627) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 8855274920576303972398) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621449384) (lf 1062972121162809418) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244301) (lf 111063962566726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 1044928033423917192) (lf 9150593946049359642640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098999269854691524) (lf 9150593986731289870426) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986896947) (lf 6567788564747913576460) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3219847) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 9150593952646429409308) (lf 12550824083) (lf 12550824083)) (node (lf 1567320846489067548) (lf 120952655151124) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 113643749955258445950943320) (lf 16375513108) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959660571) (lf 1116985077504344104) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 8264925065921484406828) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 15838576735) (lf 6778560549) (lf 6778560549)) (node (lf 2105595) (lf 11408998442) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 1117010368419266646) (lf 1319057) (lf 1319057)) (node (lf 1941707) (lf 9298140893534214635566) (lf 1941707) (lf 1941707)) (node (lf 9224444023324234301610) (lf 630578715964833800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522845) (lf 134154512400466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 8707908153360427843666) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 6715389547731715719196) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215052822) (lf 122604941901836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 127552744914956) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035172900632860393480) (lf 878287698908119056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 6715398561528040243240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1004413778584485924) (lf 794719) (lf 794719)) (node (lf 1153058410180968664) (lf 11006345252) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 51129237020685) (lf 1135014320024813612) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 9150422824656682041388) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 134155384815672) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 107764085456946) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274378863047984037892) (lf 7084252365015470014480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 8117315064743311228936) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522857) (lf 120952453562424) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1044942872669356092) (lf 1335431)) (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079569) (lf 9150548936441364922432) (lf 16175079569) (lf 16175079569)) (node (lf 16175194347) (lf 7969876220142187741192) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 6863008536317934354460) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930391) (lf 1004421473555382284) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007269) (lf 8707773006888699510796) (lf 2007269) (lf 2007269))) (node (node (lf 1243008891726479364) (lf 783712100156727324) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 7896071247040891846696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 12819185706) (lf 942181) (lf 942181)) (node (lf 68727329366109) (lf 9002893903664964468772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 927848738104918074) (lf 188431) (lf 188431)) (node (lf 5973270537) (lf 9150593961442522431532) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803303) (lf 1004413780866187334) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482761497348356702400) (lf 14496235580) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 1062977062656868412) (lf 4630683653)) (node (lf 57728185999397) (lf 9297996761853464100880) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 8265123242996786741326) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200706664) (lf 76969572204556) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 9298023790048298139676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 14965735444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 11408850964) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 878301994170105896) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 9150566937645734903848) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 13289119814) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703836) (lf 120957419880486) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627507527822) (lf 1116999922857476160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 8043645202929371578414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960523) (lf 1062964968028889170) (lf 7449960523) (lf 7449960523)) (node (lf 3375377) (lf 129755660517446) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 8560199086184591867974) (lf 13355786375)) (node (lf 32438747504683) (lf 6420223628153316507676) (lf 32438747504683) (lf 32438747504683)) (node (lf 134155184259268) (lf 9298240000213807661152) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846332147) (lf 8560036924712169029644) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890977949) (lf 134155384815636) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905775554793) (lf 127550328602644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 878297596391964716) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 7084369473998944649260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241445) (lf 16376389748) (lf 15638241445) (lf 15638241445)) (node (lf 2105535) (lf 120957688315946) (lf 2105535) (lf 2105535))) (node (node (lf 15101075617) (lf 1135026965952036954) (lf 15101075617) (lf 15101075617)) (node (lf 15906611403) (lf 9150666020136072118318) (lf 15906611403) (lf 15906611403)) (node (lf 68727060930605) (lf 630578718380752904) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490079) (lf 134154915053656) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520453) (lf 3490139) (lf 11342520453) (lf 11342520453)) (node (lf 6862972516324592599178) (lf 7895981168451274506268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804116164807) (lf 765688908842614796) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675407239156768868) (lf 990868890009927692) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1224996691971768328) (lf 878304191582781456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107989974220161190) (lf 8264925063722461151272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843423) (lf 990882084351082532) (lf 1843423) (lf 1843423)) (node (lf 8255332443) (lf 115459727441956) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 122609103093820) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 127555295051826) (lf 8658034801) (lf 8658034801))) (node (node (lf 11342749829) (lf 6420223621556246741008) (lf 11342749829) (lf 11342749829)) (node (lf 12322920488879339945998) (lf 8855301948771138011194) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091565) (lf 9127264264) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309867) (lf 1044942872669356088) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3522863) (lf 1062960569982206008) (lf 548869)) (node (lf 1368103) (lf 7895963147455695224848) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 9298167921729048674362) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 115457848393736) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1004400582834143244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549875) (lf 1044912086343712780) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 963877532305375248) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 7084369471799921393704) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695256) (lf 1062972118612672548) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980598971) (lf 134151425392676) (lf 16980598971) (lf 16980598971))) (node (node (lf 120957017759898) (lf 1116999921649516590) (lf 120957017759898) (lf 120957017759898)) (node (lf 118211393151111) (lf 8855364991469339918380) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1004411581708681284) (lf 15503777959) (lf 15503777959)) (node (lf 8657838145) (lf 13556596792) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3408193) (lf 990900775847247932) (lf 1597587)) (node (lf 8486285992611741450374) (lf 7084333429808762830864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026183699) (lf 9298140903429819285568) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943791) (lf 7969885227341442498568) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 3260781) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 7084387479601361141788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2040025) (lf 1099000914021089292) (lf 2040025) (lf 2040025)) (node (lf 8121147447) (lf 8117540246923703418892) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 9298023796645367906344) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 990885382885965866) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658288700) (lf 8560262117887677497380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 7047159817) (lf 6863008546213539004462) (lf 7047159817) (lf 7047159817)) (node (lf 136904835899561) (lf 1099000917913403462) (lf 136904835899561) (lf 136904835899561)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 8560181070686570725444) (lf 11074117765)) (node (lf 10920940896786378424328) (lf 8855301925681393827856) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14832787653) (lf 8265123247394833252438) (lf 14832787653) (lf 14832787653)) (node (lf 16175177961) (lf 7305649320498383061004) (lf 16175177961) (lf 16175177961))) (node (node (lf 11610988677) (lf 3375481) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 8043744272225569259548) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 122608834625556) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393785) (lf 13288128532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 118757994446984) (lf 927848736896958504) (lf 118757994446984) (lf 118757994446984)) (node (lf 532543) (lf 9150666016837537234984) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 14765514844) (lf 7047258181) (lf 7047258181)) (node (lf 1007735) (lf 882796790993584166) (lf 1007735) (lf 1007735))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 8043708253324154880046) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 1004423677678944344) (lf 15906726091) (lf 15906726091)) (node (lf 3195157) (lf 127556905664586) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 8707908146763358076998) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 7895963154052764991516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587159) (lf 1004393985495842824) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315731) (lf 9395732492) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 1999026) (lf 7600833269868454576168) (lf 1999026) (lf 1999026)) (node (lf 1843421) (lf 14966620196) (lf 1843421) (lf 1843421)) (node (lf 136905641238745) (lf 945866977925742612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 963877534184423468) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 9150404810258172526636) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1004418177570586674) (lf 16443547813) (lf 16443547813)) (node (lf 2023663) (lf 891806189405831210) (lf 2023663) (lf 2023663))) (node (node (lf 1351843) (lf 1117024662070427760) (lf 1351843) (lf 1351843)) (node (lf 1613965) (lf 8265006136212335362102) (lf 1613965) (lf 1613965)) (node (lf 13429788193594314358828) (lf 882780298318872584) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309861) (lf 134155988795496) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 1044953867785797688) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9150341744470226436112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974479) (lf 8043708263219759530048) (lf 1974479) (lf 1974479)) (node (lf 7584211047) (lf 129751499767816) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 7600842270470639566876) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510288983) (lf 882810539720867852) (lf 6510288983) (lf 6510288983)) (node (lf 16980582645) (lf 7969876222341210996748) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 9297978760649094119464) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 1004410480183771174) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846250171) (lf 891802890870947876) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 963877534855512118) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 8855401020266358947884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 1004421477313478724) (lf 8121032805) (lf 8121032805)) (node (lf 17249050817) (lf 15570108472) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 990902974870536252) (lf 1409359877)) (node (lf 31338833174565) (lf 8855220860888101011472) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 9150666030031676768320) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8855513644349823500462) (lf 8117513223126915891208) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997285959254020) (lf 3375473) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 91265840758804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 11006148628) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 1237139) (lf 1237139)) (node (lf 1126004372998013082) (lf 9150512894450206359592) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 12819251250) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 97867675353126) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269903) (lf 1008911876090232867) (lf 1269903) (lf 1269903)) (node (lf 1477237858288320520) (lf 7084387489496965791790) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1080992019110461608) (lf 990902975072010314) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3195211) (lf 8560262135479863541828) (lf 1105927)) (node (lf 128104447385737) (lf 9150512881256066826256) (lf 128104447385737) (lf 128104447385737)) (node (lf 16443482329) (lf 9298167937122211463254) (lf 16443482329) (lf 16443482329)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3506553) (lf 1140973579) (lf 1140973579)) (node (lf 12550856883) (lf 8855419025868775440412) (lf 12550856883) (lf 12550856883)) (node (lf 1567320846489067610) (lf 122609640030228) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 66528306077753) (lf 14764703764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14496825480) (lf 1080956277062393896) (lf 14496825480) (lf 14496825480)) (node (lf 1581247) (lf 6862972516317008347180) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 15570821224) (lf 7315693605) (lf 7315693605)) (node (lf 974943) (lf 8560172046994641551398) (lf 974943) (lf 974943))) (node (node (lf 10805813393) (lf 1008923977362178134) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 8265105211006091182126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1099000919389798492) (lf 16846250187) (lf 16846250187)) (node (lf 3326229) (lf 120960372670546) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1140924423) (lf 3473751) (lf 8117540281008563880010) (lf 1140924423)) (node (lf 102815948431499) (lf 9150341751067296202780) (lf 102815948431499) (lf 102815948431499)) (node (lf 103367511432038939215151174) (lf 990866691188293640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 115458116829196) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 107214597963811) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 8855211866882985787432) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072797) (lf 1004411579561197604) (lf 2072797) (lf 2072797)) (node (lf 1153058410315284696) (lf 93469494558756) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 1080971124496269356) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 7896044227642150830124) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 122608834625592) (lf 7047274567) (lf 7047274567)) (node (lf 1958079) (lf 8707908131370195288106) (lf 1958079) (lf 1958079))) (node (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 14832672909) (lf 9150512902146787754038) (lf 14832672909) (lf 14832672909)) (node (lf 16980484331) (lf 8117306057544056471560) (lf 16980484331) (lf 16980484331)) (node (lf 3227943) (lf 107756703416376) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 891820483057057852) (lf 1597573)) (node (lf 100616656707719) (lf 7084324422609508073488) (lf 100616656707719) (lf 100616656707719)) (node (lf 1974497) (lf 9298086860234290741312) (lf 1974497) (lf 1974497)) (node (lf 7449927759) (lf 891787497708158984) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723173) (lf 8855220867485170778140) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101272279) (lf 945832893065191436) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 8560181039900245147660) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 774708756574732316) (lf 14161436819) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 9150422822457658785832) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9445746397716005191840) (lf 1062940778773078054) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727732084845) (lf 7969876235535350530084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 1116999922186387510) (lf 221207) (lf 221207)) (node (lf 7047012421) (lf 8855419034664868462636) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 1062972120760156228) (lf 7584161833) (lf 7584161833)) (node (lf 17248952545) (lf 13288128572) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1098997064119550012) (lf 2483134469)) (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 8265105228598277226574) (lf 16309248211) (lf 16309248211)) (node (lf 1657386792662171752) (lf 8707908112678497615880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537246859) (lf 3482023) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 8265006121918684200988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139091) (lf 778260) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130743) (lf 1044925280483049492) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 774711497837576227) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 9298122875837170237480) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 13154902084) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 108862791794726) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1564823) (lf 1080971125838446656) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694914) (lf 9150422825756193669166) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 1099000918181838922) (lf 1925227) (lf 1925227)) (node (lf 3260685) (lf 118760544075846) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9003056050843736145988) (lf 9597689991)) (node (lf 127554691580040) (lf 9150666003643397701648) (lf 127554691580040) (lf 127554691580040)) (node (lf 120960776290500) (lf 9298167939321234718810) (lf 120960776290500) (lf 120960776290500)) (node (lf 7718199347) (lf 747674507715854348) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 3375485) (lf 5301723147) (lf 5301723147)) (node (lf 16308986035) (lf 9298167905236374257692) (lf 16308986035) (lf 16308986035)) (node (lf 15101305051) (lf 127550328922132) (lf 15101305051) (lf 15101305051)) (node (lf 113643749955258445950943288) (lf 97860561813524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 1116985074618228776) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 9150368781461153497132) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 15839518828) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 107763548586026) (lf 2105591) (lf 2105591))) (node (node (lf 1581217) (lf 1135024766928781398) (lf 1581217) (lf 1581217)) (node (lf 1663117) (lf 8855446057362144362542) (lf 1663117) (lf 1663117)) (node (lf 1941613) (lf 6051162634893771505672) (lf 1941613) (lf 1941613)) (node (lf 3359007) (lf 120960775323736) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3391835) (lf 8560280160873489334360) (lf 9731907719)) (node (lf 129205167055019) (lf 6862963500321660567580) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748167) (lf 860277698176778252) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407239156768882) (lf 129751768203276) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1224988445433233416) (lf 878296495001272336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 7084333443002902364200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 945860936114782244) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 107763145932836) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 878301994572759086) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 9297996777246626889772) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 107764957872188) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 108863597101106) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348921001831055364) (lf 8264843985735028801552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 7600923351756606799930) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177957) (lf 8707610875103090622472) (lf 16175177957) (lf 16175177957)) (node (lf 3162411) (lf 127550328635448) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1098986069003108412) (lf 1597575)) (node (lf 127005338427527) (lf 8855211853688846254096) (lf 127005338427527) (lf 127005338427527)) (node (lf 131956429406352) (lf 9298122889031309770816) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194343) (lf 8117450172732132589576) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 7084369465202851627036) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101272279) (lf 990868890211549196) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 9002920912068589207564) (lf 2023543) (lf 2023543))) (node (node (lf 151734483853330) (lf 783712101566103580) (lf 151734483853330) (lf 151734483853330)) (node (lf 94905178124557991190806554) (lf 8043645199630836695080) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827459) (lf 11409285162) (lf 827459) (lf 827459)) (node (lf 68727329366077) (lf 7969885242734605287460) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778255) (lf 963877535123947578) (lf 778255) (lf 778255)) (node (lf 7047012361) (lf 9298167914032467279916) (lf 7047012361) (lf 7047012361)) (node (lf 132506789404841) (lf 1004418178912763974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162371) (lf 14764703804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 1099005860212703292) (lf 4630814725)) (node (lf 57727112224777) (lf 7600923328666862616592) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 8855419053356566134862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 882782497342128140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 3178869) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260774) (lf 7896134290838605381660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 6375833620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 11945787412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 878304193193394216) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 9298140890235679752232) (lf 35738221912093) (lf 35738221912093)) (node (lf 1597603) (lf 14966898758) (lf 1597603) (lf 1597603)) (node (lf 1153060609204256988) (lf 127554489745446) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 8265006131814288850990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 1062972121699680338) (lf 8255266891) (lf 8255266891)) (node (lf 3457297) (lf 134153707094086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 8117540278809540624454) (lf 11208351879)) (node (lf 25841543503883) (lf 6715371533333206204444) (lf 25841543503883) (lf 25841543503883)) (node (lf 134155184308420) (lf 9298276029010826690656) (lf 134155184308420) (lf 134155184308420)) (node (lf 16443662547) (lf 9002758782482003574796) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 3539325) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 6420241649148895789096) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810651) (lf 860280998322323492) (lf 1810651) (lf 1810651)) (node (lf 136905775554777) (lf 108856349261844) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550643867) (lf 878301994438541356) (lf 12550643867) (lf 12550643867)) (node (lf 12953567392) (lf 7600878308063751618604) (lf 12953567392) (lf 12953567392)) (node (lf 16443613413) (lf 122607492333618) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 127554758180906) (lf 2056439) (lf 2056439))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 14832722061) (lf 9298239972726016966702) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314408036) (lf 8117197971152999383048) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 127558113624156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11342585993) (lf 3178845) (lf 11342585993) (lf 11342585993)) (node (lf 8633913991695816810658) (lf 8043555121041219354652) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211661586583) (lf 1004396184787566604) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 1044912086343680012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 864770297587589136) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220161174) (lf 8855220874082240544808) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827035) (lf 1004423674189283364) (lf 1827035) (lf 1827035)) (node (lf 8255135803) (lf 118758262374436) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 5839118407) (lf 8855301941074556616748) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 122609640030268) (lf 16040911047) (lf 16040911047)) (node (lf 8658034785) (lf 129754318340146) (lf 8658034785) (lf 8658034785))) (node (node (lf 15369314469) (lf 6715371526736136437776) (lf 15369314469) (lf 15369314469)) (node (lf 12322920488879339913230) (lf 9150449853951027707962) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177901) (lf 9127297032) (lf 16175177901) (lf 16175177901)) (node (lf 3326251) (lf 972886377069330488) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 990907372917112888) (lf 155655)) (node (lf 30239724216359) (lf 8043537100045640073232) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165199) (lf 9298239979323086733370) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167084) (lf 118756383326216) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 6715398554930970476572) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061472918) (lf 122604942196748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007283) (lf 1062926485121630220) (lf 2007283) (lf 2007283))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 7896026211044618059816) (lf 66524279136297) (lf 66524279136297)) (node (lf 12986944728738600517664) (lf 12819152934) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846315739) (lf 882795691481956388) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084556) (lf 1135014320159031342) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173319) (lf 9150512896649229615148) (lf 127007486173319) (lf 127007486173319)) (node (lf 9076870068535266164902) (lf 909834883244310596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 14093533240) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 1044943972181000252) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 7600842263873569800208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668972421186) (lf 8855446067257749012544) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040911055) (lf 8117459179931387346952) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129753983303820) (lf 8264979100320919928860) (lf 129753983303820) (lf 129753983303820)) (node (lf 16711950553) (lf 105014366601236) (lf 16711950553) (lf 16711950553)) (node (lf 7986896983) (lf 8560262104693537964044) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 3691175955) (lf 3691175955)) (node (lf 855786745484361882) (lf 7896134297435675148328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 1062942977796333610) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672121417788) (lf 8560280132286187012132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 927848738507571264) (lf 1564833) (lf 1564833)) (node (lf 1477237858288320580) (lf 7600878309163263246382) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 136905372803241) (lf 945866978798223434) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293443) (lf 111063828348996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 9002902928456405270596) (lf 13221601413)) (node (lf 92919941079177) (lf 9150449830861283524624) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482323) (lf 9150566962934502342742) (lf 16443482323) (lf 16443482323)) (node (lf 17248952557) (lf 7453223273088327909388) (lf 17248952557) (lf 17248952557))) (node (node (lf 11611119757) (lf 3424633) (lf 11611119757) (lf 11611119757)) (node (lf 11289668611578869858322) (lf 8265105201110486532124) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555816989) (lf 111057050353684) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295481) (lf 13556596756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14496825494) (lf 963877533915988008) (lf 14496825494) (lf 14496825494)) (node (lf 516155) (lf 9298239969427482083368) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 14764728412) (lf 7047258149) (lf 7047258149)) (node (lf 1007727) (lf 990883183661088806) (lf 1007727) (lf 1007727))) (node (node (lf 6509830161) (lf 1117005970372755534) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 8855364992568851546158) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 1062968266563772504) (lf 15906726059) (lf 15906726059)) (node (lf 3227925) (lf 129755928952906) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 9003074066341757288518) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 8043537106642709839900) (lf 102816082665643) (lf 102816082665643)) (node (lf 65426781003847) (lf 12818907144) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315699) (lf 107761535320076) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 3473791) (lf 13892706439) (lf 13892706439)) (node (lf 16376021156) (lf 7895981175048344272936) (lf 16376021156) (lf 16376021156)) (node (lf 16980386013) (lf 882810541331480612) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185305) (lf 990902974870536212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698111115) (lf 981891932693938220) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 9297978762848117375020) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1062972119552196658) (lf 15369543845) (lf 15369543845)) (node (lf 2023647) (lf 1044928579018129450) (lf 2023647) (lf 2023647))) (node (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 1941725) (lf 8855301946572114755638) (lf 1941725) (lf 1941725)) (node (lf 139104396091627) (lf 990866690986377224) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 134156257230956) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1062968266563715128) (lf 1106053)) (node (lf 100617059377319) (lf 9297915697060171284496) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695889) (lf 8265069192104676802624) (lf 1695889) (lf 1695889)) (node (lf 7584211023) (lf 134149546344456) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 7895990175650529263644) (lf 59927477723179) (lf 59927477723179)) (node (lf 66526963769431) (lf 882782499154460684) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 8560172032700990390284) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 7084387486198430908456) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305049) (lf 1004411579695415334) (lf 15101305049) (lf 15101305049)) (node (lf 16846119099) (lf 972867685371576356) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 981891933365026870) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 9150548925446248644652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258153) (lf 990899676537126980) (lf 7047258153) (lf 7047258153)) (node (lf 17249018097) (lf 15838576696) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1044946171204288572) (lf 2483101701)) (node (lf 22542605918217) (lf 9150368766067990708240) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 9298239982621621616704) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605188) (lf 3408241) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 7600923335263932383260) (lf 25841409253391) (lf 25841409253391)) (node (lf 104575551798932480008470554) (lf 122606686879764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130803) (lf 90163980304404) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237127) (lf 1080971123422527516) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 8265105207707556298792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1564728) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 11140530214) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564827) (lf 1008911876090257472) (lf 1564827) (lf 1564827)) (node (lf 1477237858288304136) (lf 7600896323561772761134) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1117020816129425576) (lf 1044946171204460618) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 8560280149878373056580) (lf 2617319431)) (node (lf 92919873962120) (lf 8265105194513416765456) (lf 92919873962120) (lf 92919873962120)) (node (lf 16443449541) (lf 9298276023513268551766) (lf 16443449541) (lf 16443449541)) (node (lf 7852679251) (lf 6272640659568023879692) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 3539321) (lf 1140973575) (lf 1140973575)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 1567305453124927516) (lf 118753631862804) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 66528305946681) (lf 15570108436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 7084333445201925619756) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 15571083368) (lf 7852564549) (lf 7852564549)) (node (lf 909407) (lf 8707908129171172032550) (lf 909407) (lf 909407))) (node (node (lf 12953329821) (lf 1080981571400237142) (lf 12953329821) (lf 12953329821)) (node (lf 1663173) (lf 8855401021365870575662) (lf 1663173) (lf 1663173)) (node (lf 16846250155) (lf 1062977062656868447) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 127557442535506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1140924421) (lf 3490135) (lf 8707854105766852788298) (lf 1140924421)) (node (lf 129205167038635) (lf 9297915703657241051164) (lf 129205167038635) (lf 129205167038635)) (node (lf 103366625961301253300994070) (lf 1062924286098661384) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867123) (lf 118756651761676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9346855575561) (lf 107215269134371) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 9150359772062875484200) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810589) (lf 909832139095752740) (lf 1810589) (lf 1810589)) (node (lf 1121531563521933528) (lf 97867541135396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 1116987276527599660) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 8264979109117012951084) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 122609640030264) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 11945836594) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773096719422698307588) (lf 6420169578360718196752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906414733) (lf 9150548930943806783542) (lf 15906414733) (lf 15906414733)) (node (lf 139104127639725) (lf 91268592222216) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326247) (lf 108856349261880) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 972885277557686332) (lf 1138823)) (node (lf 127005875314855) (lf 7895981161854204739600) (lf 127005875314855) (lf 127005875314855)) (node (lf 1843345) (lf 8265105220901695832128) (lf 1843345) (lf 1843345)) (node (lf 7449927727) (lf 1044909887320457224) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 9150368772665060474908) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711885015) (lf 945832893937762316) (lf 16711885015) (lf 16711885015)) (node (lf 16980549861) (lf 7748542315054057996300) (lf 16980549861) (lf 16980549861))) (node (node (lf 945853788618670227) (lf 774704902311346204) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665770) (lf 9297996775047603634216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843877) (lf 1062972118746890278) (lf 843877) (lf 843877)) (node (lf 68727732019293) (lf 8560172045895129923620) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221199) (lf 1135014320695902262) (lf 221199) (lf 221199)) (node (lf 4765294601) (lf 9298140892434703007788) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 1098986074036666436) (lf 8121032745) (lf 8121032745)) (node (lf 17248952513) (lf 13556596796) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 1044956066809086012) (lf 4630618117)) (node (lf 57727112241161) (lf 9297978747454954586128) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 8855401038958056620110) (lf 14698569875) (lf 14698569875)) (node (lf 1657395039200723052) (lf 738667307118788620) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11610988683) (lf 3506545) (lf 11610988683) (lf 11610988683)) (node (lf 96218744414351) (lf 8855301932278463594524) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 1826836) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 11140382740) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 774711499381112872) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 8265123222106065813544) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 13154115652) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975708) (lf 111061815083046) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826967) (lf 1116998268757737507) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 9297996778346138517550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 1004421478253002834) (lf 7315742795) (lf 7315742795)) (node (lf 3293453) (lf 120959567364166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 9003074065242245660740) (lf 10134560903)) (node (lf 127554691563656) (lf 9298275985030361579536) (lf 127554691563656) (lf 127554691563656)) (node (lf 134155184308434) (lf 9298239996915272777818) (lf 134155184308434) (lf 134155184308434)) (node (lf 111830139851395719213236274) (lf 7748380185467472363532) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5301723143) (lf 3391869) (lf 5301723143) (lf 5301723143)) (node (lf 16308920467) (lf 9150666010240467468316) (lf 16308920467) (lf 16308920467)) (node (lf 15101305051) (lf 129749620613140) (lf 15101305051) (lf 15101305051)) (node (lf 113643749955258445950812216) (lf 4026990612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 1116999921246863400) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 9297942734051098345516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 16376127604) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 108863060230186) (lf 2105583) (lf 2105583))) (node (node (lf 1843361) (lf 1008926176385433690) (lf 1843361) (lf 1843361)) (node (lf 15906463941) (lf 9150593962542034059310) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930667) (lf 6124949611188743929864) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440927) (lf 127557845188696) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11342520455) (lf 3440987) (lf 8707908156658962727000) (lf 11342520455)) (node (lf 129204361715851) (lf 7084324429206577840156) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804250415303) (lf 1004392886252634124) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675405039932162148) (lf 134149814779916) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1224996691971784716) (lf 878297594512916496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 7600842277067709333544) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 945846088077295652) (lf 778327) (lf 778327)) (node (lf 8389615707) (lf 108862657576996) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 878304193596047406) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 7600923344060025405484) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 122608700391484) (lf 16577798375) (lf 16577798375)) (node (lf 8658067553) (lf 118759201898546) (lf 8658067553) (lf 8658067553))) (node (node (lf 10773348923200854310916) (lf 9297861653864642740240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435743043599) (lf 7896071256936496496698) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 93467615510536) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244331) (lf 134148203708472) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 909835981346619452) (lf 1204363)) (node (lf 127005875298439) (lf 9150359758868735950864) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 8560172030501967134728) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7896026204447548293148) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711885015) (lf 1044912086343999500) (lf 16711885015) (lf 16711885015)) (node (lf 8121147507) (lf 8117513225325939146764) (lf 8121147507) (lf 8121147507))) (node (node (lf 151734014066692) (lf 878297595318222876) (lf 151734014066692) (lf 151734014066692)) (node (lf 102816351084699) (lf 8265006128515753967656) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 882810541734133802) (lf 942187) (lf 942187)) (node (lf 68727329235005) (lf 8560181053094384680996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 1008913531397734458) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047159877) (lf 9150666019036560490540) (lf 7047159877) (lf 7047159877)) (node (lf 136904835915945) (lf 990900776048754758) (lf 136904835915945) (lf 136904835915945)) (node (lf 3187075) (lf 15570108476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 7453376426261984362564) (lf 9463472261)) (node (lf 57728185999369) (lf 7896071233846752313360) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832836819) (lf 9298140911126400680014) (lf 14832836819) (lf 14832836819)) (node (lf 16175194349) (lf 1062926485121302540) (lf 16175194349) (lf 16175194349))) (node (node (lf 11611021453) (lf 3277173) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664260750) (lf 8043708243428550230044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 107764957872148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 458772) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563860617) (lf 864783491727163427) (lf 14563860617) (lf 14563860617)) (node (lf 68723839311917) (lf 8855446054063609479208) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 13557555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056891) (lf 129753513033766) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 963883583041880142) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 8855301942174068244526) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3490065) (lf 115462277578826) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 8560262136579375169606) (lf 13355835527)) (node (lf 58827026571307) (lf 6862945485923151052828) (lf 58827026571307) (lf 58827026571307)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 93467883945996) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 3359103) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 6715389554328785485864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 1004396186398179364) (lf 14832853149) (lf 14832853149)) (node (lf 136905775456473) (lf 909834881834975252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 878304193461829676) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922720) (lf 7896026213243641315372) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906676933) (lf 122607492366386) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 129753781469226) (lf 2056431) (lf 2056431))) (node (node (lf 319523) (lf 1117015863829921888) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 9298276001523035996206) (lf 15906463885) (lf 15906463885)) (node (lf 13429734148749317144620) (lf 8559919828922833928200) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178789) (lf 129757136912476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 756683911430455428) (lf 3244381) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116066455) (lf 12818939916) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114419) (lf 1062926485121597452) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940489) (lf 864770297789153296) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 9150368779262130241576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 1044940127917113380) (lf 1827031) (lf 1827031)) (node (lf 16980599027) (lf 120957285662756) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682637) (lf 1080959575597105187) (lf 121506840682637) (lf 121506840682637)) (node (lf 6912860231) (lf 9150449846254446313516) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 120952655151164) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 491576) (lf 8658034753) (lf 8658034753))) (node (node (lf 11611185285) (lf 6862945479326081286160) (lf 11611185285) (lf 11611185285)) (node (lf 13893198023) (lf 9298023806540972556346) (lf 13893198023) (lf 13893198023)) (node (lf 16980484325) (lf 107761266884616) (lf 16980484325) (lf 16980484325)) (node (lf 3359023) (lf 990900775847247928) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p32699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd44180432f869e0cba194c34f06510c9e1a78326844f079c113422383ce088a114c1e704510a060f48280887b0dcc21e422183ce08821c7c36f071d122627f8488890f13fc243448589fe121217cc35105f10bf61a882fca1130d3c84442df83d60b7a141c1e905050e461b78390871b0dbc1c6438986de0e221c5c36f0715120627f8480890713fc241435d869a0d7228ac4fb0a29130627e84c0897b13f425e44bb89fa12ea25fc4fd097d45661b7918ea2af15848ac513983d244e229ec53d22ad430627f90c0a19b0d44866519d91b2235c39242bf8442089c2bf82be8f9722143e5811e8fe323243f8486f912221ba409c8c91025466e310864aa33305740c05197907223028cac1cf06c1464e88e88c0a323179c2f9853ea31f01942c28390a31b03940708026a31700542948202a31314c400e8224a30f0d4435a813105f9461627987850a11460e7668f9d02e239c28c0c35301ba42c28bfc15302f145f60b380db037545ee0e1889302f21f4e41787d2a2bf07248af517983a6050a8bbc70506511436279850ca2eb15ec2d751738c3a186c29f517186a204c417c516f8da645b644588c79192231a8b5c57b0b55422e2b3908aa2d31d543ae8732a2cf0dcc1b68458a2bb45744985165a2822ae455583311505458e0ad80b3030145863c485fb0e69457e27987850a1243bc843515d93760ccc4d1515b86e2174429f5141a2822dfc1998b72a2b3011414f82029cb33ae472c81711e91455e298801d044d0cae1a7832aa2ab06840d581428ffb16e4042852104c6227441087fca2a706a40db8142a2a3450c8a7c1cb035606128a6d145228d452e16f802704e645260b2832ca28f016411351458b0615fc3b742c983c60b228a1c1cb0285450619b833d17f944fe14c8e40a27b1c14195418b8f12062a854c13105fd1ffe1b7857907191eb60f3857b04450d7e1a681d506bd194e85487fe8ae3034415a42f18ae2194c1788521041a1eb444e41cd839a13c40c3432d869e0cb289dc34f0e0a0cb20c3c15d030d44e62e8809b05010b061a982c0a26f0d340e7835ca26b397c732828f1ce944ce15e86298c52189429f504d83c202141325041a26641341ce9040a24b0a44892513387460e5c82f51318eba1d4c378512f8eea1c92896c133090944ae01b9126a25307840448264a24f152c1bb51258a9616e41b281e1010a00dc13287f506ed20e64428838a24706840d5814aa243041c01c90c3223f42e408f511d910a1f2a873c36502e6431c873911b90761f3641087cca117012410147f78a5a14bc38847ed8b0a422a3dec78d0e71049e0e3878109e618441a580d1061a221c44688e1116a1f543ff88df0f7a22cc88b82b501ee03e431b863904b215bc0278085005616e42a082650ff61fdc44288c30f4e225c3f6800d0a42083409386a9033e1d440a786f5065944663cc81db06c1445e308834b01a20aca88ac78d06c10d663bb834503920cfc1ac51138c22176c31b51118ef20d5a887c4f30f02142a851c549214544362a685b903c202148678263214a1f7a885d0f70f0e1dba403c8d1100d3c6e78d85510a9a415a78dcf190a923c6a0a6cef5045e3cca0a4c14903460532884c11508790bce1a482f2a20f156c10150eb868a43aa882c55b22070a6c880c045040543fe41190fd91c21ffa87dc8890f9f23643e750f98266052a87bc7010dfe14fa101c1e5040508960f38224a117079c84550f582aa12ca879c6110c7143c627981c921d6142c877c82b111f224444750ed86920c0c875c1c906b543a61a7870d0317186c3b74189831206840c550dd8a4243742f150e7820a0482469c54703e91ebe46987aea1cb03fc03f46f38e0a1dba377c6f30eaa1bba871c7890e65438645187e0a1bf1c6c2f150dd9142234444a50db8e3619e2867c1dd006a433a86cc5b70bbd435e0ea8146a1ab072c0a350d38bc6434641a88a39186228a865c71d0cf11fd686587f48f4b1e9445f8678a19f0a5c0fb50cd8d7e04f417e484b9096432e4688830a193212c46887dea18f153c01d8376a18b041c09050c38aa207da860c6bf027a121285fc1c3033e14243ea88e1110d42f61b5864f020e10b285dc12121731f8c3e4c8ab0f9142de42588d10f6142d636d86e10edd42ce0d281a305821d9417f50b18c420b022f2c08f0191178636f86e70edd14662f285190bc142be2db85e2a15b201c46888bca1430d4c15f473d8a0218ac204473b8e761d4c39e4005800a000485047ef8262050a3d6c7ad0fdd426e84d87f4a1571d4431c88df2153238445650a7917a20f6468884a8f3f1e7c41e50a591a21fd2851c71d0bc5227e09981ba90c71e9443147a18f42227a406c7a5101920fe3d0883ea14316dc1dc509f8bc64276425909b91a22282429c7750c711fae46987ea85770d4c15d47a98f52214a3f4c8d10fd1426646187f6a12f03ec84ac88d212722d43de413b826e04ec0135091827204d4013508f825e04b40134361869a0d82846c0d101f1422e0328226a113073c1b05087868a0d62842ce5f052e3d7a841ce411e060a447765081852e39da71bc5430d9a19ca712c1a5035a061a6eac39507460e7c71241f383ba07ca6e9cdd51ba600ac0178e369ba737546f080351ba5375601680330072375283fc299051e397a83ec28f052a3bb283dc1c906ad) (ReplayFast.packedGroup 6 0x496630880d1110e223487e90931166445c92c80f6a4d71d543ae8738a4d31ee445452678e0a1ce2932c6b70edd498e384832b24c3198c3b7525f839e49763cb8360a4b718641594187839e061a92cc2910c6d495e415888f0a1948ee0ae923aa4ab1ea43ed5253806e02b2928c70d0659493e21784bd0eba1212926c70309b21ce2925c0d10c2244ca924c3410ef2421a923c1bf248605e619d8178a48b034407b52038c56480a921c4cb0eee142a920c78d06bd48fe13387530eae0cb40d69202a47b22344599093110e43f4068861121e615c411b80f8a477099c91cd2030ebe0cb291bc6f9063548d62e3827c913f13fc44f5233908a2232918c86b08e548be24e90f8a45b057c8f7522ba39218da914c0c30305469e3c091a7231d488e0529222a44f0aec16086250501489684a850ca447034412d80f7222e488687e87baa43f06cc0a1521d83ae145290dc26b0ba5486684882fea42f03641fe52158e1e1302909c1c3014a463c8ec888d032e424c07b45f78bee14fa908c48d241f0df430bc6ad025611ca0bcc6f902a60d1c2658777038613cc443888910361f3c45f831b063205e40bd87270e4a439404285b90ca204142ef88a1214a201c44a826305921aac30b8898a41b01f4905c1d30201482609882fc87f7183c1fd520781a60ff41ce8638865f1c240b082dd065d481606e920384ce428246ec169097d1f4e3e988dca403055c25942d985b20be28d4c1a5235147fe02c8224a3fb0efc25d51fba34e142a8fcc57b044947de8f19086a3eb01c407c51f382aa13248f8c6f7096547be1df84bea3db153414b90cf23d743842f151d9838647628e2c1cb030542ce37c90b30c22096c45690fd1036471415951e9877e18ee0b4870f097d18d631d87410c69479e0e091e58f06421a8f1c7bf1055478606e90a0a3bf1e1484351dd8bfe1a5439951db82e63b3a8ecd18f23af43ec0bd51d5911e200a8e9c0dd237147463c2908721de142a1fdc0d307f5473e2ab85aea39b22cc31c51cb8c1e0df41fe48b9905a22e28e4d1bf0a19471e1be83aca38b065c18d514da29a01fa8e1c60f0c71470628591bf911e22da8ded12701f146ee42b87baa373188485051b78c5642828dac1d72367128c28a51b181f2449c31c51af8ab645d28d6c863106d46ae37b84b0a35306cc0a551a78e4e469645f8888a347463c8d0d09501f145f611b8f00a24b3e3c7a88f81224a398a8a6c05500ae06ea8a5c7a70fb5425e84b918ea27f067c44e513381ee18dc893c7c11171448605a8026a227034c07c51119dea153c782510d8eee132c28450f58c420af2878c81f112543b612c831aa1cf38342a58dfea1cb1c942a48726824f0d3c09350df83d6452a3fec1e10ff942fe27990be857f079c15f50a986a242a2178c1df05e1436e1a99132a187079c8a650b38eea444a83dc54921b523ae2a490de91d30d1487848e789fa45f20c5c7010315239614a913e8ae30d2c2b848e3868a4442470c1dd224123661b2912691af0a5c88648d38076439a468c4f521e923260d390b2918700e486148b583ba234a448c78521d9221601f90e4858f078c16341ef83ba07ba1adc34506b50ace1a582b284cb0784132426383c2098a1dec369077921ee0e2908c8a1713cc28542f586920bd2106c1df041908260ef82088417077c10542b586960ad2158c34b05610ee61b483b8862f0d1c18b41f583ba07d20f8c1dd03e107de0ee81f68597078c165482f868a41ea1abc34506ad0dde1b2837688570dac215438186ce0e02213c36b084d10a61b58428895f13d425744b389ea12ca1fdc4f907f512b627a84ac8faf20bc3eb482d905e20b240fc82f103d205e4178816900b20bc40247f3905e1fca3e0c82f0f81067e448819e8fa322443e8485d91222172423c89110f51efe44887be90432244423400d904200323f3c8210fcd1ee641087b89023208440847a7910a1e9a3dbc8850f6d21964428864916722d4459485b916a216a422c8b5108921ae464886a90872324421465791b2195a45fc8d911ad21d646c8874903b236440e489991c222623d5c8e10f5521ce470887290d32384434485791c2215a40dc8e1103522ae45588be910322ac44048199156206243fc8c310fd213e461884e8f67230c3d9489591a222523cec8d10f39217e468885e8ea3239c3a848df91d61d4245dc8e30ea122764748750913723943a8489991be1d4232bc8bb0cad148644c8520912f225c2904895912a14823eec89d0a411f6e44d8520833f1f6c0cf47d98fb2067a3ebc7dd033d1f563eb819e8f571f540cf400d8f5600323d3c7a700191e8e3d1800c8f3b1e74006519f87fe0f3218ec34706390c561a3831486330d1c18c431b868e0c6a258c4f5096111b627b846c88e313dc238446f89ee11ba239c4f708e50fe627c83f887fb13e41fe43b786d20eda1ddc36907750ed61b483b4885b0dac216450989e61422282c4f30a09141e2798506a30b07248c25177869e45da8a3c1e7228d44b627f912ca2b707a48ad513d869e44f20e6c0bd0399463e0e3910ea1d71e1487551298b7e44a2884c6692211431e1b290c6a19f153486750b186a642c215ec35305790b0e1a982c288131404204427b83d209ea13fc1e904fd09f60f4827c897313f425c43cd86e20f3217dc35105f50bfe1a882fe8603)) (q (ReplayFast.packedGroup 6 0xec3278107266e09343758d4d0d9a450433b919302410f7e1ef854f1a690f7e646933b069e0d4465f8d570cbe0b7c170810319ea329c01d85450a96146c28e8c7903be0d3c1a8865f05be00641708cff18ea34049ae8cdd023e1f0c42f842b08be0f7c67780890f3a014c9938cea997f339c1708d96991b31e49ba85530aa215346468d9126ba35a46ba8cbf1a3e08b401c8dbf050e447c987536f807a4dba9bec37721a2177a9bacd2f1a6a31e401e93749b7f040c6df537b86762f829bcc839218d4dde9b081f2a6c715549b150cb8c9e432a9bac22d26df4d840fa536b8d9a19da9b0d3430fc94d761a783530b8e4d7a9aac29703e523ae2dc88eaa6a3021c25583baa59b07c4683d0e10bbd31e69aa83e518f24dac9b08d07045608f49b74c79a6d631e49ba93610a8e07cc3ef87e50fc220f43db88a326a231e49aa937526c24dac2a38c7f079e0f8469f8d45215e16dc96653519aa20f8c9aa4c79a6aa0dd49b08d0726a24d7463c53519a0e0a149a893610512346a9b7d31b18cd4d5669a936b1a0e4d5469dc3951a7531e6683828526a24d8463c828b26dd4d761f783d926ba4dba9bad361006a00f463f83e51a694dce082811ea6e3021c1dc536ba6d635329b0d36b19c23534683936126aa34ec1ce8c66a6df341c14293511a6a354468d83ef051231fa9b6c107023d4dae1a88d0706a61eb41259336a6d314d414153678dca16a26dfc107069e0d4499d82df0cbe36fa9b2c2ab0542171c14153638c8a16a29a8c34f06a20d4c13e935104f54cd614e9334a6c3091c98d535f811e0a0a9aec763069e1db41a88353050a4d7429685d30452005c13d535d869e0d4c142828b04fa346a9adc5d101360a0a9acd32120f522d608288b4a6af1d8c0d78441089612f29aac35106a64d4e2c2806504514d46296801704514d3e2a681f721c242ba966c087259a02b29a6c087267d4d2e23a934980b60e3a9a3c0890b7e0eea9a2c08701594d0e41c8376a683447c0fb533f8fca1edc056533d8072047a99dc34f06a24ce608a866905bd201640288dea66f06d40d38142a6570d3c1a9932aa66b0d3c1a99234901f194408293350f970b243e5880ea66b0c1c999c11f232619da998d26901594cbe04280aca65b1ecc3f0532b811e09ea45ac11f217222d2994c039023e42e40fa53278af20e3a992c655021610aa991c1f70cee4c8645587e2a63f194433b531da12a4bc298dc35106a64c6602c8220a62f184431b4347868e1be444c531583d2079c15e49c19336270437e815706394c4e3cb835ea6231e3c2d3864aa4c3199c93047278df21c9a16bc2d7022e19741734269804e4634134530f807207ba986c1d7026614543aa8486a6171a8c24886d2a6131e743e1811e90db1d543b2864a90b7034c436886910b6221c1fe874125e14c1e0ea835ca60b05a438784bca6071e1c34586eca34b1ddc8d253018f221bb297fc07900ea009a8f1d1e306b54bf60a986f906314bee274878b0c0a1ce297cc6bd06014bde3bb84c50a154bd63c884e50a294bce3c292f0a4f3071c93c52f1838e1432977c4cb02f54bb67dc83971f591d464598750a5d708e478052e7a5ce3e3a974c79306c14b9e781823b1fc54b966fd8f8d047a3bc2971d091004e0b3c17e52e1a11e050a8ebc1c302aa131c8eb8508a5bf39cc14b8f00a047398c14b8ef0972f408c80b8395206507660ec835c94fb29f45cb84c7150929f626284cb14f9470e2c88b48989f164c8e14c478926123462384c5189d4b7677e8fd9052e39ba96dc13d09114b6637b91faa1033c148408fe6a5af1a8c36b52d58226043c0dd52d38b2a0eb2968c1d924b94b3e70683971f754b3626483baa5970d3c0ae81baa593057419652c79de639941448f52a58b207441252c38b8e09fa87fd0ff0565477e0e491dea4031bf490052c183f20aaa2d9c1c5222e1e0c87e882306b516c62d885230b654afe06981bf257b490c95dd09501ed48fe3c081c7247d0866072821905811f663ec80f6a57300fc06452b7885e1212951c62b25454ad637b8726a56748f409352b190b62232957c13d090d4ab60998486a34b14248d28724a557034c0688bc8a55310f422d51fb8eee47ea953d18d05814a961b9837109754a8e07482c09003096c88b880106354a860ae8184a24313bc0d5812f025a47149149120a53f0f1c94ec167097d4a6e0a4807b24e3423c0a352318c1e1eec3df8857116e49c242cd23110b14a660b181baa52f46ec07c52958932121a946c3610eaa1d5c94647d38fa605ea949c4dd23d1200640e8800a523135c8d9426984d24282947c34710361eac18c8125058a0bf2945c20f057a0aec3b2928aa51b083c160928b83660bfa3fdd11d0ff54a262c28065071d46de07491b6a50f1ee441d48338a0610723d3c265009e1e9c3fd47a18f4220ca942c70d04de0cb2931c34f24c54a0e8d28508a5030cf43e851ef8b020e3a232c70323dd067e42381550dee067c23284b0a4ff04c40a3527d8392474246ec27f04f6174446e527b90d6222a43ac87511111f46843817b0fa220aa93cc0d301ed48fe30780d3226548e691f826706c206840d29238a4ef04cc244523782a648da93ac6530c6d49ce0ac815b004d48de19d9236a4e30ff41cc8638a22b076488a47d9a1261f62937c59500e246c2936c15d2275) (ReplayFast.packedGroup 6 0x103c3165431880a5012a17cb2506862982a16c59115dd50ae0908009015950a60828c64a84f2bc452c834115c54dfe3af875726fd4b362a692cca71b00d49c65383806a4e0a97ac4a125e909a698a82688ffb0a443fe536b8a864daa9efc08527bd19ce2a48672a09b152482652d9898a4b6245ac03911694b7e96f8fe2a5df070c977512183464482859c3392165430e98d90c2a80f15d4a0353f9838e4fe29aac03526a9509601c81f48de70d3c379539183ba4e429c4c0332711508e01b8376a843152c857541f894a051a914c4ef2451477627691dca83b071492251d1838e4742131c29104c550661259418a80304e4a00541b867a479a986c49d26194bf619d92fca5f71c1497d524983824922921c1c3248511962708464a45f075c917522d89c648b2895c3652255230e0ee88c2905f1e1441751078082441a131c0850b72098a913d22704f54abe35f92aea833155c3729174a82f15d42bb876ea34f132c8d354158d4a0bcaa09c26727315046047808b2141503e28592b107f9441e1269106a81b14c429485a8a817018c1c554098356068c0c154078b82155429f54058afa0e32a01c05f0375500610a82fea5d708fc97543f981a60fe29ffc1e706de161487b4d2b891e34aa9fec87f10c1481e30780d3105620a43df885d1166481c07c53fb8c4614fa9fcc0d12576463a940c1c30f0a4a02474c78511d14fde2ed87750c6d1e66069860f07f9076e0ed87990a294f4e9c285b707e64f4c2ef53f58eae1d7c399529983a6239c97f8dc589fa4a626dbc79306bd36ae34986ee9b1b070c0bd40d581a603543d880a89a571df496b4d19905a43aa684c0392769326e6da93a51a55319632882c8957f31940d481b11a12363422493f51a32326c6db83e1030632dc6e2817309fe13f428083cf157e36aa9fac3e51b1933ae0838cea9b1b34246c68c64a7df217c215532588c24c926b2c107020a35929f4c4ff09fa4f3e32e843ca17700e485d81f4a71f041c9944d099a12113c69c4cfd98ee05cc67e5109848e01fa69ec4ab271e4d4268cc39918c92b1e2648ac69a17099c89d4d09872a319663285431a3215149f793ce98cb4fa41b693f51a32442465b8d091a7a3194016811f223a230433b86cd1a154fd69f493ef9a7a06dc0d4844f02894fa669e8c6507464f3e27f8501279d3426083810527de4fa43348d08a7e742e499e53f1a17607da9f7c4ff09fa040c083843d27d1442627f84fd0c9e19449f491091a1313fc2808d08a7db05d438f93b4a6434c840fa53eb820e4cf2684cd6322b234229f4c4ff0a0234448ac8d9ca7cf02fc03f4c6589fe1404634915918c9342e27f85011ada456468553e5811e09fa84bccc9274a32c26c6c399072a363263ecc7d274a324a6e6c1c7212d360e6e88dcd0e42360a9f1cdb3095636f29f0c6cd15b5315e62b8ad8a7bf0a340bb80ac8ce71c6c3394c5798ae131c62d4d29852e0a246944d3da77a34f29eec377250e02b29edc83d27094f662e38280a7af07243c2835b21de46129eac79d084a22529e9c62f08394f4606981c7244b489407c400b89560da49a888510f52218c3ed800b08594f3e68691591b09346627f85011a3245646d253cd8b8e181a9e5d1bf0c6d36fe2558dbea65f0a44997928711b14f2636988c711354ed632793b521892afe2558abf06fa2b123d1c7a3109e4e129e3d16d0db11f5643587d4a78b212c46c53c38b6e2184431884f106e0eec00088d8a78300ec0838ce711b14efe2db84ab07694ef627f850127351e963d28836a77702b43da87c9024523ae14888eaa77314d421e53a589fa140489fc09b0ba20f3263ac033020e0dac9d2912a87ef00ec63a43f588d2119c1fb83f5227d035e00b80c881ab035406b879ca76f13fc27e939ca6ef00f49bb53b5a32619e29d9c2fd05fe0b449d8c2170a7d4ebe06c925aa75b4e7422d53ab8bf210729d4c1c3273e142a9d3c5f90c954e9688d811aa1ff036430c90fea74747341ad53a18f02463c9cfd1bf0c7147368e68828990b13fc27e8103020e041464c8c850cd210f29cec37322114e6e02d838aa7331c3c0b4832ca72f16dc9bec54b26f94e560f381e504a14e4e3c786f08de71e24379420b80a6082a9c8c29711854e3e28f842ca71b42ec867538b90aa1f3408d538982e243129c3c70309714e1604390cb8b6e0ee2826d0cb02e2230488e90c499bb16e4148904c90cf33744335383a23e433a9c0c75d0eaa4dfe34b8734a5b71afc96d509f810e16dc84f83b8a6f309b40b28326a6eb1f9441c935d807a154c1bb5343a3d607d23e8c1c10fa136fe0858dbea283154c01e81f69b23154c01e8d909b7f19542164d9787be0b8a165c009059536469b081f69aeb16e42f14d69905a233a408c8ab11491f7616588110fb9347e3bf86d7119e20b41ad4d018efe0d6a5bac34116e933fe09087c9106e0dda67ac54f007633d441d837699eb041466e4cefa6862302675c4ab08591f2e082803b0f9532362bc934a87bf32341ef8ce099cf20ec66ec7cd023d229e3ce87c28a3b4de445385e287bf337428e83df267634d46598d431a66432c9bc88c099bb0b846ab451d85c2355c69a851d1aa132fe14d932a8a3b0f7c63f933b0a39329e01d810718eb047c3e48837218d14766978d33053e455c336834f0eb61da41a68cb31a86))) (q (q (ReplayFast.packedGroup 6 0x5112aa8c5a72aa155a67c08f83072e37ea967d2cf1f5d5586ab095691f720e4c7d6556987320e7c7d24f5f9ebe55a2ab9c1fd0ad31a5c2b455719c160e847d6556f9e023d741458fe2aadb3d541458ef4a0fb3bdc1458f569ebf41f47af82871e0555ae7a982911f4141fe146907f1ebd55a67a98fa105163bcaab3c75f0eae1ce28f3c781273d47363c191cd23cd55965fc833716f5558e0f281fb004d2dc65b88a8106622aa2a81d4850b224e7aa3fc5910c7118b631680dd28fd207e40f88708c5b17e42e0807d2a0618b2ab0cfd71f6a0e547d4555f8f060d6aaaece730d9a39daaadc7830c6d5566a419557a37e18d2aaad25721d53f6e7c48fd70d9a3f6a915c7812455554e0e4954d8f0a143487791de954f5534553833114fd18ce3c18632aaa31d5c3b2954f8d1a1baa5b8c33d06662dc2aa6c33d06662dba9d9d4d327654ec6a69813d28ee52dc9d8446d8d4611b2602cc05066a0d045534c05980a0ccc56a554b8dee055426484b0a8f751ec16f50f184ce0a8a604d24321e248da555cc09066a0d045554c0995b60ccc604553b8eca54eaa61d03f0932530a695c77d091e45b4695554993e22922a98c1ab03660274847476b8eda1dac2e582832a62024c0dd420d80a608324f8c9f113e60cec51c55378efe54da4f8c335068227c2559c4c51565551e0e4850caa8b180429f554387d21ce2aa0c25704a201dc114546da8da142aa8bc75f2a2e17ec9bf9172a78f1df4351848f278d136626c87328e2b226438a86d2a9f70b34a7d832aaa7f1a94182945ca8f3014ca3c553d838e510aa29c77f28a554ee2029456aa2318f4a88553989ba10f422c54dd8ebe1d5ca6e55378ee630aaa9ac1f904a14a0e2659282a8f71db43b5810d28f554ce136809caa63025ca935233a4660eb21abc77f06ad54be55a8bf9067630aaa96c77d0efe309aa95c4c7184551763bf945caa53500497155278b960a0aa92c5572999548e2ac94ccaa4315f41c441018346040210ac01b002e003c10a909100cd547e6178ab706762feaa8ec75f0eae1a0c39a551b9576131c61255178d0a458282dd28d20b553e632f94f8aa2b5454a8b89e0aa2b124ca8a551983f2095aa8bc48d13a5545624889ccaa270a9c1958282aa231554a6653f58d2a4fd2a82c76d0ebe1dac3ab9504aa1f023404581ba80bf017c1c654818d460df4a408472aa1b172c13f4b3396821234599550b812e06eaa84d1bf2905541e2518148aa0b451411455038aea15fc12a415b839645440c2807b00ee05640ad80272a0307940f582e2a9ff123c09590bea9fb0b3489e94fb83560bf2a7cc97108b153de008827ea9eb137425c50bf898e055485f548f8996523c9774af9898a2be2a79c5cb04f953c602285e4a9df0cf453554598afa5162a75c37d29d61432a76c5750b5946ce0eb91b2a9d74ac490b54e980360e32a73c0d116a104e617e82fb02720892a72c1a106c1538e2fc8732a9c308a412754df84520952980c4a10d264c02a6ec6830e65536e21a83bf097153662e08606a9af0574166832aa9ab13bc0c454d383ce07ac17d54d18b964f92a67c5910db153362ba85a8a7f7189c9fd54cb8eae1d9433f94c9894a1bb281fc499207d531e16a832aa98b2a041a08ba0a9874a3429f54c18d024c02a5fc12b28a152e610794b8a97b1644a5954bb8f6202b2a5cc2d105f54a361b9836f090125c60f583730cd214fa4b7d28d041e23224b5c96f12e214fa4b4c96912d614faa5bc2d105f952d642e91caa9670c1405554b185a24822a57d4af173612345c754af892612445c554ad81a62162a26c5912899416e09d8486a07f10c48964e219c42416c1d1903ea95704cc24f8486a953057c0c154a7838627caa52c4e1097d4a560999294a94704cc24c92b6a943024c13f549f81b221660958858862f1be418b5283a5061c9a42cc37d0d5a216285dc107217552761a08a7ea937165c1d754998efa1432a4bc2cd13fd525616690cca9271d5c1af5491825611c28bdd17b0a15523e87d8508a91b1df45a243b38766452aa45c1a10979216642c83fca8e31dec2c884910c6251c48e35489841e0942a43c2cd227950561629414a90b1e0428654838f021412273c4a309ce1452a40c19b07f937568208dd4a8ff0fac906547d8d3615a2a3dc111037551e62b98380a8ef04f417f547589361bc2a39c03d03e951c641088b6a36713948d9546f8efa071c249850d28db4254079420b8ae6082a471c1c10682238a7b6c4ef23891f4e0aa87d325693dae7b5839d1ed951ae6db8a82a19343241dd54698d8616c2a33c38d01ca0aeaa32cb21060a2c2aa31c061044d510e3be9442a8c31384399545f80ca0892a2ec3571c3735a436c4dd59c5e375470d447980c611e41c740d7801e035aa2dd287225520be0e4882ea8b31014032838ca8af1274956545586fa471c2398869108148ce919850c9bd700b46f554538392510aa28c37d08e5513e0e48493105d51362cb8aec820306cc080482f8f0a495c417544b87d21ccaa24c50f0839511e00f80c8a88b13b4399544389264f1e9e3850ca883083c17f40af841e42a2055c6a50db100060578001015550fe02d87fea2db45b4286543d918e22c2a16d42d15d950ee5718af1066a2b82a1cc8a7024150de5928339161d50d602d838ca8672d1c19f8b208c5b) (ReplayFast.packedGroup 6 0x59762db83baacb7127cb12510989960d048e845f78082016488445eb8bd617dab2cc7832ae1595e03296569d2716842cd853e9d1b3a3474983951d4d4ed60b993b4acaf16141c656558d76121ab29c6212162196e32d82bcaca314b429285aeac9f0e4c70053238aa24c8a070c01701c2089c858564d86fa30fa561c37d1585592e33286610edd196e07082808cb3196c32c876eac9306fc1a180a502f5536e38394daac8f0714b22c33f210d47d60e291f4ac8707141989086ac831294981563f8aaa16a2aaac1c92aa958f635886af0a7d58ee3c1887b224e43cab1cc1f905d155162f795448f271e4c8ca56378f1e4644357867d0dd558d63078636a3c707148f15633826258c60eb8146a363071406987830c1e46c28f1d1e301f158be35a80aeac5b1e04978562b8f0e1ccab14c77b25e2222c44688c711661b4cb13c74b0c7111f623e8063071d58963598486aae31844068926e9c0f55c47038fd707463ea2ab8d571074a0e7c6ff5623893a571e09981469e9f571c7a7823b046a3ba2b10c3892a42587e2c0876eac3b505c2d4561babfe16c2b0cc3971f61585e7c58f8f0e363e42b0ac49123ed584e94482c10c565482b08c791094e1452b07d409028d49c698a8027231a016416044eba4e213ac0c4560da2720b0ab05c37106da0fc2b04c1c5210d581e0e28783240e421a329c611056a194ca3fc77b28fd201627c834b0c32201415a51f78c1e1dec2c88639116222dc43591f685af14e416b51f790ba5202078c1c523ee03c216bc53b05ae009ab02d4b5116d49c62519270abff093c2bd85a8a9d315e42d45271abfe02d406184eb082a074428a879108160f94b02836f24e214cca7456058eae02d40618149028e01dc0d9812d02625814847956303d214cc0f3852b058616a4aa05605a81a5582a28c6a309225142b01d1f701f557fe275841503a2128c28a879108160f94aff56018a5e017aaffc5b1017a030cab095f521f2502c0a253cf88ba4f3c22a55fd85d257ee171865f05bd57e6291852d0c0d571e7c695c71de157dea1e8638abeb016c03f55f39f560e8c7044d3b9a6a34ec6a64e1b9c360d6aaf8c6050e751f4e0df8343014a1f4aaf7c5c30c0d57b63af87530c9557ae34c95e989da1ceaa81c77b2a05579e27895e5818e062292bc77f039243ac2499256a71f16842cd90f6a1ff16742d190f6957f43fc8ef4123957e353a08ec553271d000e09180030239578e2bc85aca7531e049d455e1866a297aaefc17302ee3b028edd1db1ce557765578bf506763052a97ca61164a0cec5874ad9866a2b62602cc052a5d576e15c95b8abb31e043bb8c2eabaf2ad4aeacc2b0992307aae9cc5118b6132456855d19686132453455cf9f263e7c1ca8f94ab97165431a55c99ce60a247ae462d8eae1d7c3169444aaef1a641744d098aa23422826c0332099452613691489e53154c79455378baa55daa96c77d2a6d52e63bd952ca96f1ae4a5b54b18d7252e2273c1d709cd485e30c9216a6ab15349aa54778d7252c281fc6b7207d517e35f9476a7ab1614a2f43f586d64f520cfc4f907e9035627a819e8107020c06a47dd83c61f72abac75f0eae15d4ac395750e69562e7c695cb1f0118b6302862caaeb1a5cac551e7a3ce5212316c62d2ae93d3e79e822d1e0118b6ae4862d2b0e3d3c1f1807528625582ae4c3e30c5a3d3c842876d01fa04fcae482e303d657341b9929909324e72ae6c69908b5561e31e9586ab970e547c155c98e620ba2ae3c2311e5d56b67ed86cf0da23f92842c0412b65420e84195ad210a0a2473a55c58aea15642d655c381fe0aaaae0c2430fe2209aadfc097063e04440b555bd80b65012addc785164556e602c92eaab6f06ac25e55b590fe20d2ad9c561040556c67ee8fb7072a3eaaad5d5ab17e30c0c1848bf0a907305c2488c28a7971e049e59482844715fc11151c18f02470431b55af9bf63e3411b8f2eab1315d42ad85ac9e9f56240804ddf87c2560a6ebcddf046a375a71acae315de0c1456f4df59e9e38d411a8df49e9f08fc1198f4eab5b420c1459084aacb11d408b4aa7954e55928f2cb1f14d20cf45754e119fea38441d18fec917322e48f255ab98520c1c5f255a9963e2c241828b40ab4b0724ad255a7963e070453455a583862982ad1cf8d1f020e8c6fd48b99172556aad0cb7116f9567e7208ead02e63bfaacececf1ef6234c7ee514b80a6452aacdd08f22f15666184830716b5565e11c8dee8ff322ac3fc55958aa23f9a794c54b0a8a3ca2ac9c5470a9a154c82952eb8afe0892888d1110aa2154c7d8517da2fa382cac98de8a2fb4bac8be8ee8a5d708f41178f3ca5cb4b949758e0b047637a2ac9c23d046237baac8c8ab2b1f193c33c558d9bd20a2c6fb558b8d1a16baac4c3eb2ae93ed67da8e07073a3f5aac3c5750aaa16b2ac2cfad1b223c02ac1d2ed1c1638041ca8dfea5db4bb41ce83a31f49560634b9580a6ff1d7c3ab873526fe56063429172a8cb51945a24b33963e29a41998b10965f2ccc2488493165d55fe7038fa9072e3ed2abec83911b13d662db8f58aacf423c0a5462d80fa18b23e5c2ed0f9518b63168101820245e2028c051009e3cd2316c62d07d2559a8f5c29723d5379601c8de4aaf715340fa557980724d3aabbc54b1e355596ab28ab4aaeb1d7c3ab94458d32)) (q (ReplayFast.packedGroup 6 0x116a8d2d72706da0dcc03889432622466c4dd845508b616243be9499093219b444589a9118e4c2a828d70513565c9c04f9711134e071c069836d06e61ddcb8984c50dee51b4446909320a25c948d290638cda116a828c36d06de418c1cb90508fa717542fe85f912c226f43e9892507d606223e9c4cb0fa55c4e92192f72e255ca6b8289aaae430f9cb9047d3838e1ddc28588890f9e0dc41b983432c921f4c8fd814f13561bd4260572189de5c82b92c29924f15c86261972112020fa4b9280712582250ab92c49b082a26c448081c72e22269c4929725111a424c889572786e6124c24689bb2db226a2b92d24309da26f2b90c9252e22269c480849b082a26c40e38021002a258406480a52e424c444dd877d0a165c8e446909324f15c86480801d002a250c03f80711bb15c7e0eb92f4aa074e1c4d5533382f64ccc4cc54b5937648c6249950289375c44480849b083a01a4b8889a7136a183c069836d06de0dcc8fb89bd0eea560c2c4940d0c725b6445b94b5135147de0eb836f0f1613a428a930d2c22122c4d491f71375126e4da890124621e0424d89b0ae37075cb085231920248c44da51cba39626a2918d711134e034c24d89b1038e03e4849888d246258b224dd711134e183c069971b01f21eec3df8857116e472ca3f89a913761acc24d928c8e4f0cec393571dacfe26aab8dc1bf2e3313ac492567f86e20dcc381967eae2f138cb8257118c565c42b8ac9990dee48544d5571393565c14492485b86fa4844246885aae230dbc1b880e908115c3e39c875f0c955c361b783710c3e1022b85c2df05c95c261be9707881a270a877c78525e643bcb21570582be4a9270ec36d06de413c70e839d20854ebe93c9221a4424eba39ec0e90e795c0e0e58184ad3b148c297859b2d395c060e592caa953072ca5456ff881a595a49fc93f161e2c940bc8a60a80b13b422d472fa5465014160472b8e5e1cac3b756fd8aba301ab51c2cd2d451a4634886eeadf74d6c1f856f98b021afc9a4553382ca54cab7bc7810b22124c91956f58926165c91956f3893244b28fdc4cb038647eab78c5810d664d22b77c77701b21864a0756ed893e4e6ab75caf5242e2c62adec61f2b7917062e085c30edd564e30185f10a7d547e19e89f6980f18a429f85c7214119ae3a9866a95b31ca4395845c9553547c56c8aa90682301a56cc33315b13ca627284549e331d943ab86f08d13564c7948f190a823c5a33ec67d0d1214fa1c8c5810d660e42b74c52d07995b9e276845cadbb171cb6e56e58bfa4212a9cd53908b95b8e500830513f92c2658f830516115b86155808f05455b7e14d93e485970c3c1658264adbb4f6413e809305815b6e72581731d6945669ea87ed236e43348ac56d982661acc24f848490eb055443a56d781a612348e592b12c59067e1a5819f242d5b560e184c70a154b4ea42888b10864b4aa4cc1c729315b4e2fc878923355b460989462a0ff41fc89a48e591ca3c0c1498e74ad9f07543f756cd85c24332b65c56504055b261ff9656ad8f1684b1e56c58a5e149c2d447ad844e1eb402e90a0ad87083c16056c18d6a42a2b01c1c5067a0294b0154cf8d461244a67509b851e178c84d912882f7054c19d817a90eb070c263910f10ea12c265fccbf1b2d499627f9264ad7f14bc29385aea5df031c9605237a4c20b7a355c2bd04920a8a354c81b09961be40a9923706760d1c39390e525de1aa435587fc862b054c18a533383f243c20c8c64f020e4cca07dc163086e12ea07ac0f5032203eab13c77b104e20a446388b32c4e1b62b5ec6710bb21c8ab5dc1ab06554a5e06992970f315ae62858875096553fe3be94fea98f1c24a6356b78baa1cd2aabd557231d5ad6278873aaa1709ec049950aad670c248755597845a08bc6fd4f2fab2e3cbab58c68d0ddd5abe35a86f0a73f18443c0939f2c595ab63c092592c59488e0df9222ad57164c12142c982160b22b54c54703e156e63b295b905fd4cb62cf85a50a7d14ae299852b0b5141e62a585450a9e41e2053c03503ee4cb405356a78a5a14942d452afa55e4f54a2f56a58b4e4e4ab51c6b505f95a8616782f8ad3f49cc0c0569da2e6192a984c1df009e4c22b4dc3ff287d5a66019817101595a5e2a68d0726a9473e37291cea93f1864a4f42078606081c79755dfabbe38e40ba8e64ad2b0a74ad9514b83be452ab49c4ff0a025a2a990c5512642563a216c64f08595a463cb864aad1f132c0e191a4ad1b58b4877955e8d1f1a3c33f853ead1715e41c454f582ce53d2b44c1cb02895a1e170832aad0b092c2d8568382d21c3c19556818af24d222e2c3710aba1712a7ac163004d0f161e294f4a42b05a490a567f89c212e2383c7070e1614faa71c78929c559f62bb86b70a7d59ee02280c8acf3212c1de5677876e59d60b988512ce7220426745c58b8a14fa432c86511810ef627c84f5011216fc1de4b8b89ee13cc6018b8b06723132b30c3b52cc259ba1dbc4f909ea0eda632c10505da3192b38c4f509ee193c21353fd89ea13dc327966f27fa109ab37c4f509e659b28d6c4f509ee193c8d688d8acdb1c6c26651ada35a109a1dac4f909ea16dc1da566b847650921dbc087076d59a60b9966527fa133ab33c173099d599627a84f7020e10a2b31c3b72cc320f443e42c98caa0b22b2fc29d2585) (q (ReplayFast.packedGroup 6 0x10841d946a98f0a1a743ae86d30cda4582250c5fd0f12466c2c4862126225c443c2835506de0dcca5989c710b6274c09984890d5659fc4ec825904ce268c0ab86fd06364574278926a8937188498897110f0a0dbc1b989c913d211ac4cb885b296627542c481332e4a192a235c131041e23240a1446990f6444c4bd44538986132c262890681b30d241a58974817702ec4de971d010625e423589a701b2186425089b108d224940e1972709e6114c1a5836f06e605542638507110e215c90b87ab06fa04944d48419091226d435994b488d7103c229446988a61aa405d89bd08a611a40e6899888d3020c4bc80d90c3202ec4de84a11362114c20c9735136a1754302878112c2096c93a82b288a702ec4de808312f20d2c48080d108a626d4234809f08d624ac4d584f5093626c437d8925037e055420580f70fb2269c3dd92b510ae472a37dc49b09d626c224dc0bb137a11ac49589ab08d2027c0418453136a25e448080d1004214dc0e393f901ee131c3dd892521fa031c88b827f12c2096c24d446b88d2027c22989b51202020c4bc84c308d64fe44d8446988d226c4250c453136a02ec4de840b23ee269a235c0bb09d226f2234c453136a2404041897908d6130c9fc80bb137a11a427089aa88d324040418453136a071c4bc8611098647042348781231e496405d93a10a82427c44390fd0ae215bc88b85b910e626f4477836309e2437449286fb11a1126e936899888d724040e3808312f2114c4da86112c161754b93922a88d324040e38453136a1e0404189790c220344261918f2742503c4469093073a03e2229c0bb137a17e4af540d58d321cea05dc45301aa26c405d892509861314b94446385060a9a229c0bb124a13bc22985d501aa26c43bb808312f2582c04f8463120203440e392bb0a15118e05d80bd1249114e06a89b10eee02ec49290bf010625e41a5846b08d25c144d584c508a6250c4dd90511352126c39188db111e211c2858505031a118c258449b88d20db41b9906288a71ddc279836d06e6227444c888f11aa1414391848b0cda114a234c0bb09de24920cfc1c723810356b8c80bb894226c405d81bf093502ee0cf80bb13761dcc85f846b010625e41a58943094226c444d88bb103a4bf416288df02a6443c1b883730fae4ad44d4812b131203544d584d709721d7490440d5810625e41a580bb1376250c3b990bf08d612844d8889b11be067c0a9910f0fae4ad44d4889d108e0dbc26484b101aa11a427284a320b9226e27c917a833f12844d8819f135204ccb95419f833e063c90280bb13761dcc235808312f20d2c85f894306e60dc44cc9215135613d444d886b28a1067e90290bf06e60dc44cc9215135613240aa80bb13761dcc4a1808312f20d2c23584f5113a211c25891f110ba237c25089b1221e1f5c95a819f13514ad6092972aa40b12844d8917b8816269a85fc37106e61be4b8a44a188d602ec4dd87731286020c4bc834b06e20dcc27981c309965c9c2848887111e22741a3971488d7020c4bc86110c3226d420689a68177443c05d89b10eee132c25089ab0dee5c9c0aa90511352070c279808312f20d2c28490bf110e04ac43989890962129435a90a908d6462444c96a50c2226d2887c08312f2034406c89010d53103c4d344a189ba4a940d081ab283d126e20b89008177128427297208107478424d80bb03b226f495a89990df224940a992052e6e26d43ba9711134e183c27c88ef055a0d8cae68285082e26c40e184cb221e45ec443888910360d1c3e788bf25fa1a740bd86a9020a00cc4c48083251d57368f0849b017607644de92b513321be49029737136a24944b085db23f6105c4d852b5a3c2126c05d81d9137a5cdc4da877506e60dc490a89ab124a132490295cd12c2176c95a88db111e105c92189b0ab9b126c05d91e103b248144de892506e60dc490a89ab04ce105c05f89b1054e070c2ea92d8a40b126c05d91e103b226f449280dd06760d0c4cc8961240a099c15d875f06520b3429e81f9017e0a829e5c7d3270e24ca8f0c36d06e613b4ae640bb893602ecb9a80bb0c0a478205dc49b03b25c444d389bd2e6e26d43079717135602ec2ea841713621314b9393ca8177126c8f080bb09de582a8f0c49b0832126c8f085290a6e181c2779732ae6f106424d51e18936008429b81cd050218b48f0573586da0dc405e84f107e15cce05e960aae63034c307926eae5f027c0bd49bf86de0dcc27984f709f2270c4df849d23495cb63b282bcae570dbc1b9849d09055c963aa8488a5b7264496d89cc920f23ccb828906a0a3125c828572386da0dcc22a5387a70e278a24dd30709355c861b683730d26114ab89c92125b624a2a81c07f2b0551be1b6836f2b054e1e26389daa667008429b875f0e0a0a04850492b86e20dcc9c3417982f2490a3e9c7d30992132c4eb47d3925a1314495449b8fa6188424d51a58266120a828c6b32519250e1b783730d4a1a8c4c492db13511f4e24d89012e22269c069836d06e210544d881c72e421f4c1f8809f20a225840638925234a26f43bb9713099651b444480710f9e4ccc4a151a5ae4e0dc41b991a5098e540a8d2c1c72e46141a828c49b082a26c41b8836d2e4224043e983f10042005414280c920a226f43c4809f2e22269c069836d06e64694a3789bb0d16) (ReplayFast.packedGroup 6 0x14e40128083017646240ea836105ca1d5485482de824b2034294853113c2278c0ab892d024a1aa43dc83430a7a01f44a585af0b2e40ca29ec80d0f720a144968021002a242406480a51d0104960ab892d0fd627344f1853d11b6049229ec4f7125a27846838773133220342948531129616bc2cb853d13ba250c36b89090fa201a420789c3238e51c4420884511961c523e8c1d30ee61fbc4c8812b060e533c466886f28a2103c4e146d7928606fc495926e8a7b252c2cb836f0dae14f448480712e1238a229ec80d03a6104c3f789c3132214f4a4f918112f91b5e4a58597003a00541b7807f0826270c1be900106124b4405d412582ae24b44f189e10ee61fac4e6880d0a7214a429b85310dae04943e8931301760704a9f840d1322270c3f7837d00d201f43eb89bb12d11f464f081570dae24b44f18773003a14c44ee940d0fa2020c05d897d100a5b3ca6f480580d201f448481bf125646f487941258dae24b440681bd034a074c0ea8141017654fc4c8812513ba1f464a191cc824b02ec48486d7125a278c3b987eb139a14e429485370a620dc41b9970d13860df4092899f242a26ec9e589d712d205543e84125921224ac05d87eb139a13dc6838773101a14e4294853706da14c41b986f902a60494369866d08b6130c3e8896903f211ac127897d040a201236bc92d13c61dcc3f589cd0b1216444ee840d13860df44de899f0dae20840a984c311bd26f698980bb125a14e429485370a620dc41b992152796275c0aa89bb12d21f4420c8908937708ac1b6836f06e607e478690211dba047480a47eb89321faa36bc58913c61dcc496899f067610344df89c302a61be41b7837d0dae1b347f748dfa62602ec40685390a5214dc29881d312121f443dc896902825462410c589125a267c0a989e30df20cec3b9836d06de0dcc22a845b093219b44e684f706fa1b5c0d08141254a26ec9e589d7137a0e8c821415793c627843b9836d06e6072cb8b89d709ea1bdc277972308b64a8424c866d133e27340ab8e2113ba20842c4859712964c4c05d83352e0e1b5e71089dd262602ec4cf8d071332203429b81250dae0c144c887ef00d201f44848e2312fa186443d87c111bd388e10795352ca504966838999101a2334462886f10362264a2894bf063218640928991058a25f410782f89043278c3b989d709ea1bdc71089dd0396341c40686d3119a21bc410840d138652fc4c887ef00d2471a710cd07133220344a185912791341e1b783730d461a9496d49bd86de0dcc71384ab1c4526ee1b6836f06e23882495c0d301a224aa4dac2cd05c926c619d917e93570dbc1b986a30d4a5c4a4d1d23b1345259eb8284c52bca259a4d4d2151245269e3c88514901b2034245972291db1e143bc89e2901b20344d385032a2a122c47640df81be10224d3c4e5101a2734245849111da27824ccc3450696020c4be4989881e270c4bdc37d242d25e64eb9215133d25863c186389287183c308892b93865c444be490789de13b4499490183960604477c1ab028d23b61b683730d26116246dc34111374c1c05d481d810602ec6db8984901b122c3f548098dee1de439247eb86de0dcc8d247d9a58a4bf23e8c0a50fa11f5e49696031211082610487b907d24b7232ac1b10edd0bee2a9947285931ad417d425f91a23c52104d1670fb21ee414286a9220e0dbc104900d072a3ff2104c7b9050a462c11586a9220e0dbc40e890104be0bb410482c920be20243f5820c84bf1aa43dc82852316091c79c42098fb215142b782ed03be1ee4142918b0456008429b836306de19541648809101a1fac290820d0412097c156827f1ed11ee63ec889b11da1ee435487d7220e093429485310bfa16b23dcc8ed0f72152c46d47b991da1aa41b6836f0f720934ab047b991de021c01b86a9003a005403f80ed01521ee441d942291b70dbc83086a9072a41dc12688da91df23bc00e86a9120e23b48c5801527cd2496ac888a4920f241c75388ef11b5241e2c487d692030b847bb48ef91da1aa412687d691db0db41b795610fb20dcc77e8fcb11b608ac08e8eca91b71aa400e85290a62005403f88d5883216b2468cf1d072a3c9244dc3711f81216e2a99376903b0dcc7e547d986da3ea23ebc36d06de55823d5c02f0a9a341c0f947238eee523a37dc2cd05f60be43ae96ba8d571e4490e46a986da0dbcabf44a18aa607ca24dc6110c1e271cb88898488db1d743a986ec841b15cc1064469804214dc13f960908d211b44b9868d0dd612263ae873488db0714b21833d08da49144c3897724da247a236c36f05320a347b54469804214dc13f85390a5214c44f4898512d65074b2180a5134649b449843f9838a11a407c80cb2e190ece0fc824e81e7071c3c2850d111a424c44588c72e2218842fe931107660fe4236919b0b1252cc4e392c101a6027c079446dae220dbc1b987550f12272442d89d50936122409f928c87f30ecc0e387850a1a223484983f901e6027c2fe92c087f31884b8880cb01a65b0c4c543b380d218842fe93112e22071c3c2850d110e206c44588c700de01b424d87892cfe466c2c484a108d6071c3c2850d1116231c1b1836f06e626544c588ed131e1aa40949277131904a60e3850d110e215c44588c710d6210c1be948128a24c2c236812907f20e9c30986150a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc1b6853106de037c47a896900fa139c0e488db0b12560a316c02509d3075c274961081bf037c484807d09ce25f401283732db227344a1889b06da0dbcac1858912c222dc42e898889cf203403e86a9004a1e1c1b6836f01ba4ccc906958307d61b94a2540df8c5e00943c3889b101a0724aa688df067a139c06f80dd26661a3439b83e70e69037e406889b0f06551c449882d039200943c380210a6e09fc06f926d0e0a23c4308868d2d6e48aa06fc89b03920094406837312ee5b64316899d01be1d444cd44e7804214dc47c88fb09ce23ca47cd711004a20341b989031212242cb6c962f290a241448688f8923f00944068919894a1ee2486d27b2421241e03f84a70d5123c64ad941b123d237e198954c91b7203429c85290a6e14c44b4896d12b61e14308850d237e2582422c7872a9d2086acb8f2e903b15cc083914a900b425443d47fb8d6a0bfa3f5c3e70e6d1f4e16692088fa320c4863471582ba5c0a273c27f24d9126e3fd811e88d70fa40c044138b2e0c1ca9e435d8f16139a012d1e10049037e1b7837101bd0c5e42f88bd2b1d055e1ca8ec2824b071cb5640bb86e20dcc44c83470dee25e2037c1c7234100961b68373004a128c7944025824a0094037889b01765c440ab8317025214e429480210a6e14c44b5944f060a25741079171059a0a04945431783921ddc3f5880d06820cfc19a89190f7225944b1895f03964a84286844d11160b9443582cd242225720abc0bb03921ddc11587eb101a0db41b9828503f21ee418b815706820cd4174844d06ba0fe677f8fcd1f560474766435d86e20dcc4b389a90fa50c5eb88880d13a6271c286888b110e210c435881b24220c5c4ca4157839220340ab8305105d055e0fc82850eee20341fc8509110e222c40d835d131a03cc107928b02ae26721fcc37106e6130c26589670fa6248425c875d015d0d7642197110eee2034284888710360c5c4c5837d13750c5e0fc9711101a0dc41b980f3015e083ca44846b25161d743b29171058216240348259058a06b48e384c11381055e8b88259058a0c5a05dc0bb03f2055c406835d08a624349eb915f060a0cd447c80f311f50d7605d81f902ae0d7440682850f721ddc00e853125e222344499093105a507443d92492c12027c034833505d20b8c226818912460b34a70435d930a23dc3bb880d25e2224c92b882d060a58244ba833501e625da0abc01d0a62074c03e87ef29c103ce16682e2817702ec09481c90a7214a429b853112d625b4079895a817707243bb87eb101a04a44b2895b0ea2258c20980ba82531ddc40683591056223caa340bb8eee203429c85290a6e14c44b588f525e2495c4468893060a424c416895d07f24924098806922862462041c07d2b0501be092806f0392070c05d9137126501be03789330396020c1ae80ba81e71844918408380de00943f589d513d20494406808313ce50342c881570936243c9cf96d701b1020e0378933039627a43f589d50d4604943be8025101a020ca29850d09360c14445888d121e265c42190930fde01a48e3887b01b32724b888986810701bc49987eb13aa27a40928589010619b469581cb024a27a43be8025101a14dc24d8305121e265c97881310fde22340a380692126113443d92a11c46261a041c06f06da0dcc483845a80df00943f589d513d20494406806f0e2a16444f393131a5602ec336882f067a1f42037c12513d21df401287eb13aa20341b6837301e6126c48792f11116223444988c7116620b4985866d08b6020c1828997100a279c06c806f00da04a4034970d06c706943f74129921e1df4478880d06c6272409484dd13b52016a0d87d1ac7225ca041c0830176261c98990f313cd126e4f4801d0a62074c03e87ef132e0c1404180bb04524c4ca06825481e71df42c886cd13ce4c4c05d8305132e04c407980d900fa45e2079c589101a0db41b7806920820e8c1ce9155208e113470e92a5270d0366406890f25e22234849887b2c06261c0798972804b00944f487eb13aa1a8c092877d12b220342cb849b1266070c38a8309010602ec4c381d501b2103c4e487518c3253aa38ac1c3278d126e4ac85970fd62754351877d101a126c89b86d901763464467449b92b20c2418380830176265c8c491950eaa42a206cc9590b2e007400a890f00fe54f43f78307132d009609287eb003a00543bb802503965c5c06c89571292131424d807f0fde24ec44d86d7860a495a24dc80d0936221c282449b928e203442b8869081e2514a40860f0832253a06cd7170fd603644e989d9098a1ddc40686d701764614443888d1126215c459882d093627949eb81cb0a72007429485370a62005418189950fde01fc20989c706fa485c4c291df06b2037419a89a312d5126e2ca849b0c711b5e4068355232a1e5c36b950913c90366b8b877709e61fac29485310b2e16bc38a8309060e020c05d9189232a1d543cb90a901b2264c4ba898d131e43cc30886a30dee1d4238ac16d226e02ec0abc1c906e6402476d81070006514c9e387c30d3e4fba012c12502ae244449889ab0fd624a43bb880d0b2e1f4438a88b1118e4c2c36c866d060e24844da80248fa3165c0e48309278d1c5604180bb123e0754879925d125d055e46d81568daf20744f2853d8b2a43ca0abc125101a132c8af889a804b) (ReplayFast.packedGroup 6 0x4a9a4d5c0152d8d26a600a932c8d1f00543474707802a1c1a4d2c0152cf9268e00a94f493430054b4f499f802a49c24cec01524e5266e00a90fe933300549c74997802a58da4cac0152c79264e00a92189323005474945eb802a17aa4c7c0152acd263600a959a93170054ac04989802a4dfa4c3c0152a61261600a93b2930700549d8497d802a558a4bcc0152a2d085600a821492ef0054a944975802a4b820adc01502b525ce00a93fa92db005494c496b802a501a4b4c01525fd09a600a826892cf00549714629802a18a24b2c0152241258e00a929a92c300548c8495f802a45ca4aec01521bd256e00a90da92b300548854957802a43da4a7c0152121252e00a908e8277005409d4027802a009a29fc0150a7d19962c8930a896b199425a843c92931c6c28c494780724d024a2c5932c4d250e4a18493091a27424a1c9df0922272a32ac1af0ca924260e18908920f149c483472383861c8a407c779101d20161a08804927b18444b044138d4a104a49dc77b299d24e6381946092670724b464931838a5962497c0d323e924b6246949e894300f4250492b8f0a551a494c6212d85249e38194a49247153ca1149218a8e59aa48fc1c52abd246609a96a092231e14aec490f89ba536a486c0152a024632485c1c728d924263bb9282920f14bca7c490589225202481c77f29791d46246875091f71abca6048f98efe52ca410c8211dd23bc41198de891ef13148f848f58a9617721b0ce5f050e390206fc78101bd0c6e3c5924c84c30c64130831a859307ac0f382c885e3068c1b0426184c20bc2479c1332cb523b63bc964691bf034c8f148db899649f244dc783038a481c924480f866a5822406c4e3295120260f581e722e1201626488088faf07ac0f282e68f7307ac0f491768e2b1dfc8f146dd8eba1d54a72832a8d57201497940ab8efa02aa354ca0d140a123c50446338af6092c8a3462d88ea4a2229cc03b0a9e203a29bc6dd0dc61dba298c63f0c8e1962294d28908cf5be485444538aa61514780441b8eca1d5c37443738d62161a1b8c04300fd0dbe00a87090e1a3a4a1b6d5df230508260e181c1037e290a0e6c1b3028d04963c193a280430084709839d203500861cb83951c2d0056010880d002a3e2206fc1c7249503663c29554817704c48a140838bfa0a8a012c4a72c6500862528024802b00944068015050a246200ec6452b0500560e680d901be02ec041889b004a00740108537002a04944a588ed060626448c396c102620b348c4828123a601fc484914300e21f5a0e6c0d90176020c44d8025024a252c181899102531ad4b204125804a203400e80150836241a06fc025101a14e429485370a621ee4253896881b3020c8c5802501b21a3417440d9913607240418025101a247c06c8959060655344cb833102625a8c4d240d98252226a05dc0831136009429c85290a6e14c42d680df017624e44b4830308a6257435a81312d4621144af833512e502ee06f85290a6e02ec06c8607024a278a06cc0df01b214a404185310b5a226c40682090f0a114c19e8331024a1754aa3888d11660db40e689a12b9624f21b6c9112b9624ba092c0d908a614a404185310b5a462c0924209913600944a5830313221ad44224125a8de03fc47240df882e036205dc0d90a52020c44d85370e260cfc3038453082e02ea06cc529010614c42d6801d06da00541b795028177226c3bc85290a6216b41a2802506de0dcc4a589dd2db216544a185db139a41cc3198dcf20ca22b423380ba8107226c294853706da0dbc06f82090106181c48f80d9024a0cfc22989dd00fa0dc2229c89b101a554a092c89b101a278c0e488df03a655344d2833d1266057405e818081b3247c041889b01be08244768025101a0dccb6c845313c6243c4ea89e72dae049406c44539136203419f84532aa62422229c89b101a591c4158829111e22cc97989dd12864fda041c08308a6247a041c0250b4e0db41b7808288a7082406f889b101a114c4f1890f039243bcaa689a5067a24cc273c15d039611ae235970288a7082444d880d067e139c484845322bd139e01285a71136037c10488ed101a0db41b781c52c8e20ac44787bf25e624ac97680f88413009410485a706da0dbc25395608413037c012880d0a5214dc30384a704121aaa1b8c5db259d037e31686a901be00943c3889b101a0dcc1b8890b12125b642d3840d0bf207243c2890512061d448cd88f686e300941b6836f00fa0dc401283732db2103c06f889b101a27744e284e7139e07243c2875113051aa6316889b038a037c40686a912da2774877954d13420cf449784f10e291aa62fc80250b4e11a63c395510c950dc62d3958281bf037c316889b038a03b43c1862f101a1aa4979954d111a224c459882d08d2175498b955b2c6a182446d84f107d60dbc1b88e2511e3102420e48db91e25c444b1833d124d11a6406889b25e6224c416888d21260714aa680ed004a1e1c38986c3004214dc20e971104fe23cc83f88db12b61624234887a91e7008429b827f101a226c979888d212603b400a809f01925074936895b21de25da354c943125614c429b85290a7225a444d81c501da1e0c01287870d5201a43eb80f909e2424c3df8829116e590caad899f0baa499a354c025101a129435440df8c5e18b444d85390a52)) (q (ReplayFast.packedGroup 6 0x1f8c1f193911ae106c612e8cb71a9e06a42a3823b124222d499487e50fc6041c88e88ab000605cc3ac8c850d9a0fbc33d871b1e1906a60db81a9028606c40db81a905220a2c69c41b189861f2c0d884fd08561ccc3acc3e519491cce12e8d4f0a861b349b5867b0c9e194438f871b19160fbc78641b1898606c412e81a9013e060c65b803302e613f43b387590dd6353c3b081b7079e0f8c399814708822194366879d15b5219601981731b6a37446e085b7020e4e2c9a8479d84ba353c2a186cd0e3606446de44fda77a32dc26187610eb206a40d88d731ada0f94643818302e60f8c3998d710e362b0a216c4ff09fa05cc019811b26e6041c66f8d5c8857230488e8cb7000605cc0ba83e519150a46227814685171e7412e8d4f05160a4463193bd072a33b2148c25d196e353c2a2837710761f341ba84c30522116c9db9153277a4dcc1ca8d628523097465b8d4f0a8a0ddc41d87cd000605d417093731abd0a2e0d481b700d2050a12ec1b70352050c63b825d0882113c1488dc107c636f438d84c318ee0974220828b052233e488395e5199a5a4c6ce844f0ec21d6439983e5158605cc64c429185160a44655886519710a2e63b825d06f210b4220844f2d260a2c6b68da5198a36746878039052208b4990428b98ee09741bc842d051632bc6208291085632aa620cc7704ba11042278d6f1b8234446de8551045a1c6c76e8d7c851707b463b825d06f210b42278caf051510b612584a522e910ae4328c7704ba113c3ac876109861754399842b1b6a326c1ec85b923da3292215c10709f614043278d0920f622f442f842d0856131c620486598ee097422787590ec2130c2ea87332d2613fc27e8501095630fc624837d1b4a33143278ceb10ca41ea65ccc7704ba113c3ac8761098632ac2ea873305225a4c65c91072bca0f941e78c931992366c0b98ac299730974b4984c3035206c46768cf307b2060c67e8ac2995732ac657c3e304b90c5e18b8cea99570a4463b825d089e374466c864f195634142a88d092b1e05cc45e8ca310be0f646758db2995731dc12e8cd92d26368c22787590ec2130c39991072bca2b0c0ba8d80852309741f18c7704ba113c1484c69907a217c69e425d898609743e5c45b276e0b9212ec25d1a721e7601d8cb684bb1f2c660825d19d235dc0ba84c3035206c40c28c770dca31a48a99107049a16c434c85fd15861c846ca425d8f96330463b84431b16041c6b58c6906ce07748a9933d28321f0c3e48d0d0fd21f8c029822d041655ec987879d055a09746ca828501024b0c69147cb8f9631dc372844322a6506465c883b0f9a1f9c655855303ea339c65d822d195d339e99e8003020e3a4a655ccf926da32aa65cc4fb0a020ddc46c85531a0a191420e807d0b611f2e63b86e519720ddc46c851b22a65064883824d0b620b842fe8d7119b2359c3e58d16997320ec3e6883110be31dc372844309fa14041709153049a01042d89651083201fc00b83cd19ce333465c8dbf1991339e6b2811e98d331dcb498d8518d233b46c184430dca33146ce803b020e339cb498cc5007623646d19153220e09342fe85b09b075a4c6c284c31b4a116c66293b719ea358a634d6931b0a154c9b78c772d2635b426181b709fe1d9c27e822d0472343c63494190c664eb417e4ac98af616b2561c4ff0a022b0c564429189860a446c14f1da7720f3266dc52d23fd33462628a6699635974004842c851733641b381dd0eb21d84261873309fe13f4280854d19a2110466d8caf199a1c6c2b9864f05165934624428b999a12ac66493a507b20a2c6584cd18eb21d84261873319b61c6c78e8cd085170a2c2dc90dc9e3b13ec27f81b109fa3c746248c4d098e2b241f28f6c9e3b13ec280848d18830df46204f1582ea000a786c4ff09fa359c9ce8dbc9dbb0a540f887e30fc222ac45186790a3e428a642cc8526513a9e2c8859514d934a62a2803b06ed22a600187cd11510bee9ba82fa99fb33f46554cdfa73a35ba63ec0d30c1e176c8994c77835206dc0a348bb911a424c4f442918e361c7c6c0428b851622ec9d28d291a0a0a4466f48bba7c60a5c753428b994631dc64c828b095631f232bc65711753a9e67984ab19f13a5600b807e9173072445c4e9382ea35f26b0d3b71ac13a061a784fb0f161c142be4e5f81a6496a711c7530eba5322710c68f0dd93876a44820f296207ec0fe89190dbb18a44da46ad8d5a5242178c6dd29f60bf43a982f09c2717a42fa853e97db17b42ff8994840f2f246098b2d040e2fb2165c6510a921c742dc8679117a429440382ca8f4b153c38d87a511b134ae05292bc9a331acc3764d07818e3db2603c1cb2c1d27a60e380f693cf1e0431c49e581a227324f1cd75213a4d1a4f0c7cf2c9125ee415885d12f5277e1c98e9493bb018ca0149db933a060a4ecc09b0ba209fa4ebc1cb22aa06024eac0e7004d274e19e927c937b26f413793810a7d137e26f815f2e05274602d8370939f05540e196b8939b071c8d140678a6615ec2bc8067004d0dbe2d0836f0e0e05aa4e5ca8b153a2abca4f8ab09393126487c49c78c9627163b287570dd5062e29f818b0b51068e26a84950a2a068c95b49c3a37a51fa2bec57d2c3d005600a8c0693830054b7e467d802a19f24dfc0152b2526f600a954493770054b4e49b5802a) (ReplayFast.packedGroup 6 0x78497c83bb089e11241ab8e7106d2021c0f18fd51f6e3f341b68f791f1611841768a9e83c7396475c8f43000600cc0f18105114d0eee1b883e507c623141f088d5083a1924320876700b2015485887630ab250fc00c8057079e32ec2d7857710ca0b940f0c059003242a46318321054d048e09184630ece0a141f183e51cea2fc4768412388c60dc446283e111aa1074317864900b2015485887670ec657941428641079e0f8c1f280570032005ca1f8559124a0d5c65c85af2ca215ac2bb886507762fc40918449054e0a0c31d8e6f1cda0db473484ab08c22b12091d6512d7e16dc1b4805900ae006400b8457087a18ec14182ff18c607840ef8e77024639820f0ce4f1ca639740f0812287770f9471c96512d7e16dc14283e307c20f9400c801707761124153828306423b249a88851107a218c4508dbf0a321c8476a43bb810e16dc22b843d09520eec41e88a112923b4a492c463118a0f8446a841d0c5e1d9c14283e5089e11046628ec9124a3b4a662c44117e233144928e6c998b113c73b4bf1810e05cc01993ba88c70f3c5f8846308823efa231ccc517e20dc446283e111aa1074324805900aa42c43b387632bca19041e783e307ca015c00c8017287e15641ab8cb90b5e5afc2bb84630c761bcc21e90691dca41ac74b9029188e05cc3908ad488c759442314cc587c20f3c7e14cc18e0e12fa5f8c3e1079e0f8c1f2943f17e23b9c83790591d32041c9c180331e42047c3e1885f205a4134838844f05c241b49928fea97e30f3c1f28c9317e239aa649c3cf1d8d24962a4871b124a25225f8cbf1079e0f8c7e34bf182e6231400187c711460dc43e1885f07c2235420e862f0c92016402a90b10ece1d8c14283cf07c60f9400b943f129214643909031089e0a9c5f8869319252fc62968865050640ac80f8321264a3fa23b1c3e307ca015c00b8559034e1d8ca0f8bf1054d048e3288122996331e40ef8d511a7e35146ab85211a851d9e46283e111aa107431783cf07c60f948838cb119c231fc6a88d3f219e15343b34cb1918a0f8446a841d0c8219241e7837100ae0064a1f8cb1197723cc2528cb9a83e1a4c0d084571c4612fc561843c996323141b8805900aa0f8446a841d216219241af910707c60f9400b80692ca209fc841818906da2a0c4f68a7114fe29dc24986aa97e316bcb288865069e0a0a46ac4152e3616c2462c07506e120761b3881c917b041c0b9803318d21f0c09048978c9e33aa339cf051df23c0c7748eff1df6077c29045dd8c764e72091c5490e36225c44a88a3117a177409186728a4315242db83690956193c44b8521109e218c658481d8c9e152404380330b6e2072438c1072705043e22b8147021e10f40d5894b078e12fa40bc3c709750dc61b888170d2610642d8485997e2520a40bc3710086184c299857b0a5e074c40b85b12d82507c7118c9b129604b48a4970a902f10641b847dd82ca18560b080268c270dc42ac88d4887310e422b447f8ab211fc02183cf081e1024073807e88ff187ca764357acaa5894649431188fe47ba179c61128fd0426351877f10b21f54907830502561854309887110d2205c41688c505e60d5c96b86d90ca20424188858d0fb932de0d2921e995f0d4409881ba99571e3c2d3919a81b7038c06d841c994b1df40e380712de9328e0e980dd0375326e252869302920ba488386ee9933269482d42f1859a0bc21e2c42f0789324e2ac85ae99171554af147d589f20d24248812b0faa483a643c1d72c450186030805d0375321602096ca9907025c0dd4c778df20cecb4742b98572549a4eec64904b902a605489dc8afb02a42be418b8152062a298c0a90a6114de05485368b8302a42e04c7581525c02395c0a90e55178605485e098e702a4a854c63815248da624c0a92c393106054950e958702a4b254659815219624acc0a92c4122d6054914c90cb02a4a0b46f381521bca41ac0a924c11f2e05492ca8f3b02a496a476f8152498a280c0a9228913fe05490c289f702a44ac442d815242d2145c0a921d10976054876e837702a40dd41a9932a1bb2091c62f28d102a6091828b085a454c0548285220e339464182971aa9048e12e8d4f0a0213fc8a9939b072a32dc63b81231a92113421f8da5194e3672054cc77024635240d4828b015213ec1e88db28d4f193c40e44fb98ee06a46ad825d085a31dc0d4828b015213ec8958837115620ec3e680370a96048c6a486a70a3e16e433c871d087e425c08f81071af91a9e12e842d18ee06a414580a909f644ac41a88a30246352485183d11af513ee0918d4907a2324a054c42d09f616dc0548c73194a097486388351146428c64540a984ba516c05444fb885a09746518cd91ba202a494390c68153097404380370246352427d8501015203b420e83e70c5e4e5c6aa447188421a9c238425d84ba34e23b3c29721c24362053c1710526029a3b0c52f0a4e16b22d5c5270b551d6632882ed285242b49b5473386122aaa27ed4c70a7d10b609183e91a9110ae0b88c748517048c1f38d4884bb048c1f08d48836f20c4a1141b1803e0a020d4c123089a3522091ccb704ba06c40918d4f035208c42a3942526521f94081911d27d2339a0d8c25d1a9e06a42a384c3036234c411d8cb7116a116c9b78d60836306a465b81b11ae60f94643842d0f92))) (q (q (ReplayFast.packedGroup 6 0x399414b8fa082af3b3c0ab8ec49c9f00ec7564e498a9a5652723c3e72e35385669e82fc9ba334f49044dc1a20e4cda6ded1070291063ea2a837d031e48ca6dac77d22de4bc26adc6591ab536ce2e9853e9b4b025c1404da38866120a6cec5551b01316e2ad91008db31dec36c498d8efa1dcc62d40b9817202c44c64c578a9e154ca9b8f2a812302442044acd98ae132c2628acc9b371d943ab86ec9b2b1c2438689a89b1715e4b2a4d61869e0974145c28b1ac136162e989a49afb1d746be46b78f121adc12e4d838f124e9a559c4cb156536062e086069afb174c69e4d7ba672116a6bbc7890c9535ce358822892c3161c29f46b78afa0e3c35b8960938f1e3c4e3406180c208826b8cd3d04b935be34786ea9adb0174113499f802e267a6b5c6212a020d4c3c7899504b9359e28082269acb09742808d3d044d358e2e18d618e1214fa4cfc00f133d357e93286bb0a7d23466ae88d093bf277c74583991d1d0b5e4a582d693bf0e7c4ef4d5d9aba3c4c1cc8f169abb0e7c1c98f1e9ab72b0c22d4d558cfa27126a7c4ed07e135262be838c9a7b1af435c853e9a731c1c698c9a3097d17362e6825c9a470fa422a4d1787d21172688c3e908b5343e360825c9a1b5b7415e4d098b8e14fa682d6df0a4a440267ec47704b933e6206838c8623266c39c406380c60c42679c09301d533b655b833717f533366668ced207a1b3c8194ced8d9a1b4481a4ceb8d9a4072674cce920360e6480a4ce987260e7c8134ce79ece3d8c1ca8f6499cb0e5483386cd2005337e251814699b355940a349dd932a1baa010c02113ba4052666cff71fea1b2c7f844fd865a1c3427e4cc9992a1d744224cc5811a03221b3c36706d2407a65dc9c5262132e60d681a503012afe2b093cc931354043c489890c95294e55f8a528e831d047424c97840a31e441a82f70b8214fa64ac68d0f0e1cd213ac27509fb54040fe84fc933f00644cf4c75892e4a22634c1ad034a0612562c75d0ea61baa0bfc17f02fa06ea55fc33f2a3d294e4f9834314912936a17833d067e29ba4eed027074638524a4c68705d113ee4ca84fa914f252c63a47e98e5a1962321c63d0c851d063668e888e331a3c4e24673a7261bbc2ae89948cc7050409f81ba8c8754042ce85550c861dbc29f446385a6009a214c99d03750dc638d87211f450b7673783991cd1014e30791cc809b013403e804d00a6169c1f0971b0839014e1f28052841b0d3c1698c41004d043e4a590d480a7043c9898429041a013408795010b3a1564021805306a643d431090b1136a06b40d281b30126258c2208499022e0dc4231853505ba0a02231c53f0b9e27721b8c663059e1b020f7cb5516fe287c3558b9a80a7043c20a83cf07c20dc4214820d009a0f8c03e862f0456441ca1f806903de420c472825900a6118c5238c291782304c0e392212119118e23181c5255603e43dd909321fa20a4b0491df0e820acc5eb4463945e293455f8a5280a70f8c026822b041a441c029842906e250fc23192dd0d9e420422486730e31118e227844108c619ce339871688c34fcc98741efa20e07bc4a494af234a082e22482e883df113c22084630c261184470820a83bb28545098305143d043e1f285590b520f8c026822b041a441c029842906e250fc021807d07c20f3c20e8a9f261a46cc0eb8753021e19b422487170e3219cc0f781dc8e333be477f8efb117a390238bcfdf1f8e39d445e8fd08ce7153414b9329020e39b232bc9a30979177e95694ae8bbb1c1c25c420d8ce60832177c5dd267108361f28ac4841731a47508ea31d3e229c72441ef807207bc3f2911d27d5077601c81ef0fc2228c3ef87e903ba32e46348ea11d3e3a4472b8c95192e0da49a7854d0b6e15cc105820d0e321c5c2ef88950c220bb41778656997300e40f787e50f6e4474a1581731f991a9e1b486a698d33a5c7238e9b020e15349944ac587c60aaa54fc4a3083921c609888c48c27184c7ef8eff10e23f32309cbf102e63f1c7df86131df125267378fd517e23f02492d33f03dd23163fd82ff0aee16a2453c71b2af1228683e8fba80a7014c115804c8ecf3e2c0b98e6280a70f3c33983e100a60dc47788f8507c600e47c58f8f0e360f94811934e8ec71544a1246a7810e16dc2a486a680a7014c339c24d0099014e21483cf00a5184e083938c885301642bd824b0c25014e1b8943f07c23e4422483e507c63e147788e6300a60fd68118f8e80a7021c01c805320164044083817318d252ea029c087007207742a685b726aa1f7c3f2883d0f6e597405681731ffe3d1c80380530ae60fd2004c83d10be5974004842886e3013403e83708ad70f2401344639dee3ba42b9867286e3118c20a837088c70134115824d079e0f8c1f2841d0c5e3ab471c8ed107763b1a230cfc91cee3f9c1ddc2970b6e5a5a1b8c04d09ca5404126943f0ab2128c98691b303ae5c6c1f283e3079e1d4c4b185a90102007c94f852f087a3ab47668e391da23b1c76490cf09560dbe2db90c8821f14bca80810e86b73bdc7ab82891cd1006e00c801b002e166c1b74357ad8216bc2bb90a883c716e484d41e1ab820d6a091cb9117122d5c5ce892d16cd01361e783e307c20f941b8805900ae015400c804d287e156446288d5083a192485886410ece57943b18463197616bc2bb88650246) (ReplayFast.packedGroup 6 0xc02887d6e314194436315873d01d25832885c8650a7d43fea2f83892816160417f4dd78c56375a72dc6b3071d33e620c80d719f1375e07482c2846f08dc6eb823f0466396a3d6c57b0f5943e622c845d09ba4e7287bc25d0afa1b02879cfaf1f260a647334e558b961a3a6edc5652201172e2e585cf085908de73e8ddb046e395264acc950eba4c0a877c10d05bd43a60b580a88cf70c7c0b546758cf6146c33a50e1898a4bdc4e68887032e21cc8d550c98d624322241d289090343043f684810906160ca3150df8d664e4a86ec5db0c694326357866684e70ca419582730c292aa68038aa92192164c861d0c317fa0cec6184ea78a6a3a9a827d04f1b223c9a85fd0bf071d436e61784c5184143268038aa90b262aaa4b0c629058609ac69e8960a1872aac55c4e3d9c7a07da85fc7f70af942d639687291ae142b630295eaa14b07ac4ce4e218d261172676c7651af904360868e2096e32dc467695a09abb18742c3425f9aba097a84ec7912d5d426e1f3845aa0cf1da43ad86ea9ef7419c7bd46078aba17043948606a0d30e4c77b45cdab3a3f922e4c7870dd50c062e485cc85b70b6c1805001a0d200ec01b8e389ff718a4adc4ff99ff23fec1c990009ff30e641cf8ff89c7b00f471e50678b2e419c6164f7ba0ce2c82796c78713b935c61a88d708a733cb47d68fe51d9e14e47bd5097863e4da416f506384d6418a848d1b722721cf2796c2351e5a3ccc75b85391e81423e29685250b5941fe1c98f829c7b00d401c8e3c91a33644468507da6b65a0c89f507789ca11722d5c52f0b5510d621a85dca0e73e4c7cd83931f2941c60f48115267209b4013506f834e0602753c5270c0d24264848a5895af3a9c56b859714d541b699c82e49fb756b47ed8f8d0d963e42484caeb15e22424570506b8c520b02834ce6700663b0a7f7cfef1fea0e547f650678b2a164459150658fee14024e0c23b2b3d0afe10d89c081bb4c6c02c931901ba0afa831c21b0a7d41867c38e631f0a3e2c45e8ebea0b334f44c949c1856e2702828d50113261ae435e85eb10d923461ba88d0959b140c5664cbb8b4e32ea4e7c4c7139d07360d281cc802b540400a49c1aa0227024d0d501134119963bd8664936b4c544da4fff806e4cba4c1c6bf1305241e29a890692b754044ad47098e123ffa80bd0171a5d384e14d94f0931b1dec4c64d0583864432651c29b1a090f1638583c488ff11fc0264abf853a2afa40bc167102d0b661a98ca2826b04d416c4667aa02384a191c6670645411e2f985e72087540429f4501840a1402820c02d2611313e3bd8c4ea06b1decb5e4349869253fa4b3d4d312cd40ce866821b12e140c67b38b7e97232e445bc502b9dea3ebc14b8e66a0533ab476882971c71408e0e59163021d36cea808db2a0433ccc1168ef49d2b004474a501f8c82192432a501daa5a1ddc61842fd85fa534c4a74e159c2a079c17c4993a9a6264a138c2710549388608881ba90b3216459749ab8b361e3c4d58e20a02b0a8480a9364a02f31e41168ce0a02b0c84171500995720c1c54e49cb9e6208d47cf492dabba24b44e5833b0eee070c5d6875117ed401e8049006961f2c3c58183051629402e0e0953f28ba1a8c5835009aa5e0d041998b16a00f29bcaf08a60a0070b4c1934fff85aa0ca27fec5350b9e3a5c12e413b827612126d9c95f1b653a3e4cc8e8e9fef29941a08b349fe311543ce93ce896b12d422e484591e604cc24f943f029511a62d39395108a11a27f5d6570af2517c1c44e538f12081463c81e71ca5357e6af825c93771e3c4dd4909867624227f4c4ed1f971e2439c4e179c2e2dea787cf0f1b22405a7b5cef31b223e4a7b4cfa91b223bf25b4c33b16d13d9e541834117452dd61998b749ecb1c147474f6381b22e6a70bd49d17392e4653d8341172137c66f88e1704663d2a6f8c23f046a37c26c2c75d1b09177e24585de9e8f32bc04c896896cb56645bf830316c9265e1a78f46908b265c35888449eaf186c30e87189ea34fd47a8450198f214027a8d4dd12bd3d1e3ee86629e8b268c25d4f43ab4a569a79cc1ab013a253a191c32302220b7a260c70f09813cbe0b381650e213cae16f82e2925b30545f58c1d125a2f0a794cbef1fb938061d28e009e431afc09e94d3296e14fa5f7ce09073a3eda42cc859092612345f783031835368e35d8586826f04dc6d14f079e8a3c1c1188ffa9dd708d411d8eea898312fc21f84c0829b05346ff4f1f9cce3bd41448f549e2729b452e830514c13c36291852d29ee080a77cc6eb089e1bc2776c09913460f32774c02d03212ffe4a58146955b173c13e4aa597fe2ab4552833915753b9e7bf8ef1052a3e3a772c78f137621b432586eb1dbb186c3474b0d961a2c941828b489dab0e8c7064eb99f3e37f41d18f929d473d447c7828f1efd3a7e7318f8f05323dfa74dd07f2ad644d274cd56d1f5d228645092cf2ada0e5cac644b5896a116274bc5770d810386070827c955b0cc419f8aac9d27399c1468f5497ff0cf41a1833717fd3a4669a8c6707463532729c2171ca53a3e3c487349d17346c1478d509d1339cc1468f5c9cc339cc73383951cd1397673982991fc539666f48ef7072e3bd272bcf011dee0e5477a42879a360a1c6704361a58e0d84149828d1dd9394e2f385f312ae35c2472c8e51de6)) (q (ReplayFast.packedGroup 6 0x2d860af84ba91e30f4c4784adf8eba1d946af4979838e48f24a0c75d0eca1da46af493f9e223abc0b98e4291430b343e9875d065117d65c48b77066a2daa0d8c5cf064206c46314021804215ae25281488043468c010406795423c4a010c0210bf2019a260c7892e1d10465a7921716ed019e0338989004108de43690a8840f05a4260402180ce09549898021083210442fe886d0292105420690a9091624fc10395a91e262c346828893105a221c42b82852b0649241bd82a70ad6099cb75420784aa08dcac1837b2b562a840e182a7230a2fac0bb82670a0e22344499093105a17d44a08071194a444c10345f586120c0c9248bf28823105403382550292122c989802108325404ad184110bea17a41f391c71c6a1bf44bc8adf11422c3237ec36d1541104603393132b460954010886d215238d420886fc95434024184830315411c8e3918e1695bf293471a4a5fa17e005c00c90e892f338d488780a51e25256652484cb13e525065248a2513e628f410496ee8e471c8c615834315691c8e19f833d15a91c3e0e38d2a8dfb10640a48f13221e2b7c586848b0686029445044119bea08dc14c8df080430fac01087890e1e019ca8089790c95008699b91552626019c12a81490916027c20c86fd1c2657b4436832d215225045f58b0d1e26401c587815300421c8c20895a8928356bc8038e108dfb32dc989806704aa0524245809f083245f449f90b110da42a45868f130dfa1054ad446fda21e06fc6828893105a223484992490df9104691787950822256249fc0672b451c3e0338255266e106406b80670e1e1e2420695ed1a92560a387d3130292122c20c809f00ce1054206870f10da42a4ad1916f161a2934450cf13221e56a41048d2b032e1c8a387c06722fa44042918cf92b051bf657a924514010c4637e89ce82471df48b6877d0da5019e091950100ce02ce05989d680cf048c1d9814900ce42a42bb83108ad72504317893e80cf4cdc324864502460ecc0a4831110ca1bd42b58cb721624554245965126261904a80849909461c3c17182e503fe19b434c844300ce4de45f58f132b52401cb478b0c8e1f1c3c8368c63003e0a0c15188a1054d1c3e190870f05460a9c9ce88a185c234422b5c123076605248f783118b5e473c10ac55b05d1019e4a5811700cd048e8d1812283f72dec5cd830516c1048e32486452626478465b90b1062222842ad93370c82540452f8db50b3a07ec29f8123245e075c3f78143042a3ff44c342158292126489041238c8a4c4c8f08cb721620c4432488a11b6a16742ad95010246255ca2241238c8a4c4c8f08cb721620c447f58149266e1924450855b0c82297c6da90c3259e483420690012a02167429f85b503f645542c4862f21ee13f409190a9123208542b58d7c82474c4c70b91650efa122c20c862f03ba526444588c723964df424c8fb10e3a048a8e5c66d261612645c850f7a00216d44ec83f1089a43dca2f8b9126fa3ec47d28fa71cce1c742a4837d213d43de24c8ffca18710342ce92049fd71924322931323c232dc85883111142156c99b864114be54046da859d0a7e052474d85cf2186097423b90f722e20b347f550c3a1e6483496782991cd23c361cb8dd89b6b156c1ab85af1c6a3c3474d48a1849e2282553c1d70fdd228647282e91c6a155c1ab43118832035c322840d0ffe0f5420a91bf07d2027c65b90b10292122c99b91e12626190432485891142156c62d8e130b3a0c4452f90c31b661d7485482df05ca19b424c920d23962a9c552916517221a8c6da520d9bfa47de7c983971f292286410824f2ca246244508e3522de42a49c08356a3eb255c39a51e1a3c219148fa859d23ed481624c8388a3ef052424593131d7e47dcab484790286075c7318f7f1d3e05c453b80d914fd47de67c9568a3eb156c2d791ef8af255a28f0c14910423bc475f8f81023a3e1cab48475081a5a2a8d1c1cb2a02468a8e9c8f914e5472e52981dc97d72fac8c251c79a7a42a230bc61716352fae5558733060e40249bd8beaa2434cdc52f9120816703040598c839296450a049c093190546fe0099446a37b030c05a894aa34725940a151958d9a150c774439187160e44a3a48f58e3623d2188d5010621266e4cd90e2a32354047724e5b8d62396a8a2c3212289463688994e701f11abe35886aea3172bac06c8ae2a3134f944ec83f0a30f3e8c7d0871b1f39461679882331bf9460e24b8d5b255146067048fb7072e3eaa8bfce73074637628bdc3a31ea9024604580909fd7517c7f5838f080e0ffc00b9401244e35f247ac8f511b145de50089eb0682283a8b9c03726f944a62dc937c9e7306cc79c4a5f906a196417247f58fea44a212dca5b04b6297a8b7caeb13f22b9452c92bf15e125f6172810d12f92fd619c833f17e941b6221906ca1a32b8caa98aea91eb434447a51678992314a8b0c44d05d133462658cd0a2bb113439a4463a292118c1944695860a2bca341c6830d2a14fa87fc40d21fd012e062804aa2a718844da514d8b6e1eaa861d501069e35843ae8db3106a0ca2555caab218538d65b28e34a29716545cf51458b9e1c4287fd65721fd38661d28e1880c7018c2044adf95d62bbc57186d715bd44d61e98986a26715e42044e5583d239520a5c1a7036a052a357c75d0d5e36ca890c53f1d2e) (q (ReplayFast.packedGroup 6 0x482c09f807d2a02074c15582a7040202ac1a8896d012e37441358ac68157037415382ab0402076420c84a5241601e4a808075132e04fc25180b10156113434386990f3607ac70e96fa83d701f498d931909fe25b4135871081570374153825903a6076420c84a5241601f42d880792a0201d44cb813f0946126424580b105ca07ac856879b0156158c4e58aa90855158e98d95db19f1037620c84a5241601f42d880792a0201d44cb84a3091603742ea95b305d2157434c93cd2bf200541b091ff1e9e242206ec419094a482c03e85b1027e1264a8080b103a603741a8896d0ac6321417281eb012e3a6c4c3842b9d9e3eb47398fe31f9e10ac7cf456381ba482ca8080b122c20b8c62383f081bb1064252920b00fa16c403c950100ea265c09f84a30932122c05881d303b203742b18c8504060b94291852705be4d2469d810c8ac716c44728f4f1c6a158a626c55d0d323132687cd7b05c90f1e26e83c707e1336e2d89560992f43e41734987930e50b2587c22d1e99261ea26914a928707ac22d47d7889a0b9a303d2890586375ca9042d982260b6225bc75d0ea6181a16cc099096e3c72058c2d9017a0b6448081d305b2239c03c80750162112c3eb89da91cf050c0a4844b28110b66473807900fa0b644a18567017e080a16cc8e706f201f44a180790406079403a80b103a60f841e782d924fe051c22b898720e20b9216cc3cf07c2239c07e83e300fa0de403c8943040642b40ec81e508320b6403a81d3094a11044cb8b0f192e0a9c04b91a28157401c0554c9781620b92623c2cf192d2c3e09f935712d92b1e8b88cdb1c2902ae20c80ab161e2c340338c091d5d025e1a88caf021a025a4b4d39b286a1aecb79494381620ba2473c3e50201094e9448252905f3d9c19f833d15b519ee705839b1f71025e04b867a8e174c1489c82810e1612e240bc5912c4d158e05591e52b4a036458d8b231ef64f1a055c0ab0ac652e4add40ab8ac656944178f7b01562c8a2b1cb4114d22c7c59f8591201510de5778aeb0926434216cc5591a1d07ae99d81ea81bb01f498c914701ba0b642968da483d707ac9ce81d3086e239c4b440b188a2113c05880bd180d02c620c8563089e052403e8d0f082e074c0a3813100f2114422486932a02252c0588699102e0b8c64281d926f210641e791a2902f158c0a4841900fa343c1709307029201e40e981472a02252c40b80b1026204cc03e8419158e250c5678c471d5e019c2658a1906122c32623ce3b15ae4032563cc471fa9250e0998943158e205c4a54d0fabc611fa62cca7d18b13136a6c95f91a1d311e1f195c311ca52ba563cacf188e12446268ac718892c1ea958ab8815714349e3888b160e231c05551ef8366045c4ea4d6d8eee143258bca41148613145244ab386620cfc58b4a199566546a1a4c34913d9114e2298ef50a8e3eb2219d5c91e0104ee00f843302750a1e1438d32942f083c95142bda37235b415e43499426286450d8a170692287a8f0c08b01d505660ac845a986b13cc27b84f91869472e26e929ea3870e647ca51a386da43dc0338aa91f19087e10f89668c2b07348dc4327864e4de430a509782a60c72835c2b719e513f61f383d309750b2616484fc98fb1dd463e50339282530a7a3c097212d3876a80906a9b0b540470e42cb851e0b2a29ec7810a792fce3138bf2931b140c4c649bb8ef25912299c533137534260f48d088213124408442618e8a098229dc78125650b5e29d82d69adf1d946c24c9783a63d1a27ec6b51add08360f5820c84eb09d427e49bd83d6325a3dcc7b91379272e4e58f7e9fe740cca2f4eafab5656a2687cea72bde1e6c68748958c16183444a4e799676131c5a04c59973a2e4c2648a7e95a722ac33a429385263bd2567cc5915a62b6c2628ace9c773b5c0bb81751c75249601a892485273e4c1498e66802b57e475380148e831d0473c4c599d5e132c2638c5882b306140ac815f08793b5e76b8ff302e639e28c9d5b928f5406e53b8a7f150224cc4f64ceb99d6406a8c2c1b104b945fe16989b4a2fb14bc35c8138a2df24348b6c629214125063aa8940a2cf000c4add1930ce916ae8b585ab12b544860e394a69ac7358c1964985826234f44c24a3b86120c1c51949f1aa9227c451d833313ed43de7328ec11f2e3e7445e8f989afb1fb439e8d7ca1d33ef41ce8e0e99d3378c767839d1d8909a61088268972f33a45cb50378a221e6a3b5c76b081140668129037072a4062788d01905f63c42861ceff10b63eaa792c85b1e4942fe0688714a0db3ef4b0c8e0ea0cb45fc73350099be24d4a7d2d57f1f4a0e84b274fa59bfe0e6c7d24ffd9d5a36447614df1a36e37c2072d61301ca03a41c5432f92b60cbc15d4febabe63f726f8cdf12cae148ca334f1386662eba4d2c9a525593126394872d18910aee48682ba9d5f459c62e4e5183861432721cb491682132c5364e179be24f5245dc8bb0a093786018803b1bc138461e9873c9beb05c47284df1a36e595c4ad960105750b6eb9682da9b6b243485042db92b60aec0d982db1219368e2c88635287a1b626bed3d50442088c02e84089a9313bcaf24d2b8b2258a24c6c98d0eee1e0462f49d581c6275267cc10d18c52fce1c18da28e6f255c39b4beba0ca08925c4d1c3168d2b7e09984850eaa2b7a5b5c5930c69) (ReplayFast.packedGroup 6 0x19945388a790cde19c450b8c9b150601d44f681c7290a2234849888b1086245c4898a5900e248c407a949b112a06da329c83106ed14ee03a89ed038e245c489853b0df6083c53842f185e225bc3758a748c47326c541807513da071ca42888b118e194c53d893b060a188a375c86f068d194e64d8a8300ea27b40e394850266222c46384991206435c53b4623a60e29da30dca7700ea27b4542880f0fa629d22f9d08d14e113a62748a830c36124c2f9461b8c3617ce53f85f3082a2a0230dc5f315021884538861f14f210644f684e9150618243b2877d25e24f444458887118e43f442b8571242e4c4c102839d14ee42a48e945f389d22a0c304876528fe22dc447885d00ea27b432996150f3229ec1bd92ad28ae122cb168a7e89d318242f98a7f0c362a0403a81d7094e27b43118a7901a613a454287751e32162442286392c0a29ea311c5f3081629fa30dc5f3082a29fa2f9c91500ea27b40e3862309861bac540861f0c36188430e8a7914e217cc54287770ea21c6453d903f132117ce30e861b0ebe1d5c33e962b0be618f44ee46eb8eca590431184a50c1201d44f681c714fa245478c8d9b0b1215d48f3868f091a0f1453d462380ea27b43ab86090eca24544718a812742162478c86eb093e29ecb6b8a790c4e188c34748e391c61e146db8a7691c701d44f6861f14f2034c3108a71038e18243b28751281e29ec1bd94aa913b1e048e48c4e8ca729e43158a7101a2187c54086090ca6227453f46538c5629c430f8a810c121d94a9d8a7b092251fc2c886531162081446390a914e623e488c8a76913b071c918486f8c2229c240ac8150f02523240acb3f0ef62d02132c5b904c91f665a18b1114d21ba63ec92488d531a4c6cd434b9f02216c77842c99f62216c7824253a64e094a0cad09501e904e620c81392322283209cc13908321054504931324ae280209cc86d083204e4502849902661b0c20a8a092626443c90492af059a466c30a89ff21aa1e2412c89eb1812283a09cc41508320b245068a090efa04e450787892626192c8cd8a010c3e27ec0e48751140504e620c8139081a280a09cc41914120b2438981392d22280422f86a91256224c416835913f2221c42b888b10d628340e484f710da4844a2889051db627f40cd81950e8e1f4c94789fe859310643c7864b0c3e280c8cd89fb0c3614cc4369501059227f4a4f848b0d1e1ba2164c61b0f1e0b2209cc4190c4227ec1a587570c12283caf6886f102a27aca49813890df10644378a0c902b2834351877309ee205444e86f913fe42240ae8a0d29ae27f4887832b0256505209cc419141a1a8c50087790c4227ec1a5861f1406187430484f710da25ec471889d221e1be4a4b813892f71064437c61f14061824437885d1209238e4bd88e29db74c4c4c484192bda3b6ca6a91769db7106406383e91f9645da28ac017002201fe03a807e8347135421781a30a2a1d74a454ed5849209340104e7d806a07ca73cc4f1031135f61e98d7c9c53004c00c807e94272d2c5ad86ab142503ae02a80ea99f30e8467c4e0187c6560a6d2c1ad23dd358e1c1903299f30e4c71446178c2e2c12408c71b0cea20448574c5f8b2a317a66dcfb11c1e0e8c7f2466b8eaa19aa626c77d1899330676a8fae98af173c13f4c4d8f022e7a623c74b28850406afc93cd020120be4178c3106862ae25f5c01f05a64f625c0ca7f2aa629da5b4cf6316fd19ee33d83991c012c0ea628b7c88af115c1f08458958f249cafc8cc086e31c7c1b88fe695533f7c38e8fe0906b20d48a2825c87b70f6c7614a5f96d22e024cbc5490a823f92330c5b91eb110ee21d87f688f711ec2c086610d811cd63ab875f0e6904b6096814692db15348f59354928709b415049079cf229b2433c2ed1605158e1f295828a3b1fb4ac144b5acae560a23ecc571e35074e43390bc820354046b140bd8dca16c203ec30516ed01e6086831f18c501d605e80ff017a01d40e9807d00f2268205ec101017a01f205cc7550eba4574935407d80fa03fc05c442ba0f210ac82a854920a510ae2a0854320ad0f6e76783a31bc50f1e2a4851c817301f4a8080b883d750c4ac140fd8932571a06ec4c7250102c6944958281575ba41c4407d80fa06cc07e9178814f4d9416982e280fb074c055927f014e482c03e80790156540405881d3028e06d409681331296037434381eb078e0b7c171969522690f1e136953327320f6c7f841eba41601f40539307016202ac0e98147025a04cca8080791296037434986990d0e06d40f582e126f2105c20c879b0b620f1c52f956083d70aa4171826d05bd037625a82e52292241c16f40a78156074cae380ab03a649fc98380ab014e105c905807d00f256cc0e9841919360ba40a381b51899029e05581d324fe482c03e8079015602c40e98419014e32141018c9b08b2148c0a3847d19b5029e983920b00fa01e405595010162074c20c80ed11ca326c0a385b1130e38d44a586891e1239f476d8ff50102029a055d5010832126425184a5241601d403c807d027e265c06e81d9015607ac1a8947712da0f9c215855d0d321e6c2f889bf238e086c5f5442b8162250c17241eb8156076490580792a0201f403a8997094a07ac22684430d3210642d883d3234507ae055920b00f2540403a899701620f9c68740ab81ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275226cc70309b12b4e3c886f1213a35ca566c4cb248618f460488890baa09643e7972f054903ce0fc80f29567075c9484aa98946258a542c09304fd2a0e2ac8433009a0f3c4f64a81aa02276a33dc67b1f6929feaff825694f738ec76b8e7b02e23b6253cc57b0765255e2ff89571abd276e0e589da93cf03e489389e694ef2dec5ce86e916dd28465878f1681e31e0c07849e9a63a27a2473c1cb11cd1e5e2ad879692db01d44fc436f80ea284214bc08726aa0dbc2db8297065e13244b64a75808601fa539c5e10291267e4cf807e94e30f4439e4433881a01321adcf1f08660e541ad4a5984a21404aa04a17adb63c9a17ac18905e9280e7d582fb1dfd26f686689bd28bd27fe0c480ae8e6f2b34ae945a78b4e1b9c2cf8737122527b6a6691330b510dc68c38371155127767ce8f79061e3d6a4e8cf9b1f260e7c7cf4625a78636fa30dc6250c35264e3c786ec93234594699497b9dfe39c414b8fde92df14fc4b2c217238d24f601b93dc927705d4494c03b19fd09ce2ae82731891244e2aa95f9122616a248fd50112c903060e595012332458c060894a922f54048de4915810e4cc2489c6e70dbe3672486ceeb1e0d24166758fec8edf54043ee876e92071f7489d48f99432575a45cc60f1171238e9c08d3c913f2acca1d489d85a245f244cc64f0ced22463bf83091c3521eea80868d1d1d17ce2f98cc890df424c84642898efa124c0389224810b15341448035010a1f840fb484592ca5a22409d0c715a620da3f4cf3919da0bfa3cbc249159104f609e90088ea315e439ac55726cd1c660b880ae8dd716c48ba80208dbb01d4afa46d584961b1e02c88848d73016403f447f93a211fa321d0b9000502b60b9832e810b021484c87b311463374056833b1ae9026604c86628c7b1be419d91fa8c47021ca10926924a5186e380921a8c33475488b46078e6a35da2f9d5010f0e167c2d291f489131d5424445e7835e41ba29dc77f0da913a6303873c88d31864a5640ff807e03fc45a43638e7a375c3158cfd25110d86205913e868b56d41bb432f806a4d3473e43138f2e466a031c1b300c50bd61b0836d015d0bce4ea89930eca5be420442f1838e4232158c55f0aba09d61f3845c84e71e242ab87290bce18f43f4910a831701d4020824d2be9053e2b09501031634343ab875f0c52053c34287ea84873e2c75f8e631f023dbc4698f908317062c0208561196e4554a638e1c83171584a80818b0c52053c34282d505c9062e4da8561065e2facad98561065e171c4da8161227a2afc16081b3034a0064a80827304ea190c3ae858719b203920a7c62129b102be1218a8305e229dc05782b1029e3e341828a7324fe075c0c5414f84862a0c0a7859115010ac61788a77056201d44f6814f150216248d88a7904861e0c057814905e6478cb4280d106250bce1788a77056201d44f6814f150216248d88a7904862a0c184830514b229cc50b963b14e1090e0a78a8105e229dc05782b100ea27b412182f314b20bd453c83450b1258ec538814904964a8a17ac3632361090e0a78a8105e229dc3c1807513da0ac412188df14f1090e03a89ed05e229dc0e2814f1502557c41587bf056217cc41387f1015e0bd452c92a3040a090c1b1c5891b550bd603a89ed05620bc453b814f15021e0c8f1819b038a557c41587bf0be6209c409962f14e60d142c481250e960bd410292a2868b02bc6d54313a54629c20a7c41514fe326c0a78a8285e70bc453b8c9b06122a0a178d46b029e446453f42b180d20524057c48b094602bc53f418b94fe053e24980ae82530c1440b891e815f053c5408129031629cc03a89ed038e02bc5428d6d112620b40a78a8109d2224406c8a59060a2a0c98890c90b4e1e3c25286f0831701d44f681c7015e2a146b68893105a062c1588a830d6a186a158c18b14ee01d44f681c7015e2a146b68893105a221c87e814f15025acc52c81b714e203444078a7511421bec12c8205056106de107892912320d8c03d890c8317053c9898a80815f053c54080af02534c4c53b40af831602bc52c80d9061204a4541418b815e2964539924114ee0c0c06c40af829e2a049898a7701b224ac44690931116231c3c4807513da071c274891508d22a0c1828a7306a251dc0578a7110f601a40c5864b1ca609520c5c7890b1216742d1818b208e47d434e866d024502be2348a83262629dc0578589060a361453940afa62629dc3c484e9122a23e4539820f015e24a435c86bd208e192c2d1891906c601ec36e414f836e053c64d8a8300ea27b40e39485111a22cc443862f0a0624541788a7720362e041828a730a7604c4179893d2c5218d4538866d0baa51049c087550d7a47d2179ca7514ee0c14539834521fa1e04279807513da16243638d8514e2184488b831311310bc6920814e836f053c64d8a8300ea27b40e39485112620b452c96b3248229da0a7c62314e62a1403a89ed038e5214449882d110e43f43c084f3036e29ec35f945f0c3608140a782f1015e1d2c2b88a70829f2a143118a73036e29eca4a8a750df21e0403a89ed038e5214449882d0d7e186c0ea90cd058a0d4464d8a83111a22cc443881b14b248f45b585932c522274538871d14f203a418c814f113d06de3118a73150a326c541807513da071ca42888d1166222c46382f32dae) (ReplayFast.packedGroup 6 0x12641a983e91a1d0d4e0b4939d1a210d46115823300ea010408891572bea328c2b2886d2bda5404343895f0b0e0f546d94111845608cc98980412a0204448b8834d2d96204436e834f1dca3d5c1b986810bd50d3eab0844d03121bf21a6c22b046601d429c85be822308cc115804100ea57d4ab08089046608ac020807f00aa0b849898663069a271c43690a90222272c1538e9b1c6a3e447c08e631d7e08fc7c7434d846608acb72432f839a42c2187c10307ed0b2e0e589a0847f1c741654233861e56bc11f82331e790c3e6f78e0b046a56ba176c0890aaa1b8436d859f0b8219f46c042c78a6a26acb5f42af849245aa148c32115590a1e0448a8484fb01dc0a1427b8b2e22420dcca6b014a2bb20dac96b138906be03b807b0fb9069e1248c5a83031b34769414b82e6000a08ec369010e1e8a078c3cf0811022669780f11a9a052c08e808901e2353462793368297052c6ab80f11a9a02243ad87690d861bb46598181189e112c2208c671a8a350c0168ee903a615242558d5107ae34fa0c0c14b1aae32cc3618c7919c2405c2a887630fbe1f8c40388ab1132350c99d8c651a59052e34980f11a9a022408e8c4f089e052a08ec08918f208140dc811d1506093a08ec089036a069c23f814281e302240da81a7052203c46968cb32676350c63c856f0112355c2a186cd1132230488e8d33271231fc1f683d907de32c2078cc79196603c43ac8d5681e302240da81a70521022663c834f034e06bc1a8834d011234bc08e83df18fe365c696827b05da32cc68d80f10eb2355c699830f17c207e45ac8e8b067a0cfc54d8be30e620612078c27d00d2047463f827b1a3631e469783df1a5a0bb404482351b2e16243b6875b06a20d4c1a6807522ae219c5828af313fa192c18782af01e22c2a08ec0891a6a04741d18c66823b047404f8d2f18f20d3c0d381af06a20d341438285065e0b8469681811a660b1c1768a9d06622a6a197c09f1a5e02242c4834f034e06bc1a68d5720ce1b340c08990850f047402080890b1234ec02d807f023a07e404f81a7035e157a08ecd35011231e4697823519c232cc08e8d4326760b8a13ec0890b123a4213dc09f197d02260448d3518f20d3c1a883531a9a34cc68d935b1a7e0a1c91a932b04fa09ec6a88c7f0a6a007c16f8d2d065e0bb4697432f85320d3c1a8834d16b22d6c19983350c450a1e99b8285036a069c1978287028d0cbe06385e6850f01d46998287058e31fc7098d96850f34bc6598353069e4d6c69f8d35050e365c67090170aa60cba143c07506a60d3c9ad8d3f06a20d3499a8e13049a354463f806704ca1b946ab4089836a0d3c0d381af06a20d3404482871a9a32cc6998d511a5e370414f818118fe18140b88beb283e2a82143c259034e06bc6cb8287013e060415083dc8113175412c81a7035e02241518d971ebe027c2afc18107bb02bc163c55f196502266598d331a5e0224696933b07be0b846a1904d1aad022612c85d51a663a2c69a854b18f20d3c1a8830f05da04145ac82c712760a9c4058d4521320f740448d3e99fb01dc03d802690cf31e41a78351046a219a675c259054d33762a5893a84cb0a642db8087214649a4b4c4089851e0c3c044826499b301d470941d3820e074a3fbc7f7203d324e1f8840d227d29860e7818093ef2ad453089f31572104c54e42cb8596147c1e349e38a9624f2408c0750b7f57d4ac5455f82e234ca165c5490cf2465c89542c180ea1792031c9d918e62ab4a79806304b90ad630882b4847b073416042318a5e51dc11341e38456078c6f1804308fe01fc0028ecf00b63b2c1cc8ec483c7078c75682391d7d078e11e8ecf04620f84766822b03ca012484590ad050a57942df8ed30abe0fbc88183d9016e3b441b88ebb1d8e3b042a482cb03c620444f18ebd061a1b0c255965122ea3b2482c93388b7f08ac3498ebf22ea08cc75b455f9d9a3b041b6871f00e201d44fb423d847e3afa118c5670ab23ab41188ece80333b2c00c839f1d8500662b38ead003208c6115823d0462378c75b852180861ae200ccc9307c23b342af8ed10ace3ab414b83e51c7100162278ed30086112c76680051d5a313c767852100fe422c00c84a3094a016485695e51d7e3adc11a8e428a43113c76980051d5a313c767854308823b24327844b1d9a32cc1238eb703be15bc2908ed107ae0fbc7638e39001616fc2da8ebb053a053c13e92c32942059433145218a42324a627c24d08fd0016002822b189e11fc7674005889e3b4c2a8844b1d9a11047648cd91d9e01341f98cdd006a38e41f783d91da23b1c38d8005214e563a66ed3210e360f8c7684cd9889e3b4c2a884411d92193c1f28e39006a07d43f188ab003219da627c23b1d7d312603a85f680331b3475f40138032004c03f4beb83f2401a339c6450ce52e7634685f29207540448142978a9a0a5a4c2c809130913a607484e88277004c09d44358a5e10d20d8c7530361237662b88dc89b31e2c26c40638eca018a0d1c495034505860b0900297030174835411182223d1a23fc07508fd2dbe113852f03ce148c8b6822096d7072403a912092fb460c22e496192fa0ba23ffd50112c10e463ff839088c754042314b43aa0245ba21ac527086906c63af81b083d307a48314b118aba42d2256c6f7098a12b2587c1a52452)) (q (ReplayFast.packedGroup 6 0xf446c744cd87c634dc2668d590a9e212c1f58c80899b13341e98cc6899b0f8c1e983eb1ab213d42798a9b150635641f58a7307a60f8c26685431536212c5424a9d89ea13ccb334a9b89ea13cc64783e7218e327441b8881099e05d464444cd9536323c6488c9f0aaa19141f390c7193a20c441b883d11020ef42668c7b0e264f3254dc4f509e62a6c541cd8707ce431c6d68a83106d2a6e542854f10952a1627a84f307ce0edcb3a8d8e950705ccb394a7589ea13cc635967718d9212e1db884b284529ce1f58d5914e60a746408d1d07c634dc2a78a7507a6350253ad679284529ce1428ce307c6364469b44cd89ea13cc2664099885e2d8204ac0950131297e74b832304b9284601c93f087df1cf41f7417d807e05f43594329aa0201ec03b832893ff5404203805b06510e666ea8399073e33e21ccc9ff07360e6470f49ff9c3241124fbc2c505cd272e09990d48f7351dc45087b90fa509ee0e2827a936b043417344fb9aaa13ea4cfc5db238109cea808272932315e42ef497d8a9a4d0a4b0cefd1fb239bc7ea82971f81160e109858292bf1524ac7431982a60c624abcdfb1f1a0e747c14929815e07040df8a14921b3c1c4868a1092273ad401d8f168d831b0412e48b58cda1cea044c08912ad018e04480629133022487748918112244a139c08904e5169e04485a68133022404c40938112024a07fc08901fd0d8e044836280f3022403c4835811220d2433c089230921960448ade902302244be41b1811206c2405c08912c1201e0448e548b9702242e5410d811204323fcc0891b0112de04484b68603022418047a381123fc23cec0891abd1db60448d5a8cc7022433146b781121ada3b5c0891acd0186044806089f7022427d40a9811202a22bec0890af914c604485308a6f022429b45c181121702395c0890e55178604485e08ed30224639475b8112318a37ec08918811b6e0448ac28cb3022432c46b3811222d233ec0891b89196e04488648c4702243ce442d811210b212ec08904b906ee04481ba81bb055406e45eb811235920c7c4a5148e162403485eb147a122c2518499148628fc3be86a3031d17ae20685b08bcf4adc21795b68b7f016c442433197ea30041988c148b6701044cf45878996070c92190fb02f50a0e04480930505160e32d8e1c8abf0db474d80ae8aa723947b54539954a14e22a8c3bf0e79091e123814e8a7302bc5ba8a5e843f160c10f44299e020a547f14353811229ca145c75d05150d369188591188d0046008801f04d10ca604481cb08510c7e14e814e861b075c554426984d226d216ac7f9263d08ce24b86b3256d078e472836d13fd056608289288223010c36e40579e9e006600c92a304660104115807500ae38a48a9834e80af08ac11980190082267c3ab91b2803308cc115801902220b5453a805702fd044611580192116044437d8159050a4c1ca808ee5079e0f941f0818903c60db40338e631f0a2fc47c542d5861a08ac00c908b022205642b3823300821b7403a9501079e29d41f2841d1d2a015402b82a70812051c137875f12e6068416a9512861b02241158019211604440ac8233008201d40a0844f116a0b9418f83e5054d05fe0eb8cde822305641158019260e01d4a8089cb0222328c0bf886d1dca2624854841507c206245558c0506da27dc11ac30924ad05fe0ac811126b608ac00c823300821b7403a8a751d2a015402b95270812107454f963082b30f8c00c41118456006484582a707ca00661a98c9b01120d4c1a6822b046600640a080410406149409f8287260e56cc03a8111061a0b3429c8c41041a59ec02a87ca822302241948353069a08ac1198019028201041018525027e0a1c29395b3022201d4a80823528be24642a88c412cf6009c02a817f02b115464e58e9b0456261c7d68fe51fc639cc11f8ece846b08ac11980751c520b7a00cc22b02220ca41a98233008256cc101834d1a2e3f6c377822b260e272c03a890122ca0c34166853904b2154472e8e9f003208d46fa8aa08aa338d45aa8b7f143e16cc5cf45399d3638d4892434d84660ca4020834c87bb022403a814111690d4e044822b04660ca4020807507ba0d4c29c8141069a38a445a8169063e0a9c16a8499087a426a29cc22b046601d402095f52ac10d4e1ee822b046601041948ca3069a02dc1f480892a020584013805508ba198c24c835287bb08cc1948111008214e406383e9069a1174251845b040219a41ee45398a720f7c1f882a7045608cc03a80412bea044474a807f2a4e015420494492ac114e619495010ac20f9c2f891c71a1d0fbe9ad876a865308cc020822b00ea57d4194836989465582194c22b046601d402081110aca5b2c34383292bea0da41ee956087db034c0688a8d1e2657721efd35b07aa0a9a1eec089045608cc03a95f52a02050474a8e29069e22d44ea897302d60f5e1df840886d308ac11980752bea5404714834f13aa25ccaf283d108110d3e03a841c86530ca4119822b00821a1c2b280752a021d743af870d0a7e57d42c34329845608cc03a950100820b84b65937912961a1c983856502225a1c19481a10fba328c137814700b614fc1a78373094e25cc20e434f845608cc8b8834f10210d46a80902282230224115811122ae0d44119804100ea0d3403f80552bea21b485495610cc6) (ReplayFast.packedGroup 6 0x217c41b966522560f4c0cc8da1015236ea0a5c19303320c3c66183ff076a31841d18cd5092a5a2a003cc81061e06640a5854f000e33541e98cd722560674418400799020c3c01b84f909ea13dc2798173099e21f444188810f3e1f3441b94230a2e0e040038120876b064c0cc83ff092a4e6a0cec79f072e2a0c6309419195906666408199076a0edc41e8831109a20fc4288881033a0c3c268935d07260e841de8ca91986062c63043bd94e613642fb8a74876b06740cc830f190213d42798dad198e05cc2678881106e34a49ae8393074236bc6788d99031629d20cec1991902052c0ce8da90886136a0cec19919020c3c01b814b09ea13dc1db8851107a218c4408831033a0ed4425935d077a146c21384d10dca191413985b11122110c0fc8cf689a30c3c640884b0a8a372454e8cd4833b32046e18a9d199d06660c984d7032613e427a84f70816321c619419389ea13cc0cc84d1159613e461d830f19021d3c0c9819d0e86103c2068a5118a202949378b93166e216c2e186d302e607e465445c3833213d427984d1159618c42e183e70ca51b4e27a84f309f2066461d83ff061e0f4427a84f309ee31146cf83930932370a318c4f509e613440cc8acb190205c40b9863107ce35fa318c4f509e613440cc8acb190205c40b9830f06ea052c33687490e861b4c6a7863118aa4674457463189ea13cc0cc84f91876320418780370e9e1d0c2068c510c620ed46bc46d3861e32040a58545073e212c6d4844d1b59066626e81988b8732041878037198e0ed466b41998332106431784d1061e320427c84f509ee13cc2068ac1149602945c185fd0b861b4c89591731062147c42f8427199605cc6dc46d3833210345544199861e0dd40a586d3050a1b548f483bf081e0fc4a80855d096e2b1c94f84b9035a4f6432e8973081215f421782850e92066427b84f318062e2c5278c4b09d220045e6457d8aba1cb42f6857d0a7d1b5636984d1190213e42798ac1014a01d452546d380ea134420e83bf0daa02bc329c6530da51b5620e83bf09a21d3c0c9819d0e8613cc369865313ea2b449378a6903f20c3c640885b09b232a2369cc811af23b045398d7e8ca732040b8817719a5170e6408cd702e6372a268c4d107ce0622268c4ef0ca6103ca80840d061e0dd40a5874f09ea064c0ce874309e650241f8840307fe0efc2e183c118a229449378b3709a2121c4a0855706520e62268c4f50ca613cc1df840d18a2170c0a5866d0e9e1d343a1848b092e1344629465389ea13cc27c880d187513462c895f70da5068e0d1875509a1170e27a84f709e630d41df8c448a9f0e5418743bd877a335a26dc4f509e636b466396691b4d136667d8a7319e10ef66e58a731b610c3e69b83cf1a6e0f841f1814b1a6e32041de8cc71b5a36c46bc830f10fa217cb3284491b4d0ef664084d91b96334c6bf803302e20a641de44d999020edc428888109b2335c1878cbc89b329cc64044d18ea6179a266c5570c9210b432d85ae83a3136c0af81d103050ef61db90b726890d162a0909e861f13d427981770e421342117c5c30859052e0a5822f061e0d141f08c9c868b052c18784cd194208bc6ac9661079e3242187c3e5045f136436a830f006223ac03a84cd1ab213d427987d10a9e0e841cb883d10be0d14b3883d5150a431c6d888a51b9636ec41d8837077a18b43f388811a4e3454267816d1c26340c11787628a9f1b5418780311ab2153c3294345899a35646cf83451b411f462668d591586334a36ac4d90296133436a8d58861f13640a584cd1ab20c3c36acc8f1b26363cb3083d51b0d0c3e55084d9061e334c26684d91b9600ec1da8a9a861f2a842668d59196a00ec1a28c6f007e0c3c6e786d51b8e0e4c6d0818b0dba340c11582fa8dab13346ac803b068a0c3c6e786d51a2a2b7c6d08a830f3e1f4256fc4d9191a116a187c03f1ab200ec1a29501099a0e7c1ca8dc71b42016c09f81410dfa0c3c0134ac3868a335a550c4d9029623ac01d8c7095370f546d643458a9e0d12542cd590a9e0ddc41b8881076a59bc6dc8dad1b3e02a46e148eb9ab2153c0a584cd194232741a2c3452cdd22962668dc7199e36a4289c03b076b4f141da44d982960fa4640414b9ab2144c2a4814b006e46b41bb884b106e2204b3784d91b4e0f446dc44d98296356428985491096229426c83d1198d136601b854906ee20dc440966f10761f9c418879f109636b486784d8914b3564289814b006e15241bb8837110259bc41d87e710621e7c425939111d636b426cc4d9114923ae6ac85130296152442583d11a81229667d8dc3073e37242fb83a118d917de0c580750bee367c5418d1289b302a41e88d9f19f60e5c5418c6d1892344a0a5c5131ab22a6c26c83cf07c236b4b3788830f9a052c54d84d9079e331a2a1c4992349136654d8d590a26361c2a18a9b1b0e144c2668d5909f213dc5428d8f0e3659bc44088a511d63484550836109b20efc2178c3895432a841df8aa9885e30d2550c09b0ba2133427a84f709e6467c6228c5522d24a52542ca9b1509150e6c493fd0a852a6e6ac85131a6e0f8427c938510a22204b378cd304ca35fa542c3d11b0d2a0e27c84f728f129ce04384f909ea598c54e4513899a354a16cc3931b425a6c1d08c6e815311d41ff838b186a0b6428980a88a87))) (q (q (ReplayFast.packedGroup 6 0x654a4c401b99361a4c08f83d50f1e006c37685a100160fac357910505d1006e1f4811f0c82031406383e500360084a8083eb0a6616842f087070f1e002c17491050f5a0b941678810803719042f0800b110a006c1ee411f87d6271ca8083eb0a661e3c76e864a81c30384140402f80aa1022005c00b0456047c0178ed5026e3ea20fac10319f904de17d8efc823f047c017c433005d047e76a93130b4616740058645023e04cc017807700f6051c0e584192a0240cc09b802707920484206838d255a35bc27b82791a9e14e42a94137826e1034a1a4121816e09c208fc00b0292002c76a8c97045619142ce85a31daa4d2408f86870242067617d8fae8243153420c95010c5e14fc2da92cd050a07d208fd0691de900be0a4800b823e00bc0058ed50c8a0f140908f031d5a152c1bb883b0f9a110c9b68efa824308ac17d802e823f047c0058ed50456280c017822b05f61914017800b1daa0a0c3178de91e063c1401888f50a3e1e92017c00b0c8a3ebc08f800b1daa0a0c115862f1f563bd46ff854d005e04840f987e1114614643908f928243002c76a819d1de9047e0058ed505061914115862f087e113408f812108fa0fa41e88dd3205607cc3f088a304ca3ebc86c904911c2412a132cee321b23b7a090c11f00163b54322822b0242216c1f490288243047c226800b1daa1914115803d08fa4d84250876307d2420208fc00b1daa113421f8ef51d5a3c146538efa815300bc6f2400b80160a0c115862f023e0f841f283cf0152110409082651bda37741dd8e2a84cb19144bd822b0c5e3f0c2db87ab1dfd0486124844f02423b347e18e711e763f347f08fb7005a1a9a090cde71bba38ac7198e2d1be62074713411f87c219147ef800b87ca0c5c00586452a02130c336899b09160f3c20a8441023e130c98981831cda3f447df81730e36099456a95531575047e09083170016110432281070c9e00b408f911d118241ec1ec400b88820f94322950109860c5c336899b0b4616741e7840d0bba3b247688e391d8e193c054871b0a9216dc255800b1d8a0dfc61f4317862e113c76943d989860f3c38b43178242113c22083cf062e0f947828249005a39dc7e98fc91e8205cc1b58107010e077c0279438862f07b4220844f02420a0c322822b0c5e0f9426f9081099a453474e41218506113c18b81211bc50c5e1418e0e82431914141812107b21104706871b0a923814701864f062d048614186451c1a113c1418dd90242110470241219bc6041c0198173024244744608e0f0e36257a27cd0a903b913367268e3f1d56374c2668ea089bf05cc72490bb1fa513363b187e5223a1f7c42f9321217a132486241f5878a07d485c82fb1d8640ac74c800302da13da1f6c15b01910a0e085824d05d106160eb8cae82171064226810b030a0a0c045815b25710a0e0c2810b0c8a093422681e2830b1134af2810b0c8a0934b7082a30556167422184192a02155c324864107aa10340cc85dd05c609acadf80eb0cc5042e37296bf0aae1a6422191cf0af2150ca0c8357083238a4226810b05c60b7c98282e302820d5c2bb861d2d7e19243228a5f106a0a8c07f82f48217155c372844f283211348e78699030a4c4c25184430af2150c09f814106ae594488382e1008201fc02a810b2d0642c414185fd008201fc02a84192d0642c4254910709160a9c04f840d07be1334602892d0f0a0fb2266cf971f3a3dc47c98fa10c4a3e621f6cc0513e20fb44f4410b821617f4883410b85c2113c2268443099a3e2c7c08f8f1ede3e1c75f8f7f0a96042c49d44cd8082506420c8e950aae1b940a086b3089a473c34c81851c5205ac883931309460d5c30e80690916019c75784cd064a0a9c04f84df01ea424c4468d05293224ac61844dfa21e063c1818309146906160a0857709be4a843fb818489ef023c95c44f58c8a0524219869905ca11642448f6521524ce2279cc170926306a278c5570cb616b2112c5010449136e194914289a3540431443bda37a051a187ce79061e1a1426882e3077a13c40e5926b229e31a495091510dfa226401f896700b20bfa1dec4d105c6072c18786970d0a0ef4a808731229e31a4950915111323fec2f68b1089b3041c50844d1877a579c1878ddb1cf1109e6348328800f001c8554347800e0d1a1e2c3c51c9e3bd21e2c03d00723b0a1dec4f102b5060e0e58183281206b41949154861f13c40ad830e828b50240e58145030606b419443b7922a42ba1dac9d706c3441c174430f9cf20ba48ab96b485b30a647ec4247848e4212117c3c51281074603a8a1a833b0a547c941998aae196429f40a9881a1264b4540078152001c1f580071aa60f5465a85131a8102a60548d368327155ca74408d92d6155cb1f822f0a7d022e045808d0cc5052e363805681530f94003c19907a2066418780070152333c1cf839307423354661969b18c102a60c980070152068c0c980a903a21054205800703b60c3c640874f09f213dc55e8c0b033a30da054c193082a102c054800703b606641878c810e9e13e427a8361181a30f40a5819d82e205cc8e6839f1b85052e1878c81225620dc44084f509e6133c7ff8d248153066405483d3000e0c3c6e3839f1b9d02a60038199061e0f4c16c8dc6800f0664640830f09ea13cc6a38007029605cc267887d1102) (ReplayFast.packedGroup 6 0x1c147f443398d7a1ee20c3c419141a030c5368aef014a061c59d80dd039f490459141878bf21e2438184e10e71030e0c38b45083228340618b2303923524577830f169226ec19f882b2aa61efc2458149081a1d0a0c3c0c3164607246a48aef0a060c3c5a4833f0bb6061c93e955311724b642618b2d16760efc25d80df885e2cba061c0c324be2d12061c735039e352457785db01be2bfc03a8a0d038e030c53081879a922bbc0ae81868187071c6a48aef0bb6254c04f80c3016a46f463e8b2d01d2229c0dd8187962a057c19c92d91675037e6a48aef0bb642cc58a86e70c22037c0cf809f0986061a3a1c06922262cb239bc41516811cd61878b488e2f2d043c28419141a071c38b850b110e223487e9093081a2cb48898069061e29b419e833315de2c548aa913b1a16096472f8afe8e2f49f45a04707868249f237ecb4914da1bf403a8b4516460d04506960708162cb237ecb49164629b45a091090dcf01d450643438686070c26585db133e1d1c8fd44d189a24baa369c0b5021d1a9e4ef8e8c8cff0facaa145e1824e463a2d6cef51bd20e8c78045a18016095a1e4c07507921b9c16386e10ec238a423f953911e6166e0c582e887930b1c3b080751c5211fc25286931a3254e2163c0752a021e3c2cd800b0b4238a416386e50dbe191432083c90bc2358438382e50eb620d41ab8c9b18920a92163c5ad058e166c40382e88b5b0b1c32282a919350b1e03a800b0776191471495011b7a31244d582c7250a5b0416f82e50b960a9a2b9c3c1081115b629c89d0896b1e1c5f6825c806b00d425a8eac806b00e401a8e38896b00cc7204445aa021a9c20e442d8cfe25cc216443596fa106450a44298efe1dec5be436788523e7a0efc3670896113c0ef804d07c60f9421a89c7076e062439d836d1f3e3e8c1b893e0886b0d9c0ef840180ea2a7a1b3c1df009a36ac1b381df286a160402d838b009a0f8c4b48c871396528c22484452bd23334369436783be013425a41df87c23e741b3804307ca0f840ef83cf005e2a042008c4f1f3d10061f184351cc90d9e02183e507c2077c1e7802f15020f8c7ce8367080210d647282ab015e05cc760440187c60f3c1f081df005e010c1f2807f04563e741b38e871f2e3bcc14b8e6486cf0f8c1f0858901aa0d9c2528daa86cf010c0ef83cf005e4c1c62483e107ca3e74540840b081a540436a879b1a621d74854804303be0f3c01783e107ca3e74540840b081a540436a80fb23d23d143ad844905c9077e1f983e32a021d943ab84050802187c1b3837907ca25cc1f0840b0c9a10d4a8e85ad189e312477c857329aa1b5481c8e83204a40b47a485410ada16dc9c281df24a915ce326836707c640ec742902f204e3d2c2db938503be15cc3d487db0a921a1c81e46d58e6e164456746d3959e3e7205ec10b01791b2e2ab83b48d6b150c2498722805f016c01746af883a0f0c20446a793aa03c234bc0fd295d1a160a49501120200fc08746739892015a30ac24b0c290f2e12b800b0dca0e262ab961a840f11d49ce897126720e241e582068cb715e423c46538ab618ce2bc83b48c6318445a7462996d6082455a462583ce374427f461580b22b2407091f88bef16c453c83b4827b04f494445518aa210722eec4d12141173e01e8de089ab00ec01c8dea834713540d145258a5a14941da45c38266126492745b5a812450a2d7c4a50523113c14845ad87c60f940f1c2ab07c60f841f281e28b53178432d83b48b471e1c49c459d8556078a2c1d3590ec515f678a871f12b5083601f820c8aa72634286454f896e1cb432c857c8a8720bc8184523949a509a28cd10f147614621dac5af001616a2148c3e50a460a44005864521160f840f142918a460f942ac95230b6216a4b5396c5260e0ed41748049189e052422582908a47148cb1c85b08a47156400585af22ea0d5c2bb857507ca191432482a70cb60f8417295e9079e20d41909339064612ea148c00b07c61cec2bd83e50ab240dc172865b052245fc2c142918522157a17bc89f286e50ea15ed289049d0a0601f80410555038632480e084333c146c88fb081c3002c10c855b01c245d4197421984320b9c00580e10c42155c8ba823c843308640a48633065d086631086450016038410c81490a2a22140989651028e069446491b905ee097419082ab05010386291859b01c21ad44c988070c29038629185a10b36002c3109501057a201c2368d6b04d60384319823c8a471e3c291919a8a673e6c1cf8f928a4717a4a8086728a43071c4f3451b8682236a28cca0d148e0c0c51a43b7876e3e441f083e5079e398c7c28ebf08923e2c28bc8bd1f0d0ede33683e507c63a7c1e783e507c63e4475f83b71cfe401401983e120c240440b993450f6a1edc45587e511863c2c62784412026403c36596170ce90ede1f08f910a920f9475f8e631f163e1401981730e360eda289c52100ad13eea8085230a5a25921a9c9711c290a2e39a800b239d03863c785a10b360d4c15e828b0b9e03820b2c53902ca531c29f827924a1137ea2f8217137913367f386cd1fc512d67cf91c31f3510ce20684b487b3365489843c9933217821ddc1a111dd079602081e520450dfea8090330af2269218bc5ff0bda13ea141c78b243900de01b8271aafa1f92132ca71083904de1cb8ec4818b)) (q (ReplayFast.packedGroup 6 0x224c1d8886b10e620b4aa5924908462b8c0ec88bb01460284575850b111a424c24683b1111621ac0ec80f900da22ec076800d07e611ea006c935126e003442a8ae5023a0ee420685bb033e2bb20ecc19b01a2034c56e8ae50e7a0dec23986a31936030a077caeb09860f4407781c30eee142c446909312da03e40348893105a492457181d5139103be0e187770a16224c416924915c603bc57280d303b227e2077c1c30eee142c44388732a96107c207840d13f22bb40688add0e7a0decb6c80c3130e124cb7b95572c5203bc38e91d686c713ac1b1838d163d0d8e1b194d5077b072ca8083bc86c708ac6a484eb0a6253541b18eaf0176052c299cc5b017a0ba21b1cd4909d62dec29894d500ea290c038822b1bf6006411586c700ae16c41b18ee68a63535404f807509d6290c2998c27071a2c7c038859501ea1efc45b80c7184e2dec86e8530871b0e34a6a453380365352298c30f185514a602b8fdb018514460af85c28587032c0cb90ed058513a63f6805689a3197c44c417da54205f48cc4495879216c223dd313083911960e481c7148d105e8b486f286ff0a6438c42ff8e364ed20f5c785203902d61b18045083207ac1f280b50bca032466283eb06fe57b4b48832d0a723e7c75c808b0a6502d602283e506c654041f5886d016a0fa48de8c8318920bfc20b82e502b6376a20bc1cb25420b846bd4401969a2d5c19a8b4e87f33eb47618fb11e661d647b941eb87ca0fe40f5862129a20b941f4840102b64402200cc69229e1d7c96486210a4e07f40e5919322a10fe60f58ddb071b0fa40ad41eb86c6011420c8cc50832187c31080d723c218741c681eb0723198cab0437f86c657b43c4867e86c7002c62d435f883a4a8c8c44289838e0a22090c5f1024109f624c837e825f04bc13e434b901225ba1a1c68b0b4502a601e80a8855f156c157413b8bde186a011c0230275068e24a81a2867f15542d340a7803e029a044c5ed01110bd615082f48673071c8704337aa02238a193d501064d0cc619885f4864b1e441c842f1859a0be20f3d0c700f3446c00140198032421403c82e8830f526484a82f080334c1c25281e707c601e41f385fd0c0a16c40c38c4900323dfc7c88f8b1f1a1c7c5c44187850a061a0f3c60300f20f8ca8083e707d617f42f881890b62079c62491c7044b0db403341e7831218142fe8285043256143668ad713821bf20c3cef11b223e0203cc07900ea3a540c3805503ce42c41f383eb0bfa321496182f483cf128c2ae80752a0210740c3805b00aa23c43438972830f061c28886470dc61cb4983879a830f129434c81e70816061c1f3807f0082221405e807500f21574227866d0916089415fd3cd05e90896a80828506be17c48e3805701860d2ca328eaf1a5614620f3c401030f0f9c03f8041110a01d4a808e95017a01e42ae844f0bf217f42f4863f0a62103420a805706be471c29f8187088625a417a83f92b161c2c5868eaf031233420c3c373093e0e2a03cc07900ea128c19b855d0932061c32393cd2bf210741e984e923fd061e2ae805900f201d42518337089a3a541f58c85030e079caf7840d05ea4f645c083250cc5079e0f3855d0a0208942e28d0906c6199c20e4079894a18142ae8059030e17c42fe84a300ea3a5436381e7057e4c1c3cd80790bd5061e0f3852f030e089a15fc0590eae1d7c268865f0c4901e662481410542405417182b7057e01e4331433780b21b1c62487290e5a1dac28095010e6215740c38d0905e9061e29a865f1ba1049eaae8e6281bf226417240c381862d0488c8b2301862d042758a6d0382037c5a28783030e049c843418781862d040c384eb14da2c8c19e833315de4bec58a418781be030c5a084eb0df9049e59180df168a1e0c0618b41082e102c50692071659037e39b80c3824e2bbc061850301be390c5a48a6d030e2d1420c8a0d039f1c3c921819713c222220c3c0df1692030c536812706862bba093c0c314da037c5a485031c86049c58a8187168a1b9c37c8153067647648d3809f0baa33ac6044187818629b40938b1501be2d24142895512a218bc0bc41278186140c06f8e43169229b4093895112aa030c28180df1c860a140c38aff00ea28342f093131689061e06f8b490186140c7218a6d2472049e3838b2281bf140c0c3807501be073c57780c3024e504c536881516765b5444690931a1606ac0d08a0d038618140a1826700d203d4889809f165a0aa46248dd6824f061c06f81cf00ea140c5a28a0d018629b44aa895115fe049c8c784c3120e18ec1ea836c845f0ce4a7e41cf81be140c0c38b45018629b40e784c3120e18ec8f483b1165a1b9c05283fb237649e20e7c0c314da274c0e740df818629b458a90ad15de0cdc1178b2301be1b9a117c78d09da030c5368b15215a2bbc0c38b450a06254c19f89070e06477488a8a0d24462bfc2ed8b2d08ca0efc31580e90812195425c822f08f614a4b6745db830e2d140618a6d215a2bbc052850309da0cfc4838703247e17543de433f818629b45778337030e2d1490991151419037e281818701864744aa984c3120e1c0c19f83bf01be12e219fc0ed1065061e0618a6d0a06254c20c8789141a061c2fd931316461e1419f8b15066613b47a891df0e2e20ac483888f0e06477412e822f165e4bc219fc1870bf6) (q (ReplayFast.packedGroup 6 0x73c1aa441787ca348a1eed1e72aa618c21afc61101a21482106c6a504190a2e3ca921c841b14ec6b48d0081cf07140e48a1a8123128c04840bd81a627a2048c0bd089a073c048809f01ce09342ce40e7817a073c0058075089a113c2ab86e5051615ec29294d50bee0d7c2af4091888602f400587510dca01d4a80844d0aae5334292844f039e0f741d883f1083a024439e8409035a06940d980e72e06105c0648da509aa0934151820d26bd135603a80bd00160ec42ab86e5299a1d4420e8cb70811105e005804500f6586a1eec3dd088602f422781cf1f7e3e9c76393c11f8d0f7605e800b0ea2113c11583d51cce39a417d8e41049a3c321e6c4d51d6102f622780bd0dca155c37542159592208205fc0bf083905ae2bd800b2da1042e24c843c81c310643c4800b0c8a15d429280e10b5e08540b5810b081a24e40108e95079a353a085c5af021505ae10a80e10b5e05ac085c10b004105ae1f485af061e191432084190f12002c49c841700423a54714803f02d60f7210ac0e10af60a2c2ba800b042a45d2070c00b01c213d42bd91ff0291166696e8f688aeb191443d446d9b361bb423684b522d1151e24692f08a6316943484511879200fc36e80dc89fb1cfc3a38638897f1e842cc41678e16059c27e448f8b8e0a1a243c9eb1412132c507447bab060064ab0446f8ab218ca234c7010dfe26a4562412f839604bc4eb807b134111560cc86e10d95103e1f18eb886ab0f9c1aa971b069d0d5620783551c0d103e20795010816115430185f107a60fac1f384951c5244c478c83bb039a12fc4788d63279d11561f583e705620524842849522623c64a8084b5057d0d566458fa486874f543f692891fe64302176c97311e10b0e3e68002857b05040498cfc839f073c0059501057a57e41f383d307c607e429685570586261413e82e305de1152161c1cf0016540415e95f903f20fac15085570b3e586c1e983e70aee15d422182e309464c1c03d80770f363d1441a42bda6c61a040464273ad020af20e7c00b04e61814077d50105d903b609c80c3018a3aba06ec3d50811026698380ef167e0264061849301da03745a38b21068203bc59f84cb22bd06e613388a081db026406180dd168e03bc59f8075141606e404480ed164223b4415888f09264bca076d13714d5026604c8db71641026604c80ed0373352453540ed81ba2d1c077851b167d026603a80ef01da107403a8a0b01de2cfc06e8b470112042453584ef01ba2d1c03a8a0b01de2cfc0e381b901f2424c44692f71ada2ce42468b31077e02620dcd50100d2129442240ed81ba022403a8a0b01de2cfc5a3810914d603b4277819b01a2034c57e8b2b0c5606e42628b3923d20efc916855116262d8437a837b083e10bc5989289091a11bc40f82c2837301d450580dd011203bc59f8b47021229ac076927d0f262c82084c4cb039d03b63c9943281bb03bc59f807514165404084878724822c841aa8089061e29ac0dc833d01ba477c59c882b0e060d0c3df91dd096a49e40768b2a86ab13b4084868b2be1042607780c3167e124c0778b3f248242b459080892aa60c3ca7740ef86ba03bc88c8b2081df01d4505846908162cac0698b47098625341aa81c509d629ac26480ef03ae5c6c25180c3021249fc585446988d201d488c8b2114162bf406884e52e36128c46a80c31faa3f7436883a50e2911a6272840b165611a46438b3088d3117c072837d2e36128c061849120b9108e2fe82aa871b072c4ce846a860719b417442bbaa02072c8b1896284f7540409f814100f601dc3b487dd19e6198a03ecb5d00fa2e1a0ddc04118920aea0dad6a922824c3c770416993221b2a0a1c8bd1f9d04ae2bc936281fb151c4a340ed921e25ca044c075143a02245c680fd09d60d7425180af174206fc0a18b9f0ee605a45be8b032c1220ac3df81b5033604ac07c8b6300d203b20dac075143a03f41ae8ba102862e7c3b984eb02d22c0c5be9609104e21ac0448b8d081651445c24169a23203f20a1d71f01fb4c1c5cc80fd16fa050c261927c82872e6407e8b7d23be20ac4478075143a02245c68143173e12940a48e211b561aa40e680f1809a5a040784143891e526207ed30716fa2e6403a8a1d01122e3464d8b9f091e1a8c06c827b02860e34576408981fa05a41ae8b9909da02241bc96f3089206d207ec0fd037505a60b481bb990e2e620b4c49901fa05a4b7341b5893204cc044848701fa140c03a9501036a358c20e41b58bda1cea0b4c69901f9022607e95010eaa1d743b286bb0112511207ecba101fa130c26584c5015e14445ca40fd81fa05a45be8b0324f905a6099849921ad03f60e580fc82872dc458180af02d206840a141698e0a2df4a809487298e2d8c181830515da2e7c5ce868d036a12d20a1cb7d0f0a01d450e81c72a0206ac0b48b952daa2234849957702864554883867315d9050e0a18069035e03e406581ba83b315843fc419f93d6296c5328a5d08d2298a0c2c42f2db103be0778185033e2c7459c8a070682102cb038b28833f068c58d8a0516623fdcb03840b164d061653281a314cd03be59e81a3166903b689191a9030900360068aeb09864c1c571927d09c2148a036c5710f4e0aca006c4ed15d202bc578896d01de2b9c37b8aeb0eee05540e184c3091a142cb5c888b110e) (ReplayFast.packedGroup 6 0x1dc03d811f059505ae6a4950102d600fc3698533023d05aea80801d058e3b920a3cb9b06122dea075c0eb1892051c8b08188828f312406281cb01d6352492f816d082a540400e812d028e49fc603813302d64a244368ee50b1a3e2471a8b6519fa02041f0825f124a1a9a0c3c1cd24fe2dba075c03f00b254041c640ab801654d2019c5fb091631240628415003a21b402b9313215200cc71a918a806707f402082031892007443690a92bda02aca808033088210fc09f82e501d6343a0b7c13f0a720b94075c1af065a0b4c15e40338082080c03b80b50596010410181870896130c624801d10da4c4c05585fb016a050409f848b018a105420c95010c5e01a424c9405081a13744b48d5d01d6007c04981bb03de05943a089051d82339c019912919ca40ea075c5fb082a4c4c624801d10da42a406280af083224a40208203015604fc245950100d233f4075809d21ea42c43b88259019606b41a48117058a0b4c29c8ec11fde07ec03e85071216221c0b7881b062a2dcc5b687d516b103ae020820300ee0504075880a830f01dc00e93132bda02ac05a8041018a105420c95010306195c871892918b2312400e886d21524c4c05585fb0916031420a80690932116c1ba83b7081a07ec03e85071116210c1d4837d16f22e3c1828b5e815717ec05a8c490082031420a9501003a0b842278c85262645c403b812f2bda262422380af0a72110c24c844d14f6195c0fd83f114fa025480c83ff0155037e00e92de818b09ec30e801d046e179400e80c500822392062c5e5003a23942f28285018a072c09791991972080c642852701bd0316989861d030e0cac989861d0bfa0a1420a801d0832271c30386b514a60314391432b850a540400e8c8500ee57b44c484471549061e19581870c3a0ddc22689d086ef061c2f2827b0c3a17f400e862f0856015c7c98f9f1e6240047d1856f06ee1b3425f432b830e4c4c2f2861d0bfa0a1420a806909820cac266801d08320db41b889c715b617bc55d44cd9d820b847c98f9f1ee20db42a2815889830074260432ba62618741429501003a2a941958c8500ee57b4223432ba626105414287230832294c30e85fd003a326c35a80c5850a01a42a180c5053213320c3d3130bca187414284150832540400e806903be187c84583e12bda262403b815b1dca2a9452987230d6a150c1b68447035e531c19582d3030e0dc44ae8a988c3f187c2f2c285016a00747af8285016a106401f827b0c3a17f420a950100d21794369848b013e007443680572626094408f90a901d909ee14284192a020164312803f110a18c42f289170da60ca420682b704f518c6624801d1ebd1896624861e8c3b187414291070c3f0074472461d8832002c74a8285007e032429986848c370edcac54601ade21034b7693928bfb0a1400e8ee7016a3a7a2fdd501003a3b922fcc4d7253d17a603d81d717fd177e5bd8a1b11be2e0a2e3c69515e9163624593930bbd1406571925715d5121602095f488a707041999086888f1f74b4342af8a4a0abc2ad91c6887b077cae7435b8c1a1ff2123d2a308390276005919a803b103400e83e3013a1914ab0401d803a17f4123835b07c60fac20c8645003209441f383d3045602742428213088e3c7c056c1571cc256c47d38453015a3bd21adc6450032094420c83e707d60f8c04e84850426111c1ad843c890b191c31f876d0ccd10f61f3801907d60f8c242843c891f0bec72b44858456191404e8183015e121442d83951c8a05cc7594485815e216c50b443d8c8a0274ad8424787ce0f8c322809d2b6210642fe801d048e111c1f383eb00320f8c322809d0306055c242843d1cc205cc0578e891f3d121624280af02e63982242ce931f25111e13d8018887b027432283e302ae1514730817300f2508a00ec3e3003910ee0b986430ec504463948500803b007404ec40d2cae027408843538016095204ec40d286a02749cd84750b025bca089c43d0226198a088c3e3004102762fe809d029256f42fc8111210a0ba417183530bd21574a8086470f390d4e0a485bf210a1d743a9912d2946111c41a82f4822302740a495bd0222016ca808ad90d6d027687f96ff262617f4322950104a209542b0814f016a56f4480835321be04cc04e85c72dba123c4a086f303ae191c1f183e710ce0db40b08f9b1d963ddc7eb8fa90a8616340ac41618d6a274204ec5e906a6191412a95bd0bfa094405a84190ac254044a088650c8e097436d853f070610542b095010a7e21949d583d302c233f479781cd013905860b0843a86a719142fa8254827b4a242c2813d20120d4c24245f9829217d6206939a8bdf54b41828aa316ce580c51b441bab8a106a078c5ef094a1a4c0a381490dde366c09980f08bdf12940e645eb818e04ba011c4990045178648581971b19176e03a93d28ad318042b444a98952574466884c714dd10a63c1842916fd17162c885950185170e2ac83b48b4f095c06145a58a9a07da003c6c50d921b3400345a38122052229dc3fb2562463a1a6cb69069a2decaaf881716d114a67668f3b0a523f82295cfc9117a3f4a294c7591ef111b63c3846c8a431bbc2944417a9da14420c9c5b10aae0ed42bd8577032614ac04885f703f2148401f83e907aa02dc438905b05c60bbc20b45218b62073c96044d58122))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4123841d00ee035409f81410082540424c8095057a07e40498063050e543462b81350ede14b436040958172035403c8075006613bc1e883e71892091c0808095260e122c0209501054e3a6c08981fd0fd104562768078822701d40448929069a02fe03a806903ba08dc0fd409587d201e2019c0b901aa02fc0194079817202fc06a8079006707e4019407980f202fc7ee811303163b34694883b1d9a0db416140798226035405c816f031602fca80807902320db41f88115012a07d208cc0b9031601e47688e39008201dca8089db06da3b0414c814e80f3010406a8141027e02e403b818b2a02276c624836d023201e47608e391d760a340a7c1f9015d01e662480d5028204fc08c818b06da044c05f83d300f10466049831f2cbd01e608c80791ce5046603c8f9f1f8a3a245f8407980f234a2089c041017201dc0b7818b2a02276c0898fab1d86046408282e11ee5046605c8ec31cce05cc06a9001027e05046248f9302321f1c3d993df1eaa024c0fc837f1f5e053cb2f418b81720354020815b03f204e208ac03b02361f2441b8d2911b23f8a089c0d500ea044c04580b9008207e41f6411382de02e403b80bf01aa0104624807503161584251849908b610740898115032a090a08ad501022a19a44ea82ec822754049a584070a5e198c4d18112832b0fe473085cd072a0dda0c5c0750946116c20e81412a020fc420180950c4633f20b7c0412a0202e403b83e513b6035422783e3260e07e417281df2bd2157c29c832102dd04e603a808b019102e605c840d01aa122c08080b9082a02fc9898c4900ae01d474a80410066414400c80eb090a01a407683b707ca0f8411240ed8272030c989958b02ae3abc03380ed0efa4f440b8817322be2c6205cd30701aa04fc0bf80bf1892015c0208075020201fc24280d5003202fc09f8c490316065485482f10eca02e42d9841d087a00bc1ef82f6832b0264061807500d2146475785c5038e0d7c91886090b66171a0c5c075090a02fc30d4101894a035205fc0d502820104624824d0ab60d5c08084a70082093403f8055017d040603a86b30b620ed42bb8091203e0c8c17240d58082312403a83bb039a035412686b303ae02fc2d884f5020102fe12691070ab60f2400d8417017d04061dd80750082035412686b303ae441c0f28e950ab631241ab8c4f03164c1ca8080690a4a3264080851900ce3abc83981eb10b23b2c7288171032904067c4907f1f0103560208c4906a20354b65852081ab0b741a893070082540403b81fd05960b6405580d502025ac413c841122c909e603a950100820d4462482dd00ee07f416583bb260e0b6405580d502020734397913d1206531c17082d313b233f413c853f1d0210745f98927273a115a080d307077614e4080832f071a44c422386ee871b150c24886b5190e2e4474f86d11cb90cbe7ec8ecb06fe39ba06ad30706a201dc62482dd00820b2c16c80ab03fa01d4a808e13019246fc1f5832f07ca0fa406a853902ca4e645f993ce859701dca8086d305950b760ef89d085b355841db83e31b560f941f0836d01aa02bc2a18e5d0da20b6416e4351a60e01041a881f91892015c1c696b10186104634c8fda871b312402b81f900ea1214ab0838d076e36ac1f283e117d60db437d8066871b077c5cb438b8e3605cc8b343779e6a3b147de87591ee90d262948fdc866302acab0432f8716321c20e4301ad024a24128405b80b6122ca80818b287e15e4b40859b0aae1b2c30a8e5b0dc2517c197865d0a7e25cc2e583010b82174c386933905c50cbeb4085792db21b2a196d6810af25b642e140b3aa0202ca195c6cd0e36204a070c3e9003a1a6487180e12bd90c5600e886c84bf007465d42039e7e3d0438d8f3a837718ec46e8aad2539043600580ab2ac20074206807b00ee002c20c9501027e05040dd81f904a20a945c082bd021a1f5a0ddc01d2a020fc404a802703f20074206800b083209441528b810cfa324a0b5ca1b03f62dec5a990bf173502ae87f840d02d6595c00586012b7a0dec98980c501d6105400e841900d202ac494864b04a21dc4019823d0bbe106431781bb231a10d492b8a1e83771eec8498857105243ac208416b881a10540058601018a4c4cb2b80ab03f61064a1a858109f203ac494939b2b7a00740348d772bda09440f58033047a05ac26185e718b105ae285888d2126463208fd3971f0903ae062811f01d6352492f84152a0205ac0e581bb03f6051c8b8891924fe2bac03b807b19fa429410141bb882a047c92f8d49018a05ac5cd8b7b0efe1064034840d0bbd05ae6a48419018a047c0b58a1f0c5e497c21a80eb2a02072c0dd81dd061204c448c927f12da0ca467e81ad0407022c7b641bb8396031408f8d49082a1a5c06c416b818a047c0758d4924be10540e5869702d6080c71a8415083201a40dd832f046f071c0f78a1329320c14446886f169d080e08f925f082a072c6a480c50d2e03ac00e80692152119c37d927f04061aacaa9878527a202e4198910d0801080e0e38b7f0efa080ca4c416b882a047c0e58d49018a1a5c0e380eb24be01a47c4813f16d203640b5877d2932119c37d8203a7a222345bb9093221a03e40688b4e8377002c019825082d7071c0348b6901b252645ad888d0826424c28080f901960ca208fc16b0016) (ReplayFast.packedGroup 6 0x17fc00382550d3216144b883e32809029e01982e880cb0954032928913061182025c0070f0e012c12a85ff0bda0c5c08885268097001c01a801d01de0f9c19f846c800f17fc1f380070f0e148434c85c908da561c22285a90e0a0f8c6874007803a17b42ff834f0b62001c02b8d7d07c611ec94485851e41001e00e85b1006a0d3c04c80c307c60fac1e983f3003a171423d8f8d1a963eb47e28e73080a021c2a78fe5124620c441e83b90b7616f400340358c0a4c1c0bb82e9027a012c053801d006a16c42219161089e085498282852bca038a10ac177027a00d48b0801d0096029c2d8805701325794803832c814f09540e782e88097012c00e83cd009605dc01a801d0c0629fc10a843504260b8c1f580a705420b7c136859a842b05dc4a4404b842a012c10b85f10c0610d416885c0809708540bb813d003a00642f886030b820b3c16884350afe16141a7853f07c6012c2804215a15251dc13e4177853a15840fc81ff02ee085416d889d215209f635e8434842b05dc00e856103fe07e414e8e17069e17c48db85c1113a0b3c28082ec82ef0f8c0bb8033016505de01a83e7003a158401985f703f20a7c83295a31fd63ae4983817700cd038e02b8255012a430a056c25508fe4d4a01ac01d006a180c2f8834f027a00643028db707d6038c0568215054209f420e86270a6e103c19382671286405213ec0e305d1085600e80e307c6135417440e3803a00d41a7813d003207fc10a9589191614fc0d280e307bd085614e801d006a0f8c1f38db70be20d3c09e80190c0a085402b8eb905921074313827c859300d400e83e3027a006410a8eb900ae0a741f583e71b6e0d3c3028ac506860b241c384350e120c9e0599006859307fc0c4846317d509f60ff841d05c20dcc1c395e5064e2faa10ac01d006a0d3c14e91b707c64f541a140ad803a08549724035827a07e401a83e304aa08ac14283e707a60fac63a848f015900d60fc85f104561b0c14281cf085619341f583e3006a444413e82c8868700ccac1427da64619dc6778ef4827b0d0c00e834f0be2180c0a4813d08720f4c0e6827c827b0f8c1a186ef029200cc00e86030be2105c1aa82552ac20c0409e85852db219746844343868600741e585b10982015c06184df803a130402b8099260e0f9c1f583e3180e3d0c703847b0b2201a41bd8f8d2dee2c22260c01d079b35f41a743cb8c06130412a812b003a5b141e5801d079913061a1801d0c0a4c1c3cd84c10796384426f875f299a07e452c44df803a1814983879b068613040e6853e898317c4b2b928900ca161427c84610db610d2230c62b2a090d0e23084df0c0617c41f184c10686558226fc6030be2261223fc25509be4a22230c01d26c613ec2d844458aaa00746458ac90ec20d3c3fd81b305d910e62aa801d19161d841a783cd839a0bb21e5c01d069d0956128803304a90c4e00e831287870f2c0a4432d8b8a3e7a140d4c7250a410a13fc2810d7106061e7873d069d01360c08ebe800b0f3c196846f009a11fc005952307ca0f8c2ac852504964a8c021822b189e27b4205844507c2038c71281cd02060aac13f9083015e0014230959e872b3b343098e70865b11fc2ac8c4f009a12941f0859f039a0f0c13e8535072a082c196427d84fa10acb4094cb08110f0e2cf84a507820f0c215841d0872166a1cad043072a15ca0b5c60f28fd053e0e2814e8153173c05483cc80eb01d40b542afaa020aba2e0d5011ba1091e03a824683df01d40f745b3aa0217a2073c07501cd0af6a8082bc8b37540467e4455aa021152176c0752a020bb2243c075090d11b6a80846c88d35404234446580ea11920bec07502f9067e03a819e8b03540434144b5aa0212d2216d5010859111603a84448adf01d435743d9aa020f622a8c0750c5106a6a8081a88a9f54042a7426580ea09922a2c0750aa113de03a84f6862f540418b4165aa02059229fc07511e10666a8081988a6701d4494408daa0202320c7c075031d14bea808c828a5b54044b1430daa020c320d7d501035d14a6a808b0e867f540419f42f3aa020bca293d5011e591486a808bec8a3301d458b450780ea2e02280d50113a913e6a80886489eb54044a044cd80ea2562260d501238d12fe03a917683bb01d40ee44a9aa023bb206bc07501ad128603a89f0890b54046b84447aa0233b221fd5011ead10f6a808d38821f5404087420980ea082221ad501137d10aea8089a8883b54043474419aa02268a20bd50113291046a80898e880754044c543edaa0225da1efd50112e90e56a808972871b01d495c437faa02253a1bbd5011295032603a80c886bf01d4511435180ea23fa191c07511f9009ea808026864301d44fd431f80ea27f2178c07514010b7603a8a1485b301d450f42cb80ea28e2146c07513dd0a1e03a8a2084f301d4518424d80ea289211bc0751455089603a8a2683fb01d451e41f580ea29120f5c0751451079603a8a2e832b01d452b418b80ea28ca0b7c07513e5053e03a89f4826b01d452a411980ea28b208ac075147d044e03a8a42820301d452340d580ea292205cc075148102562548b3d19a22cda03ccf811dea08e46ff40639dde39047568ef511a63c1201bcfad1e023f8c7398037094101067e98fe1117a3f22019c0d500f2143c08a803302024c1c3cd80b91892)) (q (ReplayFast.packedGroup 6 0xf840109657089a0e62025c04b07c2020c008801d05564c4c4728047082a13bc2268f6b0d6a1662041c4031b05012e008801d0b39011e3c78047027a011c21f404987c23bfa023c4a500220b1c0a440238af2149422a401b819e03e2008c01100660ba402380910016004428a8023071a006c034804709160f9420684150b7e1b1c01f801d00ae4144076404787ca002c008851500460e349898285082a006c01f83770b7e00cc3638069008e038cab086cb0aae362c1ab88591ed1011e00580110d8e00fc009915307ca0fa4206851500460e3420a801b006601a4070809f003a038c14283710546012c5ef8c5d1886065412c93ae804703ac008c01b0022052424c8023006e035c1f2800b00424a248fc9582804700440a484990c4250440728049008e560c0488022809314bc064401187ca008420696572b06002c1f286eb0ab61904010857b0a4a19240cc8011010500de48b9142804702d4174401185360ba2005c0370046166c008800b01160f941984023806e0124019802280930f940084023820600dc00583150456007434480230bea395c9948156806f00442d081f901690046008803700161034ac1965704a9010e7d383a31c0500de075803301261884008800b2da60c4c062807b021a0cc404b81671b690046049809d0ee204e400586210626105418a801d06ea06dc055840d04aa00dc034803304f6086400881fb0b1a07749e8807c8023010c109821100220a94134826b056e01241dd82d706f2410a024c44f028226d201bc8e701261684024800b006e1054b69813901560f841e78255042608442b3843d009b2fbc33d8957159e113c22086cd024e14ac02640ab80165bfc12a409381260d4c00580ab2dfe19ea055c09306a65bfc0dd8093082a002c09b80372b06255c055844f07c211040c194e317de12e456786cd21d106ee049835300165b241e795828157002c18a825f089e4e4a049c23f193600cc00e800b03c61a2403d823f2626105418a8137045602ac12880c501d6163412e83311cc2395c05780bf028204fc73e82eb042e48240ab87e3058a05c40b988192b620c2c1f682cd28ee0f44aa9809314ee55cc0dd41e3806600740f1426d80660aaa12ec00b2b1508fe019842282870d8c55a40df86c62a2a01bc40d0286002c01b83532cae560c1f28e72806f037c3178037001600cc0628e4b07aa0f947918f170b6e244c9be41438016095401b800b2cae050c0198f008287002c33d800b1bbe002c794800b2b06002c1e784411f8a050c67440df801600747f14037801600747f181ed047e037c317822b006e16dc9668285001607b400e825d09ee55ba12ec1ed0b41037e317822b006e16dc06f92cc806f07b412e826d001608ac00e956f079e0f5401b426d801617442d08251081a0f3c02c96c90a0e01ec254839084bb002c7e240df83da002c06f4243892254fa11fc0eb0b41047e1f18285023e155409580950769047e142812b000e102cab094351c0d038e6fd803f0dba038c10c83752b15038e6fd80e3082a08fa071c0071bf608641218ef1007a038c31785e507aa047c7c740e3910a01542df834f0b620374252875f01c6366a12dcd9b0a21090e778800707ea364410c423f892a0fa446a421983be3e0210ac22b000a144a0efc3b71bf50766b8d828b0b6241d20e8c59f0d621bc20a8c49d243901b6068815302a201b20d4c1a90d1a1e1c2f984690fd506a60d4868d158a271425a8cc883531a34af4957503521b7c003872b2e3506a634687872d6215d48478c950aaa06a20e1c033029106ee00e8db2831308042b441778c5e10a20b3c13f0579053e48b84f6827b0074325409d803a027209cc01d195504de00e95ec82570074afc41118312157a07ec1df20e503be00e8c9281c7155c21640db853208fa056c1ad0a51025e09c80af02060b8c16985391d823e7c8b080fd127d02567238006811b31dc97e8cf5136101be06d856e80cb070c0df81d080c708245b5814f0aa1017e6f181371d85012e7b486cf043100d62c89558802b01bcb164007806a001c1f1801d1d4e57e400a808d112209d200ac3e7006a0074003804b0aba005401993cd07d60bd200ac035000e005400e804b0aba536425b85370291012e01a800707d60f4c00e83e72bf2012c00a86ef08f20f8c22d862d08ea015c12a87fb071e0bbc007824306920fe4ad982fb00c500560258035000e0074afc8015080e017a00ac04b006a001c00e8065012a4c1c3cd8255003a516415880150159025601a800707c60074025806504aa18b41f383eb012a00cc22d855d057d025600e804b00ca09549448477006a001c12b8abf03b24024b67903680cb012c01a8007003a0d3c0328247236e039431580151afa1afc86682b1003218b41f38167106a40dc05d81d5012d019602593d500ae030c032814908ce137a032c035000e007402593d500ae0fac1e983e701320f8c1a785d5091600642da85c51fd6419404a8487037647a47ae8909014a096a025c3e308f6012c1f383eb0305012e02583eb07c6560c23d80330456123c149404b87d600d405783e707c656c4730817302ad001e003803500ca073c1b0801d00960194a88812b196e14fa032c699014e380400e834f000e095434c85ed0bfe4a242c293ff09ea410c032825d01c610c433540e38bda) (ReplayFast.packedGroup 6 0xfa4704832b02b2383c1708df8806f009c010828f00660114142819d1eba00dc160419d804e008414783e500660fa48a88cd922f5009e01381db023e085c0ce41db8042047c0198299042e3ae2013c1db023e008414291070ca60a448798027072e39a414c8f94842f113c02041db894a047a002c0050291047e0e188e5000e047c1f3828280130024736419d80664192013c0271bf905964fb92fc81fb076c20581fc803f06742cb8216802f005c0eb84a702920eec07f83c91b55005e253814903ae129c29681d725d2075c253800f0f22074427580170a620594205832501f9005e25388fb003e00cc0128f2b07b24522007c00f002e01dc2084265a36e00c212fc3bf006109763a384fd068a18da128c60b23d9091e2c4820504a908fe7078de3218e37fa11cceff04720f9417d8faa84733bfc01883f3000e008473893550fbe20f49c28fc307a20ffc1e791808303171404c400b80160602111c00b07110886005841a843f002c157421d8016091a0c9c00b032502660058098842f002c62f421180161252044c00b011101be005806e8417002c36a4201801631320ffc00b0aa507d6005826483c7002c2a241d3801613c20ddc00b13d906de00596c48367002c56b41ad80163dea0cfc00b130d06760058b888333002c86d4195801623120c1c00b122105ce00594b882cf002ca92416380161e6a0abc00b177d04f60058c108273002c5e3413780162f3a09ac00b03e9049e0058ab68237002c5f34119801630b208bc00b184d04460058bfa821b002c61040ef80162f6a076c00b026903ae005811881c3002c5d940cf80162f52064c00b152903160058ba8816b002c4d940ab8016260204ec00b12fd026e0058c18812f002c617408780162f72004c087000a00247394087889e0522004c10707c2113c1f180210a820024019821526523902004c3cf012e002c1f18021010e39c473584ab0012113c73b889710c2213c43f93bf2cda0fcc281834e8013021c7388e6b01360f8c0108e6f06da12ac016810702361f0c3e3800910fe12342674087813600b41f18021010e22f4055844f0d260272055cfc90a920bfa043c09b1f86021c0e1844f0082002c083836b0f2e410479d409d813622f47e0809d08de0e6c7d9409d9f820e947e2409b806638246ec88bd1c05025e2c483cf07ca0f8c01092e512c20e947048dd91bd20a5c70140938e3a3e7a020c041010707b41744049a5ca169a020c08300823c1475680491de2024c1f28e4081271b340b98003223a230433a871b07c60082020c0330126070c1f28441008239dc6ec8e6d232a38e2020c03307c2025c1e783e300420104366809a80830104769409b8e360e2c7638ec90b6e193c9a890a71c6d025e7f08e091d9a46547e6409387c23e2c0498f8907ca0f3c2208ebf1cc6145c7c24093874a077a045c3f30061020e78081c307c600844cb80331c163f9422584411d9e3f747e7802d27da3e7a020c3e1079e1104020404d801616c2025c00b009500ee1518011a15a07e4008403180160d3a008c3e50022013414f802105360a1401d8ed30e3a3aec2dc8ec300ba00c40198de280bb152c041403b850a0a7c14d8011009a0fa4010805d0a3e16e47aa8f611eb600ec3d2405d86e2008402e8fb10a9600ec041d0d311b101760108549078e3eac0ba88a90bc5013614f802105360a147608fa31ea616e41f28f9307d20dc41e3404787ca3ae2008c03300160a6c02286870d260b842b280110b562d0c2ee81ad0366045c22184491c0d0046a83800b053e0a6c05b80450d0e0b842b28047009a0bf4008844707820d3a026c00b22b2088c110805d009703741a74047808a0b841f280b7008e0dfc17c4047853e0084142829b018e4c1c34982e107aa0fa4023804b00ce3abc0a484cb0122015c586404b9efe3afc7b78f81020a3372023cfab1eb627747e18ecd00761fd446c402785323762010c0211fb23b4400e8e0d074a3f8c1d08faf07c23f7c1cd8fbb08de1b0c1f283cf1cea3f1c45e8fd108923f9c2be8fa080433b4400e8e0d005a0084220844f08963f447f38fdf03a612ac1e78fc680433e3c00e8e0d1f5e0084781823905f500860058ed1003a33047f180911fce4b3c32d85791f5e156c3cb83f719ea23140838f7d040e3f4200ec00b004208ac0198f03003a3ebc97385b11b220a1464d402180663c0c0ce801d80663c0c0028fe31da23e3c49087e5223a00e49b6820b1fa100460ff8201043e410a005c047082a0044005801d00664c4c010908b11ce052424c90ad089611048aa8027026e0c541e784bd00964a2402687d321ee418479490070e6623e2026d313003a00cc01081490932012c944844b088245540138137097a0f3c005908b215a00444738047082a41840338f29009a476a025c01d004200cc0a4844b004e103418a8cb70916002c24c801111ce015c85890a906da067a013c01d0066009c010c01d0066011c0058021235e007401984330041009e2d78148803b0ba402384150022002c00e80270d9602442bc857b0aee012c04180c5262642a495682ab295e38d47c440838b46009a025c0270122070a013c137081a012c019808301160524343856505c200cc008801d089e110c1f8802101de026c83e915b097a1c2c10e816303fe009a045c011003a0a9c0884083881a))) (q (q (ReplayFast.packedGroup 6 0xc1b181cb038e01ac5bf8201011200c465280712ae20dec7058b4f02fa4242035c04d00d6072c0598033002605f4afd80a680d703ec00380d700d602ea02fc1ad009a03ec00380d700060b74080805f016601ae13f805680bf04d407d81130926000c16e800701ae018c0b794851116221c444888d118e21cc3e788bf1166014429e818b049a06e4165815300d6017c091866d0e76138426180fd0171017e2499485110e206c34e874524120b1402f831c80d70b2c0b781350f020d4406a84cd094201aa07ed47701f6000c16e8007045e0b2c90083b102760cdc854821b0b02410c39d83e1031103ee0ac84c32e36128c275810901f60d7406b807102a204040d181152c2a03f20acd71f0212035c038810101f6165425181d700d213940ec849113920452084d71f094605640848c8700660134001840b273623420acc04d035a382a0a8c0d5017213240b7414f8d26115a084c4a301ae00cc0eb81090f2203c4012811f226213fc486411fae360fa41e4410981ae08540d6804d1f5903ee25180fb021a135cb8d81ad009a0464205813d026a035c03881a3013612441be8e2f2736417a07dd71f035a04641ae809709d6049c26484a303ae13940ec84912b8e026a07bc1892086086c3ff40d782122c6c04c80f70d8606b407d8b2506ba2c7c24982f1273e2bd40018ae32932222c421804d0062035c1bd838507060ffc1d3813b06ea062482182312545042604c80f70d8606b407d8b2506ba2c7c24982f1273e2bd4a4c888b118e21ac003845f0cca19b439d81f509120dec94490a90c2d03ee07d81091636026407b840b2c2a2c62084c09901f60bc407b840b163204241bd879910ae22b40b5410989ca4c3207dcb1f013203dc36181ad09260bc40e3871303fe2234459804d2c52024c31a40f7818603ec07b810580d215aa07dc0c32e3e2c7a07bc2f1018606a4592809901ee5b6420f8339085e2c7207bc2f1018606a459280990f02140c58d848d0a8e5b5c00a888b110e2c640cb80d110d621cc57a80f706f64a24b60861681af035c47980c281ef1cf40f183b111ee2c7206bc0d705e21b0c2498039009a58b4445884300060ebc07b803309323c9207bc4991c5d035e178850300d223cc061804d035a124c9cf8af5001612641cc40bd8c3258b201cc6c3007102b627580310c5603a406e891713fd01de019807700f6198c20c95bf05c5029632c868102c5028624985912c5219b4af4408f898622d2039c611100622dc2b882470c7101ae37c806b02f61c9c60490e50d421a7c3fe406da31e222445f87cf110e206c0e3878102f61c9c4d88c0925fa028c082849b04c501ae40d878102f61be497e8727068e0cec6049035225e19441ad405f84b200ea00dc06b0035014635283070b261b6201ac4930069013e0038020808f10bc11981ab097500ee01d82a68073165c0c04037833e3e32015c0371862040408c80391852011c55c9243111a22cc443881b21fa132c084878108ca26e44db805f1782184406889e527f248f415a82b3262e00ac050804f0b72176426e806d00a22ff45558261068d017e01b8c31023200e461480471572490c44488bf110e206c2658781055a13740288bfd1556302431e86f90b0e0c6413185d905aa1c92028c037186200e461480471572132c080811923d218ec60983b10a75011e271815f023200e461487810202011c60983bf245a47f407d875d0ebe107c21780ad0812306c9448547091a222c43586ad21522fa2023c4e302be00e461481010232011c25d842f2dae306a023c1190c1e057c01b8c3102020ec41fd8857115a4fdc6838b7e806f42b401b40398232102c609860f020213ac55c81bf007230c43ba80d324de030c022cab30ea617e418640398072181418d403989d62ae408081bf0f1604642058c130c1e034c26b8b7f014a03dc3dd885707fa0df40a88c1a806f000c5bf402d8006022200fc71b0072160c28f897c8007000c01688e51ebe023c142801f029e0e3401f83d5039613ac1f4846b18d2109c0ae80310dba0fba00fc149000600b47af88e500420a141f2801f061e13dc1f4873b01223ae414a85ac803f000c01688e507d2128c001802d11ca0a147af83e500620f542528499006e0dc400f804d0a4a4f94139873c803f00b40018f5f11ca0a141b3801f02b6035c27b82532b0500de2528003005a239425183d500620a147af83e5011e024422183670e1600dc8a8815b0396245c63485bf0f960fba01bc28509ee082c7f5402d800e0fac251811e8007000c01682851d3e3a8c02282c1011e00cc297402d8006001c1f18ebf1f0200cc0a4802d1f220fac287876703cd00b61f1800302920244ad140038006070c013c4a3000d000e0e18027006e00cc2b18033006e122c013809f00420a140488c5b034e08ac1f2805f07aa0fa48c0906d000608fc6fe883b02ea0b0a001c05123ee00b40ba80030f861f1c3e287c9223a20f443f87af106e230403981750a921c7426990c70cf219d43be89e9017a3e9c28f80cd077100de01b8033004e011c01b8ec1006600846fe8027050a02440d3855b0ca6196c2bc8fa3032a1b0c2a48ee905ca081c7cc4037804e0a1401b8091034e156c32d8579032a0f9417282071a2100de0138021051e00cc022828507ca00dc6f18e0b1bee37fc87382c102da) (ReplayFast.packedGroup 6 0x1ae005818500360004035848d156101ae005818500c6011c000801b01f6035c018929300d6132c246807101362fdc4f2806c80d7123460e40638002006c005806b01721234031842f022901ae000848b003601ac0b7848d13960452035c04701aa1bdc09a80010036002c43a841f00c71234b6c8114808f06a40054001801606a407280d701f6002c00d8047010a018c000806b181a060c50c8509021a48f45dd862b01d2022e252805e80d700041f980f48003006c0c1800b01ca0004035813d020a4f42035c001012e006c0c180fb010a018c0238a190a12221c43981272a96107c8f983b101ca2234849806b01ae01c407c80d102ae03dc39e406b894a002a000c0fb011601ac072801b030603ec0428063008e2864284888d1166424c44388731116210c06b808d2b96165403883af2256000441893db23e503de24192a280d7039400d80fb010a018c06b80f701ae006c03580851576060c07d8063008e2864284888d01ca22ccb98837b0306305439e83b1139e165427e40f780e24b4a07ac047010a0434072801b030603ec03180d72e623032072c08502de006c0c180fb00c6011c50c8509110e21cc05c80d52a96107c00584a5029d033607d8030810b03ec0b680470036035c001808503321464b16859500e2222c44680151086424c45980cd075e02344f195ca810b05b4023801b0306035c0018505111622344219093116603940868c25017216540428071011a00541d780cd1279039600d818301f6141444688b3110e21cc44588430016001c06b800301ca06340de81c701e204d416e80d50166165429e80c723e201a412683b1075a0fc41bd81f481cb006c0c18505111a22cc849816d01ae000c000808d026a0b7429e80c7049a039403480b281cb03ec06b81350b2a006c969837b03ea3774752818f1d51023603880f48003006c0c18505111a424c445884301ae000c0008135012e01c437b911301f204f4065819701a20334b5c8157076218ac204837b075a0ea42c7893c8003006c0c18505111a22cc44388730016035c00185950a7a572c8f3860f011a0d4419180d5000209340fe80850f6220f444a9385095a107c21081152546125c240408d8b2a479c305860f0a0a223445984fd1116210c0388015075e065c06696b924a642dc9b840858b16176431a404781ae011c03880fb008e01a400d818301ae000c09a82dd01aa1654059806302de133428691e71116221c44486111086206c3e7824d03c6504c1bd82cb011a0e9a035c183012e03545e189792c59011e042801b030603949e881c700d6035c286888d212603e406580f7024e2abc969862b008d03de072801b0306071c286888d212603d404f880c810b006c07281c700d6060c07d80d701ee00c4286922d111a1d7c84980f9019603441eb808502ad03de0938a8b01a20052072c06b00060b740b780b582be031c27191c480d7006c0c180fb01ae0824035813501aa341444688b30b2a48cc29e837b03c60932035c01b03064f4407d820901ae1434446909301f203440358097182a2f0c1df873d010b0dec2ca923280d703ec104801b03061434446909301f2034406580d71116210c9e8806b010a16541d4815706f6078a042c0d706ca165400d8003016a02240bc813d02ae480c088406b8036132c0c180fb04121434446909301f2034406593d100a248cc023c37b008d014630493a1027a18ac0ab404781f60f5c018401b801603ec06b8113022e014410481a918561dd4b989571181e2ef4035801b077e13740f1804701c9006e0898117041230ac3ba9571177a5cc460780710b2a26bc4d68c1f2baa055437b80850966552c1d8873d06f60eb442488430f8222c400d80f52b96214c05193850bb2175c306811d0f5210943ed40858eea5cc4038859510ee21e4421886b212622cc1d683af003603e407a95cb10a6066c2ec912b0c1a20c43cf889508e20e02035c48b01f6035c02882090226045c00581a918561dd4b988c0f2ae22ef431580e900bf1a4c2b585110ddd014607d81428057000c05d80b31c69002e02f81ad01f6035c0358063001630a408c802b15721e04ab8973118462c1c0388bc118265b544e68dcd2752555c31580e91116033405187471086273c1d890cb081220f41bd883111b20eaa005c0fb02e603f4035806300be06b400380d70202045c55a9571177a002c1bd805103722fe4042848b092213cca2f827f0291021608b8071075a21044248843103621a43f987c1116203e407a947f0c6a13f40cd874b08e6305c866945f058a081418c9097010a0902028c04d09d2035a005c0fb0202035c035806300be05cc08b9731181e55c45de80e90c562ad403880fd035a013439e83b104be002c0fa8c1f078203dc5f295ab1ff21a9403880511b46233446788cb0f7e211c3f988b301ea47cc122825128fd03de0039477037203dc0b188f90e2238c4242803328f9040602f80d701f605cc07e806b194a104c1bd81010236049c084815701a20a22084c0310372078c39e8111021a0ec4188410181f6013406b8ca506f6124c03894991116210ca4d83750062018c0d6800700060054918962901961824336840904be0f4439d8a191c6200cc82740fd81f6017c0d6804d01ae000c5bd8b7f011201c42498e0b2c5200cc181406b80be06b402680fb01ae)) (q (ReplayFast.packedGroup 6 0x146016801703520142012c003001601b41b782370f22129c0eb80250119005e0d4801717b100b6016808706ba033c029c35d000e002c0368b9d00be022a016c053018a1c4c0168015019e04c40bf402d801601b402980c50e2600b40018025019e03cc00d40538e26014c00a80ef019e0c14251817f1f1204cc248813680a70bac016800b00da014c3c881d7094e02360e8800f045204b447d8531208607e41d981210b35014e001871300a603241a0800b00da1de401680eb000e033c265924311121f3c0fc82ab013e04142f0405389ce13ac00d80ce80a3023c19a877908160144112860f09d60a342298053104616441a381e50d3a4c02028c08f066a581c04781c508160144005806d09d62a3437482c5011a16440eb84a324fe07e41738ba70cda0c14106408d88162f24031d71b09ae026c5e24051a60e000c00d8b53005a10041b780852c0e102c5a8401ba60e023c005806d0036014413c8087178602340318a98811b09e400a83332aa647442638bd3091a06145e84051803600540478051011a03ac04e80ab248e0322046d307011e1be4005806d012e0234545833b0996490c443888903f2206c45f81650cda44ba046d109011a024c2628a91030a12345474097a60e2dac047800b00da0a340fc8acc81270cd48e8405180a2006a046c3352aa5006e983800b00da10045ab836f010a554c93e801b0916130c05783bd0289005600a808c811f023c5da8097002a024c5d8409ba492209445f882b108e2014aa5866d083e128c22b4097811e2ed41ae805f1761023e0498bb103522edc04780e106be002c036930700c62eb48848a8881270d7488c8bb7012613ac5444093975a03841af83412c0e102c5d7408f80062d32046c03517bd022e0d4805d80ba002c03681f92aed017e04793070126017c046808480bf124caa9805f0115024e016800b2c7201b2047c6990029022e005806d002a0c3c98380850006022c0578b4b06662d34a4381af22a9017e02f808d802a140c003873b07d2002c0368503000e4b0202fc08d0cda34aa00ad307011a00d4005806d1786021c24989332aa60c145d5808f1532005402f408f801601b419e833316ae03cc5db408d806a09e400190ad06dd022e0e48503000e1a941828d1f011e4f5a01ac0350116000c1b7408b806a002c036808b0bd60a32045c035260e146c1264051801601b4281800725dd00d602880ef006a002c036805d00c70aec00a80b3027e136a02ec00316a901460288035038e002c036805d09260054b16888d112622cc416805f00c634044078359060a2d2c5d280c109b5018e005806d09b6018c059808580062d3a031c00b00da04fc15d859121ba2d3a02fc1cb02620ca43f7405d82ae072c0e3800b00da124c36b80c502621fbc03483290196468497940158196073465b848b00d20052028d137006b00d454b80c912362474005806d038e1ddc249859125e248c4b14888d0ce219bc459889521ba18d43ef80af0e3a07c40fc8ef2806b4c1c01a851b02ad00d6983801b050a132c005806d22122f040fc84930b2200d402f9629000a1c7478891611e1d006e0019109169d002e1159307000201b4005801b00a208dc2ca835d04f213ac205828d00c60892028c01b0016000c03680710b2a014402e800716a6031c042826d1c150216028800b00ba000c5a980c70422275a02ec4eb00a3006c03680010f060714b98859500e2002c001805d00622d4c54990ad17b249241a08827105647343f887bf0c1203e4065808b0036002c000806d009a01445eb405d80020d742058bcb151a492441387f103ae102c00d800100da139497a88d51792014602b820500a1006e005800100da03ac067835d010e13ac064924910561efc497840b0271002e000806d001608d407781a9010e146c064801b2aa60cd427380e0801700043c2806d010a017400590eb126620ac00d888f0a8e01c492b8a8f152e5b640c281a9083e2a4419c8a98801701742818031000201b4184800b1a92023454b400b80da0004184800316aa02bc252800a80bb140c01880070002000c036851b00ba0c2404990ad09da1a645aa8e232c55024e5ef808d8d2612942b586ef039a096a02ec001010a000c03690eb10561efc41387f10a36140c003802103921e14038808d0b2a0784122809f0146049410281ed0c16015c02e800504220532042c00100060dbc6a4828d0a3642b413c406d80da2bec04284eb14b5021604293070001021619081bf013201b457d835d16021dd4924840b240e2bda036c08516020c8404c806d0186140c00380a0810b4c1c000806d010a146c52d802b016a2be4474408580062b72036cdb70006000456e81a91602146c6a48a5a80d7183c42940638c1e0d048e640058b5e001202fd557012658a2028c3092d55011e001802b009a00da015c16d000601346a4819f1c6a13ac0e5802b28ee49fc00380211d9e00cc0098f010a9a13647e7810b09de057c07f94a88037122c005c1490a2a1a12000c00b019a1a4c000848b0016006c0788221034a017a00dc3f300d6006c03181c7008e060c000848b0016035c001845d08b2130c20f850b00da0434038923d0b2a273402880cb00bd01b60e381830a1622344599093110e21cc038808d01f2065c8d584b1095e097404b406b801601ac0e5891f283d) (q (ReplayFast.packedGroup 6 0xfe15681ee800f001c72b403d800e396201dc2ad15a5002e6f8800a806f4a8c005403584ee002a016c0071e0100a6109800a804f001c77a4025800e3bf2011c0071d5900860038de8803f001c778401d800e3c1200dc0071ded005e850800a8027001c77d400d9de6001e0f682e3000e0f9400b8003000e001400981ed25ca008c4eb802705561674251800c802f001c0028020800f001c00981ed003a4b92003c007002607b400e4007803e008400b801303da0ba4983865f004a009c003851d000625b404c80010f06122c1668aa701762b8457580af0666006a003c017004207b4174865f004a001c3f68013196e5b84155803b21e20ae426881d70095001e0f682e900262a9c003803b0d3607a2012c013196e1a6c70e4021802607b412b401f8026381a00bc017002607b417484e7039602ec65b84d0803b168c1744017a60e0074001801303da0ba40a48091002e1a4c013801f1c6a00da00fc1ed00260ba40a4809125ca128c0f682ab0042004c054800307d20f5475c82390e424d3c0218fc4802f002c00e81ed00260ba40a4809125ca0264308848b058a0b343f78aa7037a005c0248eb924622cca00bc007000206a464d80170fb100760f68013078600741f581ed002602a4001801f004a00841389140803f007c00181ed002602a423e81f30fca20e446c8020803f00741f4800300423b0c7d8801f1f55009600981ed00f1007600e80238026052200ec023002607b403c801d1d86399c7d8843b07ce3eaa00ec1ed0006004c00e8d9100f1007600e80238006364200ec00303da11f471e80210fc2228c3ef883d00063ec47618e67003e3eac28783d10bb63e9a009c02500d200740ef8013004600bc2758c8700524464205800300fa02240ee85330c1e034c94b89c306fa2e3a014c1d7042e49fa012c01d07c607b41f282aa803b004c2058c872736008c1b44013800e008c0f68003002600740188041089e112434c845107ca0f3c1dd91fd238a31641ca401d83da55dc00e801304ca009401f80ad09ed0096983801d002607b401280230006087402c803101d218ac13282e905c6029464d8029008e148c21b402980f6361409781b100ee2574169856c803b07b4abb80250006008c0da87df107a004c0038029003a00c41f983e907aa00b40e59137077a4a84245815b05ee4342016c003004a0e3427b80810cc20ee442d8fa68053535400980830006008c0f680af260e0b8c349802909160582014c2c500ca0224005861100d20d3405f81ef059a48c453b4013806a0f9401a8013005a1b1c10e40138052002c01a9307016e00fc012806903da00b404c80130002030c36380e30b8a00c41ea83052c760bcc18f402d806a02dc011859b0206001c0f68689005900d600381ed055500be6d5814101e1008e01180298d26020a011c1ed0052001401181d7190e00bc04881cd0b6613948da87a30ea6472a011c007006a07b401481b70a4a000c03d858900d200c404180910aae1b2c0b38023039a0d2c2bb806f01ba14b408782ab037a0754044807502d20cbc1ee403583da00a412592a3006207b4014824b005e02440b3823c805f00142519076805301341088029023e00c2014c88500aa16fc06e87570ebe074c1744025805e0164115807f005207b401a803d000608540128069004216943f2883911b2086411d82111f5900f602c800706ba00640eb812d077649fc03082270256099cafe4035805e01641158035000e00640eb8186806b08ac9838001000600940f682a5004200f464d8089006a3d747c68e730612235c49882d8807b08ac1528c9b009900d6115819e805f08ac012821100ad00b60f683c5000607dc88f8ffc804b0094115806903da038a012c22b029608ac00281ed0d8e408401e804d012a1b1c4428003045a0fa41ea811f006200bc3ab875f03a6080c010934f1e6d006eaa98001041e005400540178002554c04c84bf0076096405e4015ac5a223c039400b802e446400a801700165c7c5e0400b802a005c28180df06ba2f0c0058bbb0992055c2c886c309460214272801b0922321c5dc401ba0ea00140c9845c8017005c005804500d9005e00b801b006a36dc00d8017002a002c0368035004a021200dc017002a4c1c0298bc2802f00549838bbc802b002c0368003002e017400a805f16a607e40169577003500b602e8017002a017c016805115260d04005806d00062d4c0fc85911f3e00147b540518006017400b801500be01445a9405d80ba0d7401684eb03ae128c643927f010e018c13c8bd100d62eaa043c02d051a2a3c543806b892204a2031c05d0946075c93f8c87005a07041a08063050e07ac2c8824280c70704005806d2a0e01a4924882b0f7e444c186809b23661d4c20585f9178901761ae801717be13ac54b834106ba005c01681e517be01742058bc880bb1e0cb048829116620ac42e87bf038a1e64889839d00d500565eb805d0029006e00a8bd8802f018c00b8003061e139c00d406380c6005c001836f015e06a48848b5680c7002c036802583f21a4c1744017804a000c5a9801700a3031c005812f00d900962758017802e1a4c005806d000658e45a94017894e005c005806d010e014200bc02d004a005c00180af0816226c03140878f22074447d8531208607e421a828104de0aa40d083e9134d) (ReplayFast.packedGroup 5 0x130700020014001804d000a052428a83c90d0a00aa001c001000a12940264001800205240028003006600b401b8dab00030004003800500062a9c2538031006e3e32003c005000600cc01684a7006d00060028001094a0022000c005000e455400080030092122c022803f094a002c006955f128a00f2006c005000600fc005800100960c2401880112aa6004ca4380228017001400180010042002c884955301b200741998031290e0052003c005000600cc01684a5006d001600380050385001e003800500360092003c0050292001c275800503ae04b41ae80330b36007c01680250da2003c01c800c801f075c00782550dde00ec78c81cd0052005c01a841c800f00140a48003000a00cc00f802d004a1b4400c80430022001c0e5839f007e009c0098699008100660028033004a00bc01640138026442400c400589460012004c009008d012e004814680930024073404580120222021c0090d2d00fe00480ae807b00245b440398012150a01bc009033d00c60048e34805700241c6402380124592010c00912d900760048af0803300245d1401580122b82009c00916fd004600482d880170024575400780122e6a002c0070122001400580110492008c013801d007a0fdc316810700250046004800b0062000c00380050112122c1278037002212940bb86532ad207ec00a81dc8023002464d821e8017001c04880a6800f0954005849d2512001c01982172b05001e10b8006801709540058033042e560c24c928880170024001803104aa02242458257005a085c034807b027e00440038591007e002c4ff840700ed004624f9289000d002602280430012013400c802d1f3e00cc00882e11ce63b3c7c6817100424c1c0a48067089e5b3405891708033002402181810b8a00e40768071003200cc0088dfd1bb237ec0108de302e206ca010c009008644dc0154019808600240c080390b8a03b4038804d00ae008413f801900860024026802d004a06041cf8215004d01160218009009a010417480110066010c004804d20ca336c75c83db2b464c1c0b880430012013401581b31f5a541c06d804e8037001401383a10726008402d801a801307e4004804300920ba411180910aae02dc1ea8043039a16cc022404980120ba40e782aa808b06ec0184009805a008c1428045009200941cf8027079e0f8c22483e507c2184c004404984ae113c00384990601011612b801f005a008c00e804122221b3401383c5000e06441cf8301002611d401240438d26010a017c39f005e009a021c2e9006615aa01dc4a70075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32699 : (runProg 6 (evenMask 217) (s32699,get4 s32699 0) p32699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32699 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R Z7657 u92 92),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),Z4773,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 Z2006 104),Z5686,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2797,(R (R Z6797 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z194,Z3746,Z194,Z194⟩,⟨Z1074,Z5085,Z1074,Z1074⟩,⟨Z2236,(R (R Z6047 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u90 Z2995 90),(R Z6987 u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4008,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z5221,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6226,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3152 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4359,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1791,Z5372,Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R Z6528 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7699 u94 94),(R u65 Z30 65)⟩,⟨Z964,Z4800,Z964,Z964⟩,⟨Z2095,Z5744,Z2095,Z2095⟩,⟨(R u127 Z2841 127),Z6848,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,Z3810,Z249,Z249⟩,⟨(R (R Z1123 u88 88) u94 94),Z5125,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u106 Z2280 106),Z6095,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3023 63),Z7025,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4140,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1491,Z5265,Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z6311,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3197,Z7268,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4504,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1833 36),Z5416,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2684,Z6595,Z2684,Z2684⟩,⟨Z3320,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,Z7736,(R u65 Z64 65)⟩,⟨(R Z993 u24 24),Z4854,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u106 Z2164 106),Z5834,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2891 104),(R (R Z6903 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z290,Z3848,Z290,Z290⟩,⟨(R Z1180 u88 88),Z5168,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,(R Z6132 u74 74),Z2347,Z2347⟩,⟨Z3068,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z609 76),Z4211,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1516,Z5308,Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4632,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),Z5462,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),Z6672,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3399,(R (R Z7541 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,Z7789,(R u65 Z128 65)⟩,⟨Z1038,Z5062,Z1038,Z1038⟩,⟨Z2191,(R Z5959 u74 74),Z2191,Z2191⟩,⟨(R u113 Z2952 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1323 90),Z5196,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u102 Z2382 102),(R (R Z6178 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3108,(R Z7134 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4272,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5348,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2574 113),Z6412,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3255 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5587,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2777 u38 38),(R Z6731 u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3491,(R (R Z7563 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z7675 u92 92),(R u1 Z12 1)⟩,⟨Z939,Z4780,Z939,Z939⟩,⟨Z2029,Z5707,Z2029,Z2029⟩,⟨Z2806,(R (R Z6802 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1082,Z5090,Z1082,Z1082⟩,⟨Z2241,(R Z6059 u94 94),Z2241,Z2241⟩,⟨Z3002,(R Z6991 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z4036,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1412,Z5243,Z1412,Z1412⟩,⟨Z2477,Z6244,Z2477,Z2477⟩,⟨(R u127 Z3163 127),(R Z7235 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4428,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1812 u100 100),Z5396,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,Z6547,Z2647,Z2647⟩,⟨(R u127 Z3292 127),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R Z7706 u94 94),Z35⟩,⟨Z969,Z4807,Z969,Z969⟩,⟨(R Z2105 u42 42),Z5748,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z2850 127),Z6853,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3817,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1127 u94 94),Z5135,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2295,(R Z6103 u74 74),Z2295,Z2295⟩,⟨(R u63 Z3031 63),Z7031,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4168,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1495 u94 94),Z5287,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),Z6344,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3208,Z7290,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z746 79),Z4532,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5440,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R Z2694 u100 100),Z6611,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3326,(R (R Z7526 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,Z7742,(R u65 Z71 65)⟩,⟨Z1000,Z4858,Z1000,Z1000⟩,⟨(R u106 Z2170 106),Z5856,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u104 Z2902 104),Z6911,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R Z1259 u26 26),Z5182,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,(R Z6140 u74 74),Z2358,Z2358⟩,⟨Z3084,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4236,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5312,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),(R Z7349 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4648,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),Z5486,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2738 113),Z6691,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3417,(R (R Z7545 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7803,Z141⟩,⟨Z1052,Z5069,Z1052,Z1052⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨(R u113 Z2958 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),Z5203,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨(R u102 Z2388 102),Z6196,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3118,(R (R Z7174 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z660 79),Z4298,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5352,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2593,(R Z6454 u92 92),Z2593,Z2593⟩,⟨(R u127 Z3259 127),Z7456,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4732,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5606,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2782 102),(R (R Z6750 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3498,(R Z7580 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R Z7683 u92 92),(R u65 Z20 65)⟩,⟨Z949,Z4784,Z949,Z949⟩,⟨(R u104 Z2064 104),Z5729,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2815 63),(R (R Z6818 u92 92) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1086,Z5097,Z1086,Z1086⟩,⟨(R u36 Z2250 36),Z6071,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u90 Z3006 90),Z7003,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1453,Z5254,Z1453,Z1453⟩,⟨(R u104 Z2497 104),Z6272,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3175,(R Z7244 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4456,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5407,Z1817,Z1817⟩,⟨(R u36 Z2664 36),Z6562,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3296 127),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7711 u94 94),(R u1 Z39 1)⟩,⟨Z974,Z4812,Z974,Z974⟩,⟨(R u106 Z2112 106),Z5752,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2880 u40 40),Z6878,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z277 102),Z3828,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1150 u24 24),Z5142,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2318,(R Z6112 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3049 127),(R Z7043 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4184,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1502,Z5300,Z1502,Z1502⟩,⟨(R u113 Z2532 113),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z750 79),Z4540,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5450,Z1871,Z1871⟩,⟨(R Z2698 u100 100),Z6623,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3372,(R (R Z7530 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7764,(R u1 Z92 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4894,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u106 Z2179 106),Z5863,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2921 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),Z5187,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2372 u38 38),(R Z6152 u74 74),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3091,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z619 15),Z4245,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5319,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4686,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5498,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2745 113),Z6712,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3456,(R (R Z7555 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3724,Z7814,(R u36 Z160 36)⟩,⟨Z1059,Z5073,Z1059,Z1059⟩,⟨Z2212,(R Z6031 u74 74),Z2212,Z2212⟩,⟨Z2976,(R (R Z6955 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),Z3970,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1356,Z5207,Z1356,Z1356⟩,⟨(R u102 Z2394 102),Z6203,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3122 u92 92),(R (R (R Z7203 u24 24) u88 88) u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z688,Z4308,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5360,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),(R Z6488 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3264,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z886 u26 26),Z4756,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1975 102),Z5648,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2789 102),(R Z6768 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3510,(R (R Z7638 u92 92) u94 94),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R Z7693 u94 94),(R u65 Z25 65)⟩,⟨Z960,Z4794,Z960,Z960⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5740,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2826 63),Z6839,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3771,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1096,Z5101,Z1096,Z1096⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6080,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z7012,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4128,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1470,Z5260,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6292,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3191,Z7255,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z734 15),Z4472,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1826 36),Z5412,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2669,Z6571,Z2669,Z2669⟩,⟨(R u127 Z3300 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7728 u94 94),(R u1 Z43 1)⟩,⟨Z984,Z4838,Z984,Z984⟩,⟨(R u106 Z2119 106),Z5827,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6887 u24 24) u74 74) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z286 102),Z3832,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,Z5146,Z1168,Z1168⟩,⟨Z2342,(R Z6120 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3057 127),(R Z7064 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4192,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,Z5304,Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3227 u94 94),(R (R Z7315 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z754 79),Z4547,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z5458,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),Z6659,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3380,(R (R Z7536 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,Z7772,(R u65 Z117 65)⟩,⟨Z1023,Z5057,Z1023,Z1023⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5868,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u113 Z2940 113),Z6928,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5191,Z1273,Z1273⟩,⟨Z2377,(R Z6164 u74 74),Z2377,Z2377⟩,⟨Z3096,(R (R Z7114 u74 74) u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),Z4252,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z5340,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4704,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1957 102),Z5505,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2764,(R (R Z6717 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3464,(R (R Z7559 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3738,Z7852,(R u76 Z178 76)⟩,⟨Z1069,Z5080,Z1069,Z1069⟩,⟨Z2224,Z6042,Z2224,Z2224⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6971 u92 92) u94 94),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1388 u92 92),Z5217,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6212,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3128 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z4328,Z694,Z694⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5367,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2623 113),(R Z6503 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3268 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u90 Z901 90),Z4768,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1999 u40 40),Z5659,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u102 Z2793 102),(R (R Z6793 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3522,(R Z7643 u92 92),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R Z7658 u92 92),(R u1 Z5 1)⟩,⟨Z913,Z4776,Z913,Z913⟩,⟨(R u104 Z2007 104),Z5694,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u102 Z2798 102),(R (R Z6798 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3749,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1075,Z5086,Z1075,Z1075⟩,⟨Z2237,(R (R Z6048 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u106 Z2997 106),(R Z6988 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,⟨Z1399,Z5235,Z1399,Z1399⟩,⟨Z2454,Z6227,Z2454,Z2454⟩,⟨(R u127 Z3153 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4360,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1808,Z5393,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6532 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7700 u94 94),(R u65 Z31 65)⟩,⟨Z965,Z4801,Z965,Z965⟩,⟨Z2096,Z5745,Z2096,Z2096⟩,⟨(R u127 Z2846 127),Z6850,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,⟨(R (R Z1124 u88 88) u94 94),Z5126,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6096,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3024 63),Z7026,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4144,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1492,Z5266,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6312,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3198,Z7269,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),Z4508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1834 36),Z5417,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2686,Z6596,Z2686,Z2686⟩,⟨Z3321,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,Z7737,(R u65 Z65 65)⟩,⟨(R Z995 u24 24),Z4855,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2165 106),Z5837,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2896,(R Z6906 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z291 102),Z3854,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,Z5171,Z1181,Z1181⟩,⟨Z2348,(R Z6135 u74 74),Z2348,Z2348⟩,⟨Z3071,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4212,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1520,Z5309,Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),Z7328,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),Z5463,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z6675,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3412,(R (R Z7542 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z7792,(R u65 Z129 65)⟩,⟨Z1046,Z5065,Z1046,Z1046⟩,⟨Z2192,Z5964,Z2192,Z2192⟩,⟨(R u113 Z2953 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),Z5197,(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨(R u102 Z2383 102),(R (R Z6179 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3109,(R Z7135 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z657 79),Z4284,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),(R Z7434 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4720,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5597,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2778 u38 38),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3493,(R (R Z7564 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,(R Z7676 u92 92),(R u1 Z15 1)⟩,⟨Z940,Z4781,Z940,Z940⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5726,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2808 63),(R (R Z6803 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1083,Z5091,Z1083,Z1083⟩,⟨Z2242,(R Z6060 u94 94),Z2242,Z2242⟩,⟨(R u106 Z3003 106),Z6992,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5244,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R Z2478 u40 40),(R Z6248 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3164 127),(R Z7236 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4440,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1813 u100 100),Z5404,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2660,Z6548,Z2660,Z2660⟩,⟨(R u127 Z3293 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7707 u94 94),(R u1 Z36 1)⟩,⟨Z970,Z4809,Z970,Z970⟩,⟨(R Z2107 u42 42),Z5749,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2852 127),Z6859,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3823,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5136,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2300,(R Z6104 u74 74),Z2300,Z2300⟩,⟨(R u63 Z3036 63),Z7036,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),Z5289,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z6348,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3211,Z7292,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5442,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨Z2695,Z6612,Z2695,Z2695⟩,⟨Z3327,(R (R Z7527 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3661,Z7747,(R Z87 u74 74)⟩,⟨Z1006,Z4879,Z1006,Z1006⟩,⟨(R u106 Z2173 106),Z5857,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2907 u88 88),Z6914,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R Z1260 u26 26),Z5183,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,(R Z6147 u74 74),Z2364,Z2364⟩,⟨Z3085,(R (R (R Z7090 u24 24) u74 74) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4240,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5314,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3241 63),(R Z7350 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4678,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1911,Z5487,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6695,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3418,(R (R Z7552 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z147,Z3719,Z7806,Z147⟩,⟨Z1053,Z5070,Z1053,Z1053⟩,⟨Z2205,Z5999,Z2205,Z2205⟩,⟨Z2961,(R (R Z6951 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z349,Z3886,Z349,Z349⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨(R u102 Z2389 102),Z6198,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3119 u92 92),Z7178,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z669,Z4300,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5355,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6456 u92 92),Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z7459,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4751,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5607,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2783,Z6754,Z2783,Z2783⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7685 u92 92),(R u65 Z21 65)⟩,⟨Z950,Z4786,Z950,Z950⟩,⟨(R u104 Z2066 104),Z5730,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2820 63),(R Z6829 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,Z5098,Z1093,Z1093⟩,⟨(R u36 Z2259 36),Z6072,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z7004,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1456,Z5255,Z1456,Z1456⟩,⟨(R u104 Z2498 104),Z6279,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3177,Z7248,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),Z4460,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1820 36),Z5408,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2665,Z6563,Z2665,Z2665⟩,⟨(R u127 Z3297 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7724 u94 94),(R u1 Z40 1)⟩,⟨Z978,Z4827,Z978,Z978⟩,⟨(R u106 Z2113 106),Z5823,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2881 u24 24),Z6880,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z281,Z3829,Z281,Z281⟩,⟨(R Z1153 u24 24),Z5143,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3050 127),(R Z7044 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4188,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,Z5301,Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,(R (R Z7310 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),Z4541,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z5451,Z1886,Z1886⟩,⟨(R Z2699 u100 100),Z6624,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3375,(R (R Z7531 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7766,(R u1 Z104 1)⟩,⟨(R Z1020 u92 92),Z4899,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u106 Z2183 106),Z5864,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2927 49),Z6919,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5188,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6155 u74 74),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3092,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z621 15),Z4246,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5323,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4688,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5502,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2750,(R Z6713 u74 74),Z2750,Z2750⟩,⟨Z3458,(R (R Z7556 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3733,Z7840,(R Z162 u12 12)⟩,⟨Z1063,Z5075,Z1063,Z1063⟩,⟨Z2214,(R Z6032 u74 74),Z2214,Z2214⟩,⟨(R Z2986 u42 42),(R (R Z6956 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z375 u40 40),Z3980,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1364,Z5209,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6204,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3123 u92 92),(R (R (R Z7204 u24 24) u88 88) u94 94),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5361,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6492 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z887,Z4757,Z887,Z887⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨Z2790,Z6775,Z2790,Z2790⟩,⟨Z3515,(R (R Z7639 u92 92) u94 94),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7694 u94 94),(R u65 Z26 65)⟩,⟨Z961,Z4795,Z961,Z961⟩,⟨(R u104 Z2076 104),Z5741,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2834 127),Z6843,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,Z5115,Z1108,Z1108⟩,⟨Z2274,Z6084,Z2274,Z2274⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7014,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4129,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1471,Z5262,Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3194,Z7256,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),Z4484,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1827 36),Z5413,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2678,Z6572,Z2678,Z2678⟩,⟨Z3316,(R (R (R Z7517 u24 24) u88 88) u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7730 u94 94),(R u1 Z44 1)⟩,⟨Z985,Z4848,Z985,Z985⟩,⟨Z2122,Z5828,Z2122,Z2122⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6889 u74 74) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨(R Z1176 u88 88),Z5147,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,(R (R Z6124 u74 74) u92 92),Z2343,Z2343⟩,⟨(R u127 Z3061 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4204,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z5305,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3228 u94 94),(R (R Z7316 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),Z4548,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5459,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2712 49),Z6667,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3392,(R (R Z7537 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7773,(R u65 Z118 65)⟩,⟨Z1025,Z5058,Z1025,Z1025⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5870,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u113 Z2943 113),Z6929,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,Z5192,Z1277,Z1277⟩,⟨Z2378,(R Z6168 u74 74),Z2378,Z2378⟩,⟨Z3099,(R (R Z7115 u74 74) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),Z4256,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),Z5341,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2571 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3252 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4708,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1958 102),Z5506,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2768,(R Z6719 u92 92),Z2768,Z2768⟩,⟨Z3465,(R (R Z7560 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3739,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1070,Z5082,Z1070,Z1070⟩,⟨Z2229,Z6043,Z2229,Z2229⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6978 u92 92),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4004,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),Z5218,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6219,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3136 63),(R (R Z7209 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z695,Z4340,Z695,Z695⟩,⟨Z1765,Z5369,Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z6504 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z904 90),Z4769,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2001 u40 40),Z5660,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2794,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2794,Z2794⟩,⟨Z3524,(R Z7649 u92 92),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3543,(R Z7665 u92 92),(R u1 Z7 1)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨(R u104 Z2009 104),Z5704,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2799 102),(R (R Z6800 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨Z2238,Z6052,Z2238,Z2238⟩,⟨(R u90 Z2998 90),(R Z6989 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4028,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨(R Z2475 u40 40),Z6228,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3154 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4364,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1809,Z5394,Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6536,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R Z7701 u94 94),(R u65 Z32 65)⟩,⟨Z966,Z4802,Z966,Z966⟩,⟨Z2102,Z5746,Z2102,Z2102⟩,⟨(R u127 Z2847 127),Z6851,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z3814,Z261,Z261⟩,⟨(R Z1125 u88 88),Z5127,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6100,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3025 63),Z7027,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨Z1493,Z5267,Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6335,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3200,Z7284,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1838 36),Z5431,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2688,Z6600,Z2688,Z2688⟩,⟨Z3324,(R (R Z7522 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7738,(R u65 Z67 65)⟩,⟨(R Z996 u24 24),Z4856,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2167 106),Z5853,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u104 Z2897 104),Z6908,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z292 102),Z3858,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,Z5178,Z1235,Z1235⟩,⟨Z2351,(R Z6136 u74 74),Z2351,Z2351⟩,⟨Z3075,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4224,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5310,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3237 63),(R Z7333 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z5483,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),Z6676,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3413,(R (R Z7543 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,Z7794,(R u65 Z130 65)⟩,⟨Z1048,Z5067,Z1048,Z1048⟩,⟨Z2193,Z5968,Z2193,Z2193⟩,⟨(R u113 Z2955 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),Z5200,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6180 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3111,(R Z7146 u74 74),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z658 79),Z4292,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2576 113),Z6428,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3257 127),(R Z7435 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4724,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5604,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2779 u38 38),(R Z6738 u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3495,(R (R Z7565 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7679 u92 92),(R u1 Z18 1)⟩,⟨Z941,Z4782,Z941,Z941⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5727,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6804 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1084,Z5094,Z1084,Z1084⟩,⟨(R u36 Z2247 36),Z6062,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u90 Z3004 90),Z6996,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z5246,Z1447,Z1447⟩,⟨(R Z2479 u40 40),Z6256,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3165 127),(R Z7239 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4448,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),Z5405,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2661 36),Z6552,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3294 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7708 u94 94),(R u1 Z37 1)⟩,⟨Z972,Z4810,Z972,Z972⟩,⟨(R Z2108 u42 42),Z5750,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2855,Z6870,Z2855,Z2855⟩⟩,⟨⟨(R Z272 u38 38),Z3826,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z2316,(R Z6107 u74 74),Z2316,Z2316⟩,⟨(R u63 Z3037 63),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4176,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1497 u94 94),Z5290,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,(R (R Z7307 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z748 79),Z4537,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5443,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2696 u100 100),Z6615,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3328,(R (R Z7528 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z7760,Z88⟩,⟨Z1012,Z4881,Z1012,Z1012⟩,⟨(R u106 Z2174 106),Z5859,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2912,Z6915,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3863,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),Z5184,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6148 u74 74),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3086,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4243,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5315,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3242 63),Z7359,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4680,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z5495,Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6700,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3420,(R (R Z7553 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3721,Z7808,(R u36 Z148 36)⟩,⟨Z1057,Z5071,Z1057,Z1057⟩,⟨Z2210,Z6015,Z2210,Z2210⟩,⟨Z2965,(R (R Z6953 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z353,Z3922,Z353,Z353⟩,⟨Z1343,Z5205,Z1343,Z1343⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6200,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3120 u92 92),(R (R Z7188 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6460 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3261 127),Z7486,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z864,Z4752,Z864,Z864⟩,⟨(R u102 Z1968 102),Z5630,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2787 102),Z6760,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3501,(R (R Z7633 u92 92) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R Z7688 u94 94),(R u65 Z23 65)⟩,⟨Z951,Z4788,Z951,Z951⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5731,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2823 63),(R Z6830 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1094,Z5099,Z1094,Z1094⟩,⟨(R u106 Z2269 106),Z6077,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z3008 106),Z7006,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1468,Z5256,Z1468,Z1468⟩,⟨Z2503,Z6287,Z2503,Z2503⟩,⟨Z3182,Z7252,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),Z4464,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1821 36),Z5409,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2666 36),Z6564,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨(R u127 Z3298 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7726 u94 94),(R u1 Z41 1)⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨(R u106 Z2115 106),Z5824,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6881,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3830,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1154 u24 24),Z5144,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2327,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3051 127),(R Z7050 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4189,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z5302,Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3225 u94 94),(R (R Z7311 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4544,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),Z5452,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,Z6628,Z2700,Z2700⟩,⟨Z3376,(R (R Z7534 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7767,(R u65 Z115 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4901,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5865,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u49 Z2932 49),(R Z6920 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1268 90),Z5189,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2375 106),(R Z6159 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3093,(R (R Z7096 u74 74) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),Z4247,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z5325,Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4692,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5503,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2753,Z6714,Z2753,Z2753⟩,⟨Z3460,(R (R Z7557 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3735,Z7843,(R u76 Z172 76)⟩,⟨Z1064,Z5076,Z1064,Z1064⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6957 u24 24) u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3988,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,Z5211,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6210,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,(R (R Z7205 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z690,Z4320,Z690,Z690⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6494 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),(R (R Z7492 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4764,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,Z5655,Z1989,Z1989⟩,⟨(R u102 Z2791 102),Z6777,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3517,(R (R Z7640 u92 92) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7696 u94 94),(R u65 Z27 65)⟩,⟨Z962,Z4796,Z962,Z962⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5742,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2837 127),Z6844,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3774,Z244,Z244⟩,⟨Z1109,Z5116,Z1109,Z1109⟩,⟨(R u76 Z2275 76),Z6087,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4131,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1473,Z5263,Z1473,Z1473⟩,⟨(R u49 Z2512 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3195,Z7260,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z739 15),Z4492,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1828 36),Z5414,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2680,Z6580,Z2680,Z2680⟩,⟨Z3317,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7731 u94 94),(R u1 Z45 1)⟩,⟨Z986,Z4851,Z986,Z986⟩,⟨Z2135,Z5829,Z2135,Z2135⟩,⟨Z2886,(R Z6891 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z288 102),Z3842,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1177 u88 88),Z5166,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,(R (R Z6127 u74 74) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3062 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4208,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,Z5306,Z1514,Z1514⟩,⟨(R u113 Z2539 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R Z3229 u94 94),(R (R Z7317 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨(R u49 Z2717 49),Z6668,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3395,(R (R Z7538 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7787,(R u65 Z126 65)⟩,⟨Z1026,Z5060,Z1026,Z1026⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5871,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u113 Z2946 113),Z6931,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,Z5193,Z1280,Z1280⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6174,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3100,(R (R Z7119 u74 74) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z647 79),Z4264,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5344,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2572 113),(R Z6404 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1959 102),Z5507,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2774 u38 38),Z6727,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3467,(R (R Z7561 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3742,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1071,Z5083,Z1071,Z1071⟩,⟨Z2230,Z6044,Z2230,Z2230⟩,⟨Z2992,(R Z6979 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u104 Z386 104),Z4005,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1390 u92 92),Z5219,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6220,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3140 63),(R (R Z7210 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,Z4356,Z706,Z706⟩,⟨(R u36 Z1770 36),Z5370,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),(R Z6512 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3270 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z905 90),Z4771,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2002 u40 40),Z5661,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2795 102),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3525,(R Z7655 u92 92),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R Z7674 u92 92),(R u1 Z9 1)⟩,⟨Z922,Z4779,Z922,Z922⟩,⟨(R u104 Z2010 104),Z5706,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2801,(R (R Z6801 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,Z5089,Z1081,Z1081⟩,⟨Z2240,(R Z6056 u92 92),Z2240,Z2240⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6990 u94 94),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4032,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,Z5241,Z1403,Z1403⟩,⟨(R Z2476 u40 40),(R (R Z6238 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3162 127),(R Z7228 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4368,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1810,Z5395,Z1810,Z1810⟩,⟨Z2645,Z6539,Z2645,Z2645⟩,⟨(R u127 Z3291 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z7702 u94 94),(R u65 Z34 65)⟩,⟨Z967,Z4805,Z967,Z967⟩,⟨(R Z2104 u42 42),Z5747,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2849 127),Z6852,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z268,Z3816,Z268,Z268⟩,⟨(R (R Z1126 u88 88) u94 94),Z5134,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u76 Z2287 76),(R Z6102 u74 74),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3030 63),Z7028,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4160,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1494 u94 94),Z5286,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6343,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3201,Z7287,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),Z4524,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5435,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2691,Z6607,Z2691,Z2691⟩,⟨Z3325,(R (R Z7523 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7740,(R u65 Z68 65)⟩,⟨Z999,Z4857,Z999,Z999⟩,⟨(R u106 Z2168 106),Z5855,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u104 Z2899 104),Z6909,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3860,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1256 u26 26),Z5179,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2352,(R Z6139 u74 74),Z2352,Z2352⟩,⟨Z3080,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4232,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5311,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3238 63),(R Z7339 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4644,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z5485,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6683,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3415,(R (R Z7544 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z139,Z3706,Z7796,Z139⟩,⟨Z1051,Z5068,Z1051,Z1051⟩,⟨Z2203,(R (R Z5974 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u113 Z2956 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5202,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u106 Z2386 106),Z6194,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3114,(R Z7148 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z659 79),Z4296,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5351,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),Z6444,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3258 127),(R Z7441 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4728,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5605,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2781,(R Z6744 u74 74),Z2781,Z2781⟩,⟨Z3496,(R (R Z7566 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7680 u92 92),(R u65 Z19 65)⟩,⟨Z948,Z4783,Z948,Z948⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5728,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6805 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1085,Z5096,Z1085,Z1085⟩,⟨Z2248,Z6063,Z2248,Z2248⟩,⟨(R u106 Z3005 106),Z6998,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5247,Z1452,Z1452⟩,⟨(R u104 Z2491 104),Z6260,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3166 127),(R Z7243 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4452,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z5406,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2663 36),Z6555,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨(R u127 Z3295 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7709 u94 94),(R u1 Z38 1)⟩,⟨Z973,Z4811,Z973,Z973⟩,⟨(R u106 Z2110 106),Z5751,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2859,Z6875,Z2859,Z2859⟩⟩,⟨⟨(R Z273 u38 38),Z3827,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1141,Z5140,Z1141,Z1141⟩,⟨Z2317,(R Z6108 u74 74),Z2317,Z2317⟩,⟨(R u127 Z3045 127),(R (R Z7042 u74 74) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4180,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,Z5299,Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z749 79),Z4539,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5446,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2697 u100 100),Z6619,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3352,(R (R Z7529 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7763,(R u1 Z91 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4890,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u106 Z2176 106),Z5862,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2920 49),Z6917,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3864,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),Z5185,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6151 u74 74),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3087,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z618,Z4244,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5316,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3244 63),Z7395,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4684,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5496,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2744 113),Z6703,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R (R Z7554 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3722,Z7813,(R u36 Z154 36)⟩,⟨Z1058,Z5072,Z1058,Z1058⟩,⟨Z2211,Z6023,Z2211,Z2211⟩,⟨Z2966,(R (R Z6954 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z354,Z3930,Z354,Z354⟩,⟨Z1350,Z5206,Z1350,Z1350⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6202,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3121 u92 92),(R (R Z7202 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z676,Z4306,Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5359,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6472 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4753,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1969 102),Z5641,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2788,(R (R Z6765 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3506,(R (R Z7634 u92 92) u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7692 u94 94),(R u65 Z24 65)⟩,⟨Z952,Z4793,Z952,Z952⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5739,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6836 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨(R u106 Z2271 106),Z6079,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u90 Z3009 90),Z7010,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z455 u74 74),Z4127,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1469,Z5257,Z1469,Z1469⟩,⟨(R u49 Z2509 49),Z6288,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3185,Z7254,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z732 15),Z4468,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1822 36),Z5411,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2667 36),Z6566,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨(R u127 Z3299 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z7727 u94 94),(R u1 Z42 1)⟩,⟨Z980,Z4837,Z980,Z980⟩,⟨(R u106 Z2116 106),Z5825,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6884 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z283 102),Z3831,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1167,Z5145,Z1167,Z1167⟩,⟨Z2339,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3056 127),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4191,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,Z5303,Z1508,Z1508⟩,⟨(R u113 Z2535 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3226 u94 94),(R (R Z7312 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),Z4545,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z5453,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),Z6656,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3378,(R (R Z7535 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7768,(R u65 Z116 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4903,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5867,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2935,Z6926,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1271 90),Z5190,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u102 Z2376 102),(R Z6163 u74 74),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3094,(R (R (R Z7107 u74 74) u92 92) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),Z4248,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z5326,Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4696,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1956 102),Z5504,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2755,Z6715,Z2755,Z2755⟩,⟨Z3463,(R (R Z7558 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3737,Z7846,(R u76 Z175 76)⟩,⟨Z1065,Z5077,Z1065,Z1065⟩,⟨Z2223,Z6036,Z2223,Z2223⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6958 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3992,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,Z5214,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6211,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3127 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,Z4324,Z691,Z691⟩,⟨(R (R Z1737 u38 38) u42 42),Z5365,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R Z6496 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3267 63),(R (R Z7496 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z889 u26 26),Z4767,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1990,Z5657,Z1990,Z1990⟩,⟨Z2792,(R (R Z6779 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3521,(R (R Z7642 u92 92) u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7697 u94 94),(R u65 Z28 65)⟩,⟨Z963,Z4797,Z963,Z963⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6845,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨Z1121,Z5121,Z1121,Z1121⟩,⟨(R u76 Z2278 76),Z6091,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3019 63),Z7023,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4132,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1490,Z5264,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6310,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3196,Z7262,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),Z4500,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1832 36),Z5415,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2682,Z6587,Z2682,Z2682⟩,⟨Z3318,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7733,(R u65 Z62 65)⟩,⟨Z990,Z4853,Z990,Z990⟩,⟨(R u106 Z2163 106),Z5831,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u104 Z2888 104),(R Z6899 u74 74),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u102 Z289 102),Z3847,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1179 u88 88),Z5167,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,(R Z6130 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4209,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1515,Z5307,Z1515,Z1515⟩,⟨(R u113 Z2540 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3232 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4628,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),Z5461,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3397,(R (R Z7540 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z7788,(R u65 Z127 65)⟩,⟨Z1027,Z5061,Z1027,Z1027⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u113 Z2947 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,Z5195,Z1287,Z1287⟩,⟨(R u106 Z2381 106),Z6176,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3105,(R Z7129 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),Z4268,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5346,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2573 113),(R Z6408 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4714,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z5508,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2776 u38 38),Z6728,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3488,(R (R Z7562 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3745,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1072,Z5084,Z1072,Z1072⟩,⟨Z2235,(R (R Z6046 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u106 Z2994 106),(R Z6980 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u104 Z392 104),Z4007,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1392 u92 92),Z5220,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6222,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3151 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z712,Z4357,Z712,Z712⟩,⟨(R u36 Z1771 36),Z5371,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2633 113),(R Z6519 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 Z907 90),Z4772,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z2004 104),Z5662,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2796 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3536,(R Z7656 u92 92),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32699 ok32699)
