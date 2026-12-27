import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s38326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 1062926485121990668) (lf 57349)) (node (lf 121508719730837) (lf 9297843639466133225488) (lf 1098981670956695612) (lf 121508719730837)) (node (lf 56630687883271) (lf 1135039061318139982) (lf 56630687883271) (lf 56630687883271)) (node (lf 15369543845) (lf 1098986074036666436) (lf 15369543845) (lf 15369543845))) (node (node (lf 22541666164743) (lf 3178833) (lf 7748542319452104507412) (lf 22541666164743)) (node (lf 1315106069256880132) (lf 92369177608216) (lf 972888576092667978) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 860290892316508172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 1098993765584617535) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892968591) (lf 3539325) (lf 891802891542118436) (lf 13892968591)) (node (lf 4362412049) (lf 8265105201110486532124) (lf 4362412049) (lf 4362412049)) (node (lf 9076798001593970114710) (lf 1098983322371915796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 747672311913824264) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 14362894422) (lf 8117450191423830261802) (lf 12282159239)) (node (lf 33539064487963) (lf 16107814990) (lf 33539064487963) (lf 33539064487963)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 738667310071709708) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3440943) (lf 7231871355800711905300) (lf 1597575)) (node (lf 1319063) (lf 8043537100045640073232) (lf 8117459212916736180292) (lf 1319063)) (node (lf 118760544960648) (lf 1135039062526099552) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282196222757368004648) (lf 108858631249990) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10268844169) (lf 3440987) (lf 9002983966861419020308) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 1080969473886257176) (lf 990907372917112912) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 1004421473555382284) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 1062972122370768988) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 131951059296272) (lf 8707836070477622345764) (lf 79724190736521)) (node (lf 1548467) (lf 117659019165736) (lf 1548467) (lf 1548467)) (node (lf 16711885015) (lf 909832139095752740) (lf 16711885015) (lf 16711885015)) (node (lf 70926889492541) (lf 8117414143935113560072) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14563877015) (lf 963877534318641198) (lf 9002857882564526833714) (lf 14563877015)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 123709890961569) (lf 122606955855914) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018049) (lf 765688909446594572) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 7305712375291212873748) (lf 4630814725)) (node (lf 4362346525) (lf 1080959577744588816) (lf 7969939303522319876164) (lf 4362346525)) (node (lf 15772377291) (lf 882780300131205128) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 1004423676739420234) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3178857) (lf 8707610890496253411364) (lf 13624254603)) (node (lf 11342766245) (lf 9298167903037351002136) (lf 9003002015344788996178) (lf 11342766245)) (node (lf 7852417093) (lf 1004393986301149204) (lf 7852417093) (lf 7852417093)) (node (lf 16980549861) (lf 6567671468958578475016) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 878294296783290396) (lf 882796791798988838) (lf 10403094675)) (node (lf 16443023509) (lf 9150593959243499175976) (lf 16443023509) (lf 16443023509)) (node (lf 121510733439131) (lf 122606553202724) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 990866690986868744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 1062947375842721842) (lf 10537361555)) (node (lf 139101174472861) (lf 1080969476167958586) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 882808887433527356) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 846753702739410956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 9002857866071852417044) (lf 4764803079)) (node (lf 15100813457) (lf 8265123208911926280208) (lf 9002920943954426413126) (lf 15100813457)) (node (lf 129755929673868) (lf 105012488110088) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980517101) (lf 12818645072) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940485) (lf 3228021) (lf 7305757420083579682852) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 6862972507520915324956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426781003847) (lf 909808494965243924) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 878301994170105896) (lf 8117540261217354580006) (lf 10537312403)) (node (lf 16711688375) (lf 16107618358) (lf 16711688375) (lf 16711688375)) (node (lf 68725987057693) (lf 909832139229970470) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 6567707499954620760076) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 131956026663002) (lf 9002893916859104002108) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 1117024661869101120) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 107764957970500) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7748542315054057996300) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548869) (lf 3195173) (lf 6272631656766815633428) (lf 548869)) (node (lf 8117414157133615939732) (lf 7084252365015470014480) (lf 972880880585080892) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 9298140915524447191126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 909835982755938374) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740061028098481635332) (lf 3293521) (lf 945837291111841812) (lf 9740061028098481635332)) (node (lf 1368103) (lf 102264782405656) (lf 1098989367538090058) (lf 1368103)) (node (lf 8781650092016033906830) (lf 891817738975625228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843692) (lf 1004423677678944344) (lf 17181843692) (lf 17181843692))) (node (node (lf 1140973581) (lf 3441023) (lf 972867685371740196) (lf 1140973581)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 1004393987374891044) (lf 5973401625) (lf 5973401625)) (node (lf 16980599027) (lf 7231925392399170682888) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 15033172035) (lf 972870983906623530) (lf 1253401)) (node (lf 67623924883483) (lf 16107880534) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827035) (lf 882810541734133802) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 738667311682322444) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3244337) (lf 747678908983590932) (lf 1597587)) (node (lf 1269911) (lf 9297915697060171284496) (lf 7748542345840383574084) (lf 1269911)) (node (lf 1663051) (lf 12818645087) (lf 1663051) (lf 1663051)) (node (lf 1621361843598295080) (lf 1062972120894373958) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1138699) (lf 3375457) (lf 1062930883168501780) (lf 1138699)) (node (lf 8486322024707295297670) (lf 8265069170114444247064) (lf 118754235842640) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 105012756545548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 129755190755432) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 878294296514854936) (lf 1062939679261524004) (lf 79724123619464)) (node (lf 16443220147) (lf 136350717116456) (lf 16443220147) (lf 16443220147)) (node (lf 15101272217) (lf 90166329475108) (lf 15101272217) (lf 15101272217)) (node (lf 68726792364093) (lf 7453367386077380771848) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 119307280490633) (lf 878304194132918326) (lf 8117450195821876772914) (lf 119307280490633)) (node (lf 68723839311901) (lf 1080981569990737966) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 882810542271004722) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482761497348356702400) (lf 801717704855011340) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 8117369114535909539860) (lf 13221568645)) (node (lf 6509830169) (lf 9297996761853464100880) (lf 9002956971651933814852) (lf 6509830169)) (node (lf 14832722117) (lf 1004411577682149384) (lf 14832722117) (lf 14832722117)) (node (lf 1941613) (lf 1062960575552520266) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3309929) (lf 7453250307880231714852) (lf 13624369291)) (node (lf 92919873962120) (lf 1080956280014962716) (lf 8707854113463434182744) (lf 92919873962120)) (node (lf 7852499033) (lf 1004400583371014164) (lf 7852499033) (lf 7852499033)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 882796793409601574) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 102266258800686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 1098968476817285156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 8117513223126915891208) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 9002983983354093436978) (lf 12550627475)) (node (lf 516155) (lf 1135039059975962682) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 909832140706365500) (lf 1876131) (lf 1876131)) (node (lf 3457291) (lf 7748515293456293724172) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 7748515297854340235284) (lf 10134560903)) (node (lf 319523) (lf 1080987065535692816) (lf 7969939304621831503942) (lf 319523)) (node (lf 1695823) (lf 1062924286098661384) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 129749620613200) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3375481) (lf 8117414159328276348964) (lf 1171471)) (node (lf 96218744414351) (lf 9150422815860589019164) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 1004418175557320724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 8117233999950018412552) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 1008913530189774888) (lf 8707854085975643488294) (lf 10537312389)) (node (lf 1581209) (lf 123157785346106) (lf 1581209) (lf 1581209)) (node (lf 139103322218715) (lf 945860936248999974) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 891816087292264508) (lf 85837127663780156267462668)) (node (lf 680003) (lf 8265105228598277226574) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1004418178778546244) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 990868890010124300) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 738671708118220820) (lf 77978150488493595035746308)) (node (lf 270363) (lf 1080949682139791376) (lf 8707854098070271393852) (lf 270363)) (node (lf 15503909063) (lf 1117024663345496150) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 122608834707526) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907719) (lf 3359063) (lf 1098959680724140052) (lf 9731907719)) (node (lf 88859811120685952419553314) (lf 123155503644696) (lf 8117540281008563880010) (lf 88859811120685952419553314)) (node (lf 184723389923344) (lf 909804096918732812) (lf 184723389923344) (lf 184723389923344)) (node (lf 8255332403) (lf 1062972122102333528) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143082815497) (lf 878287698908119056) (lf 1098968476817162276) (lf 18143082815497)) (node (lf 12282388627) (lf 1117024659453181980) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1004400584444756004) (lf 8120967257) (lf 8120967257)) (node (lf 16846315739) (lf 8707664918298619166728) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 1966147) (lf 972870984980430890) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 16107913306) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 1004411579963850794) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034753) (lf 747674509326467084) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 7231889370199221420052) (lf 1409359877)) (node (lf 1237135) (lf 105562780467216) (lf 8707773037675025088580) (lf 1237135)) (node (lf 12175328519692063694914) (lf 860268901815189512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 111063492853834) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3490145) (lf 6936723459416915230756) (lf 5033271307)) (node (lf 57727112241189) (lf 8265105198911463276568) (lf 1062970465587003472) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 1062926485121916940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131109) (lf 134148204068959) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 878301993096364056) (lf 7231925408891845099558) (lf 1204243)) (node (lf 1548437) (lf 1080963977401778216) (lf 1548437) (lf 1548437)) (node (lf 1794139) (lf 972882533879054372) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 882780300735184904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563877001) (lf 1008913531129298998) (lf 8707755013380910923826) (lf 14563877001)) (node (lf 12953559227) (lf 9297996782744185028662) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 9002812825677532119052) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 7305757411287486660628) (lf 11074183301)) (node (lf 10805813401) (lf 9298023783451228373008) (lf 990899677141106756) (lf 10805813401)) (node (lf 14832722061) (lf 105012487913480) (lf 14832722061) (lf 14832722061)) (node (lf 200119438647402) (lf 1098989367538212938) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 8117333094534983532580) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 105563585773596) (lf 9003074076237361938520) (lf 10994736881380117200906)) (node (lf 7852466197) (lf 1004406080929234964) (lf 7852466197) (lf 7852466197)) (node (lf 16712130791) (lf 630578721601978376) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 7969885243834116915238) (lf 7748434236364146507923)) (node (lf 16577388711) (lf 123156980039726) (lf 16577388711) (lf 16577388711)) (node (lf 6510321755) (lf 860285396503117862) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131228) (lf 8707836055084459556872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 1098976173398753330) (lf 14698373275)) (node (lf 1564859) (lf 1080977173152120896) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 990896933999181884) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 8707745985290935238668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 8707745989688981749780) (lf 13355835527)) (node (lf 1368227) (lf 1135039057157390352) (lf 972886378143219782) (lf 1368227)) (node (lf 61028197556295) (lf 860268902083624972) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 972892974609006674) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 3539321) (lf 7453367401470543560740) (lf 9731956875)) (node (lf 855780147877691534) (lf 1080969474154692636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 990873288258060308) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125199448) (lf 6125057697579801018376) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 5838675991) (lf 11678277678) (lf 9002812842170206535722) (lf 5838675991)) (node (lf 2039961) (lf 113262583201856) (lf 2039961) (lf 2039961)) (node (lf 139103053766813) (lf 1004421475300212774) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 8117234002149041668108) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 5756068777307456864272) (lf 8117477222917199183932) (lf 103914386186381)) (node (lf 1728707) (lf 8265123242996786741326) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 990899676537126980) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8117513225325939146764) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 738671709728833556) (lf 1335429)) (node (lf 778267) (lf 6715371526736136437776) (lf 9003074060844199149628) (lf 778267)) (node (lf 13356277897) (lf 9298167939321234718810) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 3539287) (lf 9002956945263654748180) (lf 9731907717)) (node (lf 127005338443943) (lf 1080959578281459736) (lf 1062960569982451786) (lf 127005338443943)) (node (lf 7718264915) (lf 122604942393356) (lf 7718264915) (lf 7718264915)) (node (lf 16443662547) (lf 120953259155548) (lf 16443662547) (lf 16443662547))) (node (node (lf 44532435656713) (lf 878297594512916496) (lf 8707809048879858073636) (lf 44532435656713)) (node (lf 102816619585683) (lf 100066832859176) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900407449987498008) (lf 1004410480049553444) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846119099) (lf 7453331357280361742344) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573015638421438472) (lf 16912769148) (lf 9003074050948594499626) (lf 10330573015638421438472)) (node (lf 9224227824150620029098) (lf 136354475212896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 972870984376451114) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 9002758782482003574796) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 8707628896098669903892) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 123154966773776) (lf 990899676335702084) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 860278797419986952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 1004418179181199434) (lf 16846266603) (lf 16846266603))) (node (node (lf 80396297311661228071944203) (lf 3195235) (lf 7748380198661611896868) (lf 80396297311661228071944203)) (node (lf 2751766537) (lf 1080983767537631256) (lf 1099008059235991632) (lf 2751766537)) (node (lf 5973368853) (lf 1099000914021089292) (lf 5973368853) (lf 5973368853)) (node (lf 16980549875) (lf 1099008059235991647) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422740499) (lf 963877532842246168) (lf 7969840207837843128358) (lf 3422740499)) (node (lf 2007189) (lf 1080981569588084776) (lf 2007189) (lf 2007189)) (node (lf 104576584825608357357961242) (lf 990882084351082532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 8707773004689676255240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 9002920932959310135346) (lf 3959660571)) (node (lf 16980091067) (lf 8265105215404137693238) (lf 16980091067) (lf 16980091067)) (node (lf 843811) (lf 1098983324385181746) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 846753701128798220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3195205) (lf 7969840197942238478356) (lf 1105927)) (node (lf 10805780625) (lf 1080977169930895376) (lf 1098986069003403332) (lf 10805780625)) (node (lf 15906414733) (lf 972852292678778888) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 118753631862864) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930116) (lf 3285391) (lf 7969795170742057713700) (lf 1206980094371930116)) (node (lf 837765199679471754) (lf 123155772080156) (lf 1099008059235991656) (lf 837765199679471754)) (node (lf 7852302357) (lf 1004410478975811604) (lf 7852302357) (lf 7852302357)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893637) (lf 11275624488) (lf 1062940778772955174) (lf 1677893637)) (node (lf 1499289) (lf 102266795671606) (lf 1499289) (lf 1499289)) (node (lf 6241869853) (lf 882810541465698342) (lf 6241869853) (lf 6241869853)) (node (lf 9335178535360133824700) (lf 1098953083654569992) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 131955758227542) (lf 7969876248729490063420) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 1080983770221985856) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 1004411581708681284) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8117459182130410602508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 8117459186528457113620) (lf 7305658333200028598407)) (node (lf 1315073083908046852) (lf 7600761203478323494936) (lf 1062958370959196230) (lf 1315073083908046852)) (node (lf 131405532717255) (lf 1004392886252634124) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 115455701016658) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3391869) (lf 8117450188125295378468) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 8265069172313467502620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 122605479460884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018101) (lf 8117306057544056471560) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893319) (lf 13087719478) (lf 9002857878166480322602) (lf 10268893319)) (node (lf 16711491737) (lf 16107700288) (lf 16711491737) (lf 16711491737)) (node (lf 16980353181) (lf 122606687420454) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 6125057699778824273932) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 7895891089861657165840) (lf 972880879511273532) (lf 103914654638221)) (node (lf 1613957) (lf 1080987069696442446) (lf 1613957) (lf 1613957)) (node (lf 15906676933) (lf 122608700686404) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8707836057283482812428) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 1098955282677825548) (lf 90117)) (node (lf 121508719730829) (lf 6198808649475800924176) (lf 7969939299124273365052) (lf 121508719730829)) (node (lf 12027736550504854511682) (lf 8265123247394833252438) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099008066820014244) (lf 1098986069003329604) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 22541666230281) (lf 3211601) (lf 7969903248337021779988) (lf 22541666230281)) (node (lf 11342749829) (lf 1080956279746527256) (lf 990902974870585418) (lf 11342749829)) (node (lf 999912930287337614) (lf 882810539720867852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175186156) (lf 1098993765584724050) (lf 16175186156) (lf 16175186156))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 909817290051633188) (lf 7600842263877932630150)) (node (lf 167130062766120) (lf 1080981568782778396) (lf 167130062766120) (lf 167130062766120)) (node (lf 1777753) (lf 1098959680724262932) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 7231889363602151653384) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 14631329882) (lf 882798992432857130) (lf 14429642887)) (node (lf 67624059232307) (lf 136353267253326) (lf 67624059232307) (lf 67624059232307)) (node (lf 778327) (lf 1004400584847409194) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7748371178268217606156) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3522863) (lf 7453232284685629177876) (lf 1204363)) (node (lf 1319055) (lf 8264898028930557345808) (lf 891820485338775620) (lf 1319055)) (node (lf 13289160840) (lf 9298276029010826690656) (lf 13289160840) (lf 13289160840)) (node (lf 1621353597059760168) (lf 122608834904134) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11342585993) (lf 3490139) (lf 990873288862040084) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 9298023787849274884120) (lf 115455700910160) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 990868890211549196) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 1098999268176199772) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 131951059558416) (lf 9002983975657512042532) (lf 88520417976457)) (node (lf 1466533) (lf 119858042454056) (lf 1466533) (lf 1466533)) (node (lf 14564384921) (lf 909817291058266148) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366109) (lf 846751503716155400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88520954912905) (lf 1008913530592428078) (lf 7453367409167124955186) (lf 88520954912905)) (node (lf 35738222026781) (lf 1080963977804431406) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942040) (lf 1062954526829281322) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 7231925394598193938444) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 7453286327881157722132) (lf 9463472261)) (node (lf 6509830173) (lf 1080963975791165456) (lf 8117513256112264724548) (lf 6509830173)) (node (lf 14698504331) (lf 1004410478170505224) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 111063493050442) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3211625) (lf 9002758795676143108132) (lf 11476787339)) (node (lf 92919941079177) (lf 1117024659184746520) (lf 1098993765584797778) (lf 92919941079177)) (node (lf 5570600981) (lf 860280997248581652) (lf 5570600981) (lf 5570600981)) (node (lf 1135043461982863588) (lf 6936606350433440595976) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 10940022812) (lf 7748515307749944885286) (lf 12013707411)) (node (lf 1098981675118133396) (lf 1117024660258488360) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 120410684874907) (lf 1062954526426628132) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 74773770665992) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 131954281570368) (lf 1098976173398556722) (lf 10537361547)) (node (lf 16980091037) (lf 9150449853951027707962) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 1004410481660166204) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8707709956493916209164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 7305793440084505690132) (lf 2617434119)) (node (lf 15101075617) (lf 1080983767000760336) (lf 945864778902536262) (lf 15101075617)) (node (lf 129757137682572) (lf 74773770788872) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 6980100176) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3277173) (lf 7453331372673524531236) (lf 10537279629)) (node (lf 1433647) (lf 9297978754052024352796) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1004413777510744084) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 666607517010395144) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321931657349) (lf 927848736896958504) (lf 972868785957175334) (lf 86321931657349)) (node (lf 12282306713) (lf 136351656640566) (lf 12282306713) (lf 12282306713)) (node (lf 8389369885) (lf 1004413778718703654) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 6936642381429482881036) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 1135026965952036954) (lf 891816085681651772) (lf 85837127537679366701088780)) (node (lf 565315) (lf 1135039060378615872) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 107758515519556) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 909804097522712588) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 90119) (lf 3227941) (lf 6936714443421567451156) (lf 90119)) (node (lf 8117414157133615939724) (lf 7600761199080276983824) (lf 8707836083671761879100) (lf 8117414157133615939724)) (node (lf 14430101703) (lf 1080987070233313366) (lf 14430101703) (lf 14430101703)) (node (lf 7047274567) (lf 1004413780866187334) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740061028098951421958) (lf 3342673) (lf 972858889278717972) (lf 9740061028098951421958)) (node (lf 30239724216359) (lf 105563317338136) (lf 7969939306820854759498) (lf 30239724216359)) (node (lf 53331750412305) (lf 891789698409218060) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 118754235899992) (lf 1990771) (lf 1990771))) (node (node (lf 1140973577) (lf 3506559) (lf 990882084149657636) (lf 1140973577)) (node (lf 11289920813158002606098) (lf 1080987066340999196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769431) (lf 860280998322323492) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 7453286321284087955464) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 15033983072) (lf 990885382684540970) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 136353804124246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 882798991828877354) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 8707601870102859120652) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 8707610881700160389140) (lf 7158066364012550996100)) (node (lf 1269903) (lf 95667175669776) (lf 7969903274725300846660) (lf 1269903)) (node (lf 58829979639883) (lf 860264503768612872) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1098987168514752575) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3408225) (lf 1098959680724336660) (lf 1006739467)) (node (lf 1384489) (lf 1080977170467766296) (lf 1062968266563715152) (lf 1384489)) (node (lf 981902380672499858) (lf 76972794044428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131123) (lf 129749620686943) (lf 8121131123) (lf 8121131123))) (node (node (lf 87970662170764) (lf 10939990040) (lf 1098968476817358884) (lf 87970662170764)) (node (lf 12013838485) (lf 138549740404776) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930329) (lf 122606553006116) (lf 136904298930329) (lf 136904298930329)) (node (lf 114852675792889672658419804) (lf 882780299124572168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14563877013) (lf 927848737836482614) (lf 882803390479368242) (lf 14563877013)) (node (lf 11658900736126696767516) (lf 8265123225404600696878) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1153045214564909216) (lf 1004410480989077554) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 7969795157547918180364) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 801722104512135188) (lf 10000375941)) (node (lf 4362346513) (lf 7896071233846752313360) (lf 8117540277710028996676) (lf 4362346513)) (node (lf 15906463941) (lf 909832137216704520) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441399517284) (lf 1062960569982378058) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 3342697) (lf 765702101975515172) (lf 13624500363)) (node (lf 1400875) (lf 95667980976156) (lf 9003002018643323879512) (lf 1400875)) (node (lf 6241853461) (lf 846758098034458644) (lf 6241853461) (lf 6241853461)) (node (lf 7986798647) (lf 630578719991365640) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 8707745999584586399782) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 105564793733166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029609626) (lf 1099000915631702052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 9002956938666584981512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 8707854092572713254962) (lf 14698111123)) (node (lf 516151) (lf 9298276008120105762874) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 103360469008444) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 7969876222341210996748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 7969876226739257507860) (lf 11208302727)) (node (lf 352291) (lf 9150593946049359642640) (lf 8117513257211776352326) (lf 352291)) (node (lf 44535523139655) (lf 1062972116733624328) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 129757338239056) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3424633) (lf 846766896878944292) (lf 3154255887)) (node (lf 131403384971431) (lf 9297996768450533867548) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 972858889748545556) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515480) (lf 666607518621007880) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 702645114753925252) (lf 131952670957608) (lf 9003001991155533185062) (lf 702645114753925252)) (node (lf 2040001) (lf 16107651130) (lf 2040001) (lf 2040001)) (node (lf 123709890977949) (lf 1004418176765280294) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 666609716033650700) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 8707755018878469062716) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1080981572138221646) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 972885278027612228) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 76972793921548) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 7748371182666264117268) (lf 1106053)) (node (lf 270359) (lf 9150287701274697891856) (lf 9003002003250161090620) (lf 270359)) (node (lf 14430036103) (lf 1135039061855010902) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778631) (lf 3408215) (lf 7969939277134040809492) (lf 10268778631)) (node (lf 88859811084653856798556166) (lf 16107372568) (lf 8707836091368343273546) (lf 88859811084653856798556166)) (node (lf 184724396580880) (lf 1004413776973873164) (lf 184724396580880) (lf 184724396580880)) (node (lf 7718199347) (lf 1098997064119607384) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 878294295977984016) (lf 7969939285930133831716) (lf 1140957193)) (node (lf 16308953267) (lf 1135039057962696732) (lf 16308953267) (lf 16308953267)) (node (lf 6510288921) (lf 860290893927120932) (lf 6510288921) (lf 6510288921)) (node (lf 16846315707) (lf 9002812823478508863496) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573015638421454868) (lf 1966275) (lf 8707836073776157229098) (lf 10330573015638421454868)) (node (lf 138001260109979) (lf 136354072559706) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555735073) (lf 1004413778987139114) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657838145) (lf 7969741114352389636108) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 7453250299084138692628) (lf 2483101701)) (node (lf 1826967) (lf 113259361976336) (lf 9002920942854914785348) (lf 1826967)) (node (lf 12175256455500754599946) (lf 1004384089891045384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 111057050402890) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033287691) (lf 3514795) (lf 7231871364596804927524) (lf 5033287691)) (node (lf 2751782921) (lf 1080981568514342936) (lf 1098999263142838352) (lf 2751782921)) (node (lf 6241853523) (lf 1062972117002059788) (lf 6241853523) (lf 6241853523)) (node (lf 13724936103172250681444) (lf 134155384815720) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 9002812839971183280166) (lf 1812111379)) (node (lf 2007229) (lf 1080969474959999016) (lf 2007229) (lf 2007229)) (node (lf 51133398278219) (lf 972867685841567780) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 8707745983091911983112) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7969714099905612644488) (lf 131954483052598) (lf 9002902918560800620594) (lf 7969714099905612644488)) (node (lf 106115557187741) (lf 1080969475899523126) (lf 106115557187741) (lf 106115557187741)) (node (lf 876647) (lf 990896933328093234) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 7231970430594467725324) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 7453331363877431509012) (lf 13221666949)) (node (lf 10805813393) (lf 7896134284241535614992) (lf 8707854102468317904964) (lf 10805813393)) (node (lf 15906463885) (lf 74773166686216) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441399517284) (lf 1099000918181838922) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206973497100812292) (lf 3260781) (lf 765702103586127908) (lf 1206973497100812292)) (node (lf 102816082649227) (lf 113260167282716) (lf 1062970465587101788) (lf 102816082649227)) (node (lf 7852499013) (lf 882786895388991508) (lf 7852499013) (lf 7852499013)) (node (lf 16712130775) (lf 8707493781512778776584) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 9002920926362240368678) (lf 1220629)) (node (lf 9076653868811560468630) (lf 16107552814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1004400584578973734) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 8707854069482969071624) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 981902379597906006) (lf 9003074055346641010738) (lf 8043618171440365453450)) (node (lf 1564855) (lf 8043744292016778559552) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 122608163815484) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 9002893890470824935436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 1400995) (lf 85772107743256) (lf 9002983994349209714758) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1004421478253002834) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3187075) (lf 882795692287361060) (lf 9731956871)) (node (lf 1071961176664260774) (lf 9150449837458353291292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 1004423673115541524) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130805) (lf 6936714436824497684488) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659603) (lf 11677491246) (lf 7231970447087142141994) (lf 5838659603)) (node (lf 12953395353) (lf 117660629778496) (lf 12953395353) (lf 12953395353)) (node (lf 16980386013) (lf 990896932522786854) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 666609717644263436) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 6198790635077291409424) (lf 909830485801779260) (lf 121508719730843)) (node (lf 1613893) (lf 1080983771161509966) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1004423676336767044) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 9002956940865608237068) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 8707601874500905631764) (lf 1597573)) (node (lf 778263) (lf 6862945479326081286160) (lf 891820483728162884) (lf 778263)) (node (lf 14564253833) (lf 1117024663613931610) (lf 14564253833) (lf 14564253833)) (node (lf 1108016365720617126) (lf 990900776048754758) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10268778629) (lf 3277145) (lf 8117540251321749930004) (lf 10268778629)) (node (lf 127005875314855) (lf 7084387477402337886232) (lf 1098989367538286666) (lf 127005875314855)) (node (lf 7718199315) (lf 945832893937762316) (lf 7718199315) (lf 7718199315)) (node (lf 16443662515) (lf 122610311299164) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 878301992559493136) (lf 9002956954059747770404) (lf 5435957257)) (node (lf 133603213631667) (lf 102265856147496) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272279) (lf 891817740586237988) (lf 15101272279) (lf 15101272279)) (node (lf 9298289549712696230074) (lf 846751502105542664) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 16913031292) (lf 7231970451485188653106) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 138553498501216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 990896932791222314) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 7231889365801174908940) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 9002776801278559600660) (lf 4630618117)) (node (lf 1318945) (lf 16107307024) (lf 107759119499332) (lf 1318945)) (node (lf 14698537163) (lf 1004393985495842824) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 972888576562495562) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3228003) (lf 7969741127546529169444) (lf 9597722763)) (node (lf 7046766629) (lf 9298140881439586730008) (lf 8117540285406610391122) (lf 7046766629)) (node (lf 6241804357) (lf 860277698713649172) (lf 6241804357) (lf 6241804357)) (node (lf 139104933028069) (lf 1099008066416705644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 981891931351760920) (lf 8117414160427787976742) (lf 3422773267)) (node (lf 12684927125) (lf 9150548923247225389096) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825608357357895706) (lf 1004423674189283364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 9002920909869565952008) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 945853783786258482) (lf 6107144219)) (node (lf 139100906021021) (lf 1080981570527608886) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1098976173398679602) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 7748479264659274694668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8117414150532183326740) (lf 1006706695)) (node (lf 12953329817) (lf 8265105194513416765456) (lf 9003074065242245660740) (lf 12953329817)) (node (lf 15906611341) (lf 1004421473286946824) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 122610042732624) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720907) (lf 3482023) (lf 8707664933691781955620) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 16107405340) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544200349672228290580) (lf 891794096455729172) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16577781943) (lf 6936642379230459625480) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 13087604776) (lf 1098969576328790054) (lf 10182728842672787832836)) (node (lf 2039991) (lf 105565330604086) (lf 2039991) (lf 2039991)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 9003074032256896827400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237020685) (lf 1135024766928781398) (lf 8117450201319434911804) (lf 51129237020685)) (node (lf 12953559201) (lf 9298140903429819285568) (lf 12953559201) (lf 12953559201)) (node (lf 1990819) (lf 909834889686761540) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 891789699013197836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3457359) (lf 891794097059708948) (lf 1122313)) (node (lf 1315106069458231330) (lf 8043483061248158040088) (lf 1098987168515031110) (lf 1315106069458231330)) (node (lf 113813078204559) (lf 860278797688422412) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 122609640210514) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3416479) (lf 882795693897973796) (lf 13892706443)) (node (lf 4362461225) (lf 1080977170736201756) (lf 4362461225) (lf 4362461225)) (node (lf 8191327264458147414166) (lf 1062954525352886292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114393) (lf 738665112659066888) (lf 16712114393) (lf 16712114393))) (node (node (lf 14429659287) (lf 13087752250) (lf 7453367404769078444074) (lf 14429659287)) (node (lf 1116998272919339160) (lf 136352327729216) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1135030266232520860) (lf 1062954526560845862) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 6936714439023520940044) (lf 2023663) (lf 2023663))) (node (node (lf 121508719763613) (lf 8043465042451602014224) (lf 990895278289190972) (lf 121508719763613)) (node (lf 1630279) (lf 9150593980134220103758) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1062957277017636932) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 990868890815528972) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 9003074034455920082956) (lf 155653)) (node (lf 6936696433977169445004) (lf 85771570872336) (lf 9002956967253887303740) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 1080983771698380886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1099000917779185732) (lf 1892455) (lf 1892455))) (node (node (lf 9739988966106397196292) (lf 3244369) (lf 909808495569223700) (lf 9739988966106397196292)) (node (lf 15369314469) (lf 95667712540696) (lf 111057654382666) (lf 15369314469)) (node (lf 1071978770998050958) (lf 882782499154460684) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541484) (lf 1099000918718709842) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 3383707) (lf 7969903257133114802212) (lf 1187857)) (node (lf 167128854757392) (lf 8265123215508996046876) (lf 167128854757392) (lf 167128854757392)) (node (lf 6510288983) (lf 1099000914557960212) (lf 6510288983) (lf 6510288983)) (node (lf 8389615675) (lf 765686708812726280) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 15033172003) (lf 8707746001783609655338) (lf 14429905047)) (node (lf 67624059232283) (lf 138552290541646) (lf 67624059232283) (lf 67624059232283)) (node (lf 778319) (lf 860290894329774122) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 7969732107153134878732) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3178801) (lf 7748380189865518874644) (lf 1597579)) (node (lf 1564833) (lf 1080956279209656336) (lf 9002902928456405270596) (lf 1564833)) (node (lf 14497136776) (lf 1135043461646352504) (lf 14497136776) (lf 14497136776)) (node (lf 13282196222757368004648) (lf 1062958376529264710) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342651529) (lf 3277149) (lf 8707854076080038838292) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 7896134288639582126104) (lf 1098993765584617552) (lf 8486285992611741450374)) (node (lf 133605092909203) (lf 1004423672578670604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1098999263142862940) (lf 16309182643) (lf 16309182643))) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 990882084955062308) (lf 720655664502898824)) (node (lf 1466517) (lf 123156577386536) (lf 1466517) (lf 1466517)) (node (lf 136903762043033) (lf 1004413778584485924) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329366077) (lf 8707709954294892953608) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805780629) (lf 131954482987054) (lf 882803388868755506) (lf 10805780629)) (node (lf 68723839311931) (lf 1080969475362652206) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714764448) (lf 1062972119015325738) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 7305712370893166362636) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3326269) (lf 801722102901522452) (lf 10000343173)) (node (lf 2214797329) (lf 9297978747454954586128) (lf 945863680867319876) (lf 2214797329)) (node (lf 129207314768011) (lf 891817738707189768) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 111057654505546) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3228009) (lf 6936741473815424745508) (lf 13624270987)) (node (lf 11342766217) (lf 1135039057694261272) (lf 9003074072938827055186) (lf 11342766217)) (node (lf 7852417045) (lf 1004396185324437524) (lf 7852417045) (lf 7852417045)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 13087506460) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 1499191) (lf 1135039058768003112) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1062972118612672548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 1062924286098538504) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 963883583041880142) (lf 9002956961756329164850) (lf 12550643867)) (node (lf 1135012671898730652) (lf 9298140900131284402234) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 891816086688284732) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 9002857861673805905932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 7453367392674450538516) (lf 4765048839)) (node (lf 8265006124671490523280) (lf 9150566924451595370512) (lf 1062958370958999622) (lf 8265006124671490523280)) (node (lf 1062970471896088716) (lf 122604674154504) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 14966128720) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537246853) (lf 3309941) (lf 846766895268331556) (lf 10537246853)) (node (lf 3154468903) (lf 8264979100320919928860) (lf 3154468903) (lf 3154468903)) (node (lf 103366625961301253300994070) (lf 81370236452884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393817) (lf 7748299118475156291592) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10537345173) (lf 963877533915988008) (lf 8707836071577133973542) (lf 10537345173)) (node (lf 16711606441) (lf 138550679928886) (lf 16711606441) (lf 16711606441)) (node (lf 12839492374438441861148) (lf 105014501179430) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974943) (lf 7231790286609372577804) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 131956429316192) (lf 7969885255928744820796) (lf 85837127663781805736280084)) (node (lf 581699) (lf 9298276011418640646208) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 122608700489796) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 945832893065330700) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 7231862348601457147924) (lf 155659)) (node (lf 8117414155484147122316) (lf 8043483056850111528976) (lf 9002983988851651575868) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 9150593984532266614870) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 108864469598278) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061028098951421956) (lf 3162451) (lf 990873288056635412) (lf 9740061028098951421956)) (node (lf 56628540153895) (lf 113259898847256) (lf 8117513259410799607882) (lf 56628540153895)) (node (lf 184724396580942) (lf 1004411577950584844) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852679251) (lf 122610042863704) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361898505) (lf 3539327) (lf 90166933454884) (lf 44531361898505)) (node (lf 11289920815357025861650) (lf 9150593952646429409308) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348761) (lf 1004396186398179364) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 801715505831755784) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 1966115) (lf 93465468338218) (lf 18143619751945)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 1004410480452206634) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 9002749775282748817420) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3162419) (lf 9002758786880050085908) (lf 1089541)) (node (lf 1564827) (lf 100065222246416) (lf 8117477227315245695044) (lf 1564827)) (node (lf 50033081278475) (lf 630578720997998600) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 1098987168514957382) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812045835) (lf 3440993) (lf 9003074038853966594068) (lf 1812045835)) (node (lf 2751782949) (lf 9298086838244058185752) (lf 1098997064119550032) (lf 2751782949)) (node (lf 1089988771729391762) (lf 122604942589964) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867109) (lf 129757338239080) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170760) (lf 13087473688) (lf 9003074047650059616292) (lf 87970662170760)) (node (lf 16443138213) (lf 6862972514117985091624) (lf 16443138213) (lf 16443138213)) (node (lf 16711884953) (lf 945860936114782244) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419772) (lf 7748515291257270468616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805780617) (lf 963877534855512118) (lf 8707746006181656166450) (lf 10805780617)) (node (lf 1423205656064114716) (lf 1080987067548958766) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8117369110137863028748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 9002812830075578630164) (lf 11074117765)) (node (lf 6509830161) (lf 8043645186436697161744) (lf 972885278631592004) (lf 6509830161)) (node (lf 13624713357) (lf 909801897895477256) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441399517284) (lf 1062972121162809418) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7748398213060121411620) (lf 7453250302387237781643)) (node (lf 10994736881380318601250) (lf 100066027552796) (lf 1062968266563846232) (lf 10994736881380318601250)) (node (lf 7852466245) (lf 860290892853379092) (lf 7852466245) (lf 7852466245)) (node (lf 7986667575) (lf 7969624018563054534664) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 9002893904764476096550) (lf 14161240211)) (node (lf 12282388647) (lf 113261375242286) (lf 12282388647) (lf 12282388647)) (node (lf 9224371956382669815962) (lf 860280998456541222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 8117540244724680163336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 131955220398115) (lf 9003001997752602951730) (lf 12550627467)) (node (lf 516143) (lf 7896134310629814681664) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 122608163618876) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 8117450174931155845132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 8117450179329202356244) (lf 13355786375)) (node (lf 417827) (lf 9298167898639304491024) (lf 9002956972751445442630) (lf 417827)) (node (lf 61028331806795) (lf 1098953083654496264) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 134148203995216) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3449251) (lf 8707709969688055742500) (lf 5301739535)) (node (lf 131403384971407) (lf 8043645193033766928412) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415315) (lf 1004421474092253204) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872496543863466164312) (lf 8707529810309797806088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 131954482937896) (lf 1098969576328986662) (lf 1237015)) (node (lf 1384601) (lf 136351925076026) (lf 1384601) (lf 1384601)) (node (lf 16980353243) (lf 972882534013272102) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 7748299120674179547148) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 136355549569144) (lf 9002902924058358759484) (lf 86322065875085)) (node (lf 1630403) (lf 9150548944137946316878) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1004421477313478724) (lf 7315693637) (lf 7315693637)) (node (lf 3195163) (lf 1062926485121794060) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 7969732111551181389844) (lf 1138821)) (node (lf 778273) (lf 9297861653864642740240) (lf 1062952873401057340) (lf 778273)) (node (lf 8486466157489704943750) (lf 1080987070501748826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520455) (lf 3424599) (lf 8117513229723985657876) (lf 11342520455)) (node (lf 100617059377319) (lf 136349643374616) (lf 9002983996548232970314) (lf 100617059377319)) (node (lf 1728595) (lf 105012756348940) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1099000919121363032) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 10939924496) (lf 8117513238520078680100) (lf 44531361882121)) (node (lf 12550824083) (lf 9298275991627431346204) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 882810541331480612) (lf 8120901657) (lf 8120901657)) (node (lf 16846250203) (lf 7231970428395444469768) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330573011789929414664) (lf 16644333688) (lf 9003001993354556440618) (lf 10330573011789929414664)) (node (lf 138001260044443) (lf 138553095848026) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537232) (lf 105014769614890) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050873) (lf 747674510937079820) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 7969759133148945661972) (lf 4630585349)) (node (lf 1564815) (lf 117657408552976) (lf 945863679390908484) (lf 1564815)) (node (lf 12175328513094792527882) (lf 860277697908342792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 122609103142986) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3539297) (lf 7453232293481722200100) (lf 5033385995)) (node (lf 7046766631) (lf 9150548914451132366872) (lf 129749620686928) (lf 7046766631)) (node (lf 5973368901) (lf 1098983321835044876) (lf 5973368901) (lf 5973368901)) (node (lf 139104933028083) (lf 1099008059235991615) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 7231970444888118886438) (lf 3422724115)) (node (lf 1351829) (lf 1080977171541508136) (lf 1351829) (lf 1351829)) (node (lf 67626072694859) (lf 1004421475165995044) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 9002893888271801679880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 909824986633027634) (lf 1269787)) (node (lf 139101174472891) (lf 9298023804341949300790) (lf 139101174472891) (lf 139101174472891)) (node (lf 942183) (lf 1004423675128807474) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 7305757406889440149516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 846758099175309332) (lf 13221798021)) (node (lf 12953329821) (lf 8043708236831480463376) (lf 9003002007648207601732) (lf 12953329821)) (node (lf 15906611397) (lf 122604673957896) (lf 15906611397) (lf 15906611397)) (node (lf 200119438647396) (lf 115455096930384) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1206980094371930122) (lf 3309933) (lf 8707628904894762926116) (lf 1206980094371930122)) (node (lf 129205167055019) (lf 117658213859356) (lf 1098999263142936668) (lf 129205167055019)) (node (lf 6241689621) (lf 882810540257738772) (lf 6241689621) (lf 6241689621)) (node (lf 16577880279) (lf 9002641686692668473352) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893651) (lf 1008913529384468508) (lf 972868784883367974) (lf 1677893651)) (node (lf 1581239) (lf 136351119769646) (lf 1581239) (lf 1581239)) (node (lf 53332555816989) (lf 860290894061338662) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 9003001974662858768392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 1008923975214694486) (lf 7453367414664683094076) (lf 1286173)) (node (lf 1564847) (lf 8265105220901695832128) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 891820491177246788) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 7453376399873705295892) (lf 13355901063)) (node (lf 1466531) (lf 6862891440528599253016) (lf 8707854103567829532742) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 1004384090159480844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 3219847) (lf 7748515306650433257508) (lf 11745239183)) (node (lf 1071961176664260750) (lf 7896134290838605381660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 105013293416468) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 738665111048454152) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838921751) (lf 13087653934) (lf 846770193803214890) (lf 5838921751)) (node (lf 16711688361) (lf 119859653066816) (lf 16711688361) (lf 16711688361)) (node (lf 15101304989) (lf 1004423674323501094) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 8707529812508821061644) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 83572547584016) (lf 8707773033276978577468) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 9150566958536455831630) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6778560549) (lf 107764958167108) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 8117540246923703418892) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 9002749779680795328532) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 7084306408210998558736) (lf 7748524331441874059332) (lf 86441664369572614215221262)) (node (lf 14564237449) (lf 9298276025712291807322) (lf 14564237449) (lf 14564237449)) (node (lf 66527500754985) (lf 1004423676470984774) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11342520453) (lf 3359067) (lf 972858890352525332) (lf 11342520453)) (node (lf 100617059360903) (lf 9297996766251510611992) (lf 9003074068540780544074) (lf 100617059360903)) (node (lf 63228026183699) (lf 1004418175020449804) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 1062970471157170268) (lf 16577880275) (lf 16577880275))) (node (node (lf 5436088337) (lf 927848735286345744) (lf 8117540260117842952228) (lf 5436088337)) (node (lf 133603213598867) (lf 105564391079976) (lf 133603213598867) (lf 133603213598867)) (node (lf 136904298930391) (lf 891802892548751396) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 7748479262460251439112) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 878301994572759086) (lf 846774591849726002) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 16644964472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 1004423674591936554) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018097) (lf 765688907835981836) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 6936777493816350752788) (lf 2483200005)) (node (lf 2214830105) (lf 136349106503696) (lf 1062957271447371844) (lf 2214830105)) (node (lf 15772278987) (lf 860280996443275272) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 1004421477716131914) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3309923) (lf 8117315080136474017828) (lf 10403029131)) (node (lf 57727112224777) (lf 1080987066072563736) (lf 9002984000946279481426) (lf 57727112224777)) (node (lf 7852499027) (lf 1004392886789505044) (lf 7852499027) (lf 7852499027)) (node (lf 16980582645) (lf 5460866824533992112136) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 131954482806808) (lf 9002857875967457067046) (lf 5570453523)) (node (lf 16443220133) (lf 8265123222106065813544) (lf 16443220133) (lf 16443220133)) (node (lf 121510733439179) (lf 105014367158308) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 945830694042075144) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 1008913531397734458) (lf 972875381953134642) (lf 6107389979)) (node (lf 12953559197) (lf 8265123229802647207990) (lf 12953559197) (lf 12953559197)) (node (lf 876611) (lf 1099000916571226162) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 7969840193544191967244) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 846758100785922068) (lf 1543577607)) (node (lf 15100813465) (lf 1080981567977472016) (lf 7748542346939895201862) (lf 15100813465)) (node (lf 129757137682628) (lf 990866691188293640) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091621) (lf 120952655151184) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940491) (lf 3178869) (lf 9002812838871671652388) (lf 9731940491)) (node (lf 1053937981793255562) (lf 136349911810076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 1004411578487455764) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 783718705078321192) (lf 8707809049979369701414) (lf 86321931657363)) (node (lf 12953510057) (lf 117659958689846) (lf 12953510057) (lf 12953510057)) (node (lf 8389402717) (lf 891817740720455718) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 6051198665889813790732) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 1008926174237950042) (lf 882808888037507132) (lf 51131384569877)) (node (lf 17248559293) (lf 1080987068756918336) (lf 17248559293) (lf 17248559293)) (node (lf 1597603) (lf 909834883244310596) (lf 1597603) (lf 1597603)) (node (lf 3195157) (lf 8707754992490189996044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 9002902902068126203924) (lf 13745036271623)) (node (lf 10773348921001831055364) (lf 8264843990133075312664) (lf 9003074066341757288518) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 1004393985764278284) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1062964968028889170) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3441021) (lf 8707745998485074772004) (lf 11745222791)) (node (lf 3154452497) (lf 9150512887853136592924) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571222) (lf 1062930883168428052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018073) (lf 8707601867903835865096) (lf 17249018073) (lf 17249018073))) (node (node (lf 12282159251) (lf 12886237248) (lf 882798990822244394) (lf 12282159251)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1062972118746890278) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 1080947483116503056) (lf 103361072988220) (lf 103914386137229)) (node (lf 56630687948871) (lf 9298167932724164952142) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 1062957271447494724) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8707854071681992327180) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 6125057704176870785044) (lf 286725)) (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 8117540273311982485564) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 9150566962934502342742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 909835989198389318) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740061023700435124228) (lf 3260753) (lf 9002920916466635718676) (lf 9740061023700435124228)) (node (lf 1026913085091496068) (lf 100065759117336) (lf 1062960569982255178) (lf 1026913085091496068)) (node (lf 1071978770998018190) (lf 1004410478438940684) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181843694) (lf 990910671653404760) (lf 17181843694) (lf 17181843694))) (node (node (lf 9346855575561) (lf 3408255) (lf 945846087204864036) (lf 9346855575561)) (node (lf 167130062716944) (lf 1080983767806066716) (lf 167130062716944) (lf 167130062716944)) (node (lf 8120901719) (lf 860278799299035172) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 6936777487219280986120) (lf 8255135803) (lf 8255135803))) (node (node (lf 7896026202252887867526) (lf 15033720928) (lf 909820588586516522) (lf 7896026202252887867526)) (node (lf 67623924949019) (lf 123159664394326) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843423) (lf 1004406082405629994) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 8117306059743079727116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3211569) (lf 7969741118750436147220) (lf 1335443)) (node (lf 1826977) (lf 9150341744470226436112) (lf 909834882237677636) (lf 1826977)) (node (lf 14497120392) (lf 14966128703) (lf 14497120392) (lf 14497120392)) (node (lf 1621361843598311464) (lf 1062958370959122502) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 9003001981259928535060) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 8043708241229526974488) (lf 990910671452045392) (lf 8486322021408760414342)) (node (lf 133605361344659) (lf 76972793782284) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 1099000919389798492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 878287699444989976) (lf 9003001990056021557284) (lf 720655664502898824)) (node (lf 2007219) (lf 16107503656) (lf 2007219) (lf 2007219)) (node (lf 16711950553) (lf 105014366961700) (lf 16711950553) (lf 16711950553)) (node (lf 68727329235005) (lf 9002857859474782650376) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268876937) (lf 1135014320159031342) (lf 7969876243231931924530) (lf 10268876937)) (node (lf 68723570860061) (lf 1080977171944161326) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 1098983323848310826) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 7453286323483111211020) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7969795161945964691476) (lf 11074084997)) (node (lf 4362346521) (lf 7084387473004291375120) (lf 8707809066472044118084) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 891787499385962504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 122609103339594) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3260777) (lf 7231889378995314442276) (lf 11476885643)) (node (lf 11342749833) (lf 92369446043676) (lf 990910672257384536) (lf 11342749833)) (node (lf 6241853509) (lf 860285395295158292) (lf 6241853509) (lf 6241853509)) (node (lf 8121147479) (lf 7305541231908302716936) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 8117450189224807006246) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 100067235512366) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8191345281055680184474) (lf 1098983323445657636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 1098953083654373384) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 981897981551394894) (lf 8707836078174203740210) (lf 14698127515)) (node (lf 532543) (lf 9298167921729048674362) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1004411581171810364) (lf 1876163) (lf 1876163)) (node (lf 3391755) (lf 882782498147827724) (lf 3391755) (lf 3391755)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 882786896194338836) (lf 9597689991)) (node (lf 303139) (lf 9298140877041540218896) (lf 1098987168514834502) (lf 303139)) (node (lf 129757137633420) (lf 1062954524547579912) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 129755190755408) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3252619) (lf 7969840206738331500580) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 1080966175619760156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151126) (lf 122605479264276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 7969660047360073564168) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876933) (lf 981891932425502760) (lf 9002983976757023670310) (lf 10268876933)) (node (lf 1581225) (lf 105565599039546) (lf 1581225) (lf 1581225)) (node (lf 15101305051) (lf 122606687223846) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 7305577262904345001996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 1117015863829921888) (lf 8117459208518689669180) (lf 85837127663781805736280076)) (node (lf 614467) (lf 8043744299713359953998) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 945863680263340100) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 972854491232206860) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 7453223277486374420500) (lf 548875)) (node (lf 8117414157133615890572) (lf 8264843985735028801552) (lf 990895279094595644) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 9298167937122211463254) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 108858027147334) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454791) (lf 3490133) (lf 1062930883168305172) (lf 92918464454791)) (node (lf 56628540203047) (lf 117657945423896) (lf 9002956974950468698186) (lf 56628540203047)) (node (lf 1513262256791076880) (lf 909832137485139980) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679219) (lf 1062968266563772504) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435957263) (lf 878285499884830736) (lf 1062939679261327396) (lf 5435957263)) (node (lf 12550856883) (lf 9298167905236374257692) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 860285396368900132) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 8117369107938839773192) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945329673) (lf 1966243) (lf 8117540263416377835562) (lf 48929945329673)) (node (lf 138001394393259) (lf 123159932829786) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 891817740988891178) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 7231871351402665394188) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3195187) (lf 6936741465019331723284) (lf 872488965)) (node (lf 1826971) (lf 102264245534736) (lf 909834883848290372) (lf 1826971)) (node (lf 58829174300683) (lf 1004379691844468744) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255283307) (lf 1099000917913403462) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885787659) (lf 3473761) (lf 6272640672762163413028) (lf 2885787659)) (node (lf 22542605918217) (lf 8043744270026546003992) (lf 120953259130960) (lf 22542605918217)) (node (lf 1089990970752647314) (lf 1062954524816015372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599349) (lf 134153237332072) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662154376) (lf 878297595049787416) (lf 7231889380094826070054) (lf 87970662154376)) (node (lf 1548453) (lf 1080959579355201576) (lf 1548453) (lf 1548453)) (node (lf 1117015867454570648) (lf 1004418176631062564) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 114852675792889672658288700) (lf 8117450172732132589576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563942553) (lf 981891933365026870) (lf 9002893911361545863218) (lf 14563942553)) (node (lf 1423205656265465884) (lf 1117024660661141550) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 876645) (lf 97862910869554) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 801717706465624076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 7231970434992514236436) (lf 13221601413)) (node (lf 6510092321) (lf 1080969473349386256) (lf 9002983993249698086980) (lf 6510092321)) (node (lf 15906611403) (lf 1004413776705437704) (lf 15906611403) (lf 15906611403)) (node (lf 200118431989860) (lf 1098989367538040895) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1155085) (lf 3195245) (lf 7969759141945038684196) (lf 1155085)) (node (lf 10994736874783047434250) (lf 102265050841116) (lf 1098997064119681112) (lf 10994736874783047434250)) (node (lf 5973254165) (lf 846758100181942292) (lf 5973254165) (lf 5973254165)) (node (lf 16712130803) (lf 8117197971152999383048) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 891803991053746214) (lf 14161436819)) (node (lf 12282290327) (lf 117659421818926) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 1004396186532397094) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 972852293282758664) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 131955221356622) (lf 1062947375842918450) (lf 14698111115)) (node (lf 1581247) (lf 8043708263219759530048) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1004418178241675324) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 882782499758440460) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 882786897804951572) (lf 11208351879)) (node (lf 1351843) (lf 1117024658647875600) (lf 8117540278809540624454) (lf 1351843)) (node (lf 61028331806791) (lf 1099000913752653832) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 134155384815696) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 3506553) (lf 9002857874867945439268) (lf 5301985295)) (node (lf 131403384938639) (lf 8265006121918684200988) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 990896931314827284) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417176) (lf 9002677715489687502856) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3691192343) (lf 1135014319756378152) (lf 9003074048749571244070) (lf 3691192343)) (node (lf 2039977) (lf 138550948364346) (lf 2039977) (lf 2039977)) (node (lf 14832853149) (lf 972868785353195558) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 7969660049559096819724) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 138554572824700) (lf 909830484191166524) (lf 121506572230805)) (node (lf 1663171) (lf 9298122896727891165262) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 990899682979577924) (lf 7315693605) (lf 7315693605)) (node (lf 3244315) (lf 1098955282677628940) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 8117306064141126238228) (lf 1204357)) (node (lf 221207) (lf 92368640737296) (lf 1098981670956892220) (lf 221207)) (node (lf 14564253893) (lf 9150593986731289870426) (lf 14564253893) (lf 14564253893)) (node (lf 16577781927) (lf 972886377539240006) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 3490135) (lf 945837292588253204) (lf 92918464454789)) (node (lf 96218610196615) (lf 138548666662936) (lf 9003002010946742485066) (lf 96218610196615)) (node (lf 6107619411) (lf 76972189941772) (lf 6107619411) (lf 6107619411)) (node (lf 16846332147) (lf 120959097700444) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957261) (lf 13087408144) (lf 945846088681275428) (lf 5435957261)) (node (lf 16308986035) (lf 95668786282536) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769369) (lf 882795693293994020) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250171) (lf 7305757404690416893960) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573015638421454856) (lf 16644595832) (lf 1098971775352242218) (lf 10330573015638421454856)) (node (lf 7010609527555859234970) (lf 16107962464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106389051217826615441096736) (lf 93464864358442) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050865) (lf 8707610877302113878028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 765693307493105684) (lf 1409392645)) (node (lf 1826959) (lf 119856431841296) (lf 972885277557784644) (lf 1826959)) (node (lf 12175328519691862294538) (lf 1004392885984198664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040960235) (lf 945866978798223434) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3162467) (lf 747687703466000420) (lf 5033517067)) (node (lf 57727112241161) (lf 8265123213309972791320) (lf 134148204068944) (lf 57727112241161)) (node (lf 7852466259) (lf 1098955282677751820) (lf 7852466259) (lf 7852466259)) (node (lf 16712114419) (lf 1099008064269221996) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 846767994779959334) (lf 5570207763)) (node (lf 2007205) (lf 8265105207707556298792) (lf 2007205) (lf 2007205)) (node (lf 67626072629275) (lf 990896932388569124) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245805) (lf 8707754990291166740488) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378259) (lf 927848738104918074) (lf 8707773027779420438578) (lf 1946378259)) (node (lf 12685107357) (lf 8043744286519220420662) (lf 12685107357) (lf 12685107357)) (node (lf 843843) (lf 122607492726834) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 7453331359479384997900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7748479269057321205780) (lf 7231862348606289805445)) (node (lf 15100813469) (lf 8265069165716397735952) (lf 1062957271447568452) (lf 15100813469)) (node (lf 14832672909) (lf 1004418174752014344) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 122609640030288) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206980094170578948) (lf 3342701) (lf 801730898994544676) (lf 1206980094170578948)) (node (lf 129204361715851) (lf 119857237147676) (lf 9003074078436385194076) (lf 129204361715851)) (node (lf 7852498965) (lf 882786897200971796) (lf 7852498965) (lf 7852498965)) (node (lf 16577880247) (lf 6051198663690790535176) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 1135014318951071772) (lf 91266445082662) (lf 1946361877)) (node (lf 1499305) (lf 138550143057966) (lf 1499305) (lf 1499305)) (node (lf 8389369947) (lf 1004406082137194534) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 1062924286098735112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537319477261) (lf 1008923977362178134) (lf 882808886426894396) (lf 33537319477261)) (node (lf 1581121) (lf 1080981571198697536) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 891820484734795844) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 891789697402585100) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 7748524305053594992660) (lf 13356032135)) (node (lf 1351717) (lf 7084252369413516525592) (lf 9003002008747719229510) (lf 1351717)) (node (lf 100949364644899552838074382) (lf 860277698176778252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3375485) (lf 7969876235535350530084) (lf 13892722831)) (node (lf 1071961176664227982) (lf 8043708243428550230044) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 81370840555540) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 7969732104954111623176) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10268893331) (lf 12215148598) (lf 846770195413827626) (lf 10268893331)) (node (lf 16711688345) (lf 123158187999296) (lf 16711688345) (lf 16711688345)) (node (lf 139103322218653) (lf 105014501376038) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 9002677717688710758412) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 7084234350616960499728) (lf 945859281344397372) (lf 121506840682645)) (node (lf 1876165) (lf 9298140911126400680014) (lf 1876165) (lf 1876165)) (node (lf 16443613413) (lf 107759119622212) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 972854492306014220) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 6936723450620822208532) (lf 1204359)) (node (lf 1319067) (lf 7895963147455695224848) (lf 7969885260326791331908) (lf 1319067)) (node (lf 14497136836) (lf 1117024664016584800) (lf 14497136836) (lf 14497136836)) (node (lf 1621361843598311524) (lf 108864469794886) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 92919001391241) (lf 3391835) (lf 8707836061681529323540) (lf 92919001391241)) (node (lf 127005875364007) (lf 8265006119719660945432) (lf 972892974139195472) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 972854491702034444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 1062970465587028060) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 963877532305375248) (lf 972867686445547556) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 113260972589096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509721) (lf 1004411579561197604) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727732084829) (lf 7969840191345168711688) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268893321) (lf 927848737299611694) (lf 846774593460338738) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 16913399932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 105014769811498) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018081) (lf 7969759128750899150860) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 7231925398996240449556) (lf 4630683653)) (node (lf 2214830097) (lf 138548129792016) (lf 1098986069003206724) (lf 2214830097)) (node (lf 13893197963) (lf 882810539452432392) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 990902975072010314) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3342691) (lf 747687705076613156) (lf 11476770955)) (node (lf 7046766601) (lf 9150593950447406153752) (lf 990907373722501202) (lf 7046766601)) (node (lf 6241804309) (lf 860278798225293332) (lf 6241804309) (lf 6241804309)) (node (lf 16712114405) (lf 6051162634893771505672) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 7453367402570055188518) (lf 10134659219)) (node (lf 16443220117) (lf 1080987067146305576) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139091) (lf 90166933577764) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 972852292208951304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957988797898440714) (lf 131954483085370) (lf 990889780731052082) (lf 85232590957988797898440714)) (node (lf 16980123837) (lf 8265006138411358617658) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 882810542942093372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 8117414146134136815628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 8707709960891962720276) (lf 2617319431)) (node (lf 12953329809) (lf 9150548910053085855760) (lf 8707773038774536716358) (lf 12953329809)) (node (lf 120959836651660) (lf 1004423672310235144) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177957) (lf 122610311200848) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 3195253) (lf 7231970443788607258660) (lf 10537246859)) (node (lf 1053944578863022218) (lf 138548935098396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106587207) (lf 909832138022010900) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 7305577260705321746440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876947) (lf 878297596123529256) (lf 9002956955159259398182) (lf 10268876947)) (node (lf 12953510041) (lf 123157516910646) (lf 12953510041) (lf 12953510041)) (node (lf 6510321693) (lf 1004411579695415334) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 6272559594774731063308) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 1008926176385433690) (lf 8707746011679214305340) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 9298167925027583557696) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 909804095912099852) (lf 3227925) (lf 3227925)))) (node (node (node (lf 22541129293831) (lf 3539279) (lf 909808493958610964) (lf 22541129293831)) (node (lf 10773348921001831055364) (lf 9297861658262689251352) (lf 945866977925791818) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 860280996711710732) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 1062972121699680338) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 3506557) (lf 9002893903664964468772) (lf 13892706439)) (node (lf 4362461201) (lf 8043744272225569259548) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061472918) (lf 1062972117538930708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 6936723444023752441864) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642899) (lf 13087801408) (lf 7969876238833885413418) (lf 14429642899)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1098983323579875366) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 7453223273088327909388) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 9150269686876188377104) (lf 1062952873400860732) (lf 121506572181645)) (node (lf 47834057990151) (lf 1117024662808625230) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 1062972120760156228) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 9003001976861882023948) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p38326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc152541b8326506645687e991da1fa217ac2a1054e184c17a47fd8ffa087244bc8b3112d20e64768838a82f03d48afc25902594096812915ea82b09541ef541384b60f7aa08c78505de08e2a07c0770c321052a06c0fd01f200aaa05c57f0f261662a04c7930a26157c0ab93e926d24ff2a03d407096e13442669068a80f501c26284c120d5501e84984d9248112b61f884aca287450c8a284d9204d450e26884cd20414096a03902509b2450aa03c4c509824082a02c3d501ea4c8aa01c17b27b950061378047277a4ffe2e08286a7fb09041d181b903c94fee2629242a7f313642629244a7ef1e3c2c193f5092e227444f890511f622a444993950426139a3fcc8550ff14fd60de8707092e14e29f9c70f07314ece9d990f5201a12fc87c459d8afe167259bc5110a0e2cda9f8c5150a22141c55853efa49a427426a92c6a7db19b433585dea7d722b4475c8ed11d54fa62bf82430abe16629f3cf231da2076477553e5a7ca4f9c0ee81df1d794f9e77481d91d9d4f9676d8ec303b63c829f1c06b008a029a9cfc601273d4f86839924f097249229efd0a724aa130c96044ad8d4a12b29ead3d515b94f762c586d9082213fa8afd02d22be130c8a653db9a0a3a142618e04a7b3418490284c323c112b60a784aca7af0fbc32385dea7ab2dec1d18b6ca7a7173c01082a687370f441cd53d1808e01ac05352e1956a4b8424b8c0ca79f051425753cd8036008405353cba7724ef29e4c01f014d4f1e25c84c31a6a107468c53c5a78a12ec25990f6a78b444c26390f4a7834f0469d53c38b16161c29753c19a5e12cc69a53bf863e00ac16981cd07394ef603582a6a77716242c584a8a773185c3098784861709b418553b787e2051425653b58e1e0e6a9d9d3b3202612ec80b53b389aa130c88a53b187e212b29d7c8c90f87229c3e15225a44a48cc235923e873b0f441ce53ad838a082a9d5c64701960b7a17bc3d505ed4ea62f38624a74f0bcc9d2c6790cea177a2d5c7a30b554e8e0bd84fca74309ac05b82d090bb229c42e47e1914e1f823f1c8470fc54e7e02a8286a73b3d247aa84c11e5d4e6e9cd84d7097e3d2a9cdcf49098a3d529ccc5c30b8a1c6a977c61925dd4e5e3ba8777081612029cac5110b314e4e3d385a8a7231e9c13183dea71f03d409543c187824e363cd83dea7171e341ec538984be0f7a9c3c3e30bda0fd29c2c0af268d4c262f59308a70717bc319826b015e0a04167930f100d4e061f6858d0b1610529bfc26126c54df63d3937a905b02dc167412f91e620b2094c12f044604a29bdc58704c616aa9bcc14f09610d261e58348a6ef00d41fa808526eb1efc42c5373806a0fd29b8c3ed00e2040420a536f869a4bba9b6c04d050d4dae1128235024d4da645587f391f61fca990c51726414d9e38587090bbd4d9612f936381ea04b2143c26f050d0a9613882a4a5df09c4977531b8b1a040498d448587da0bdc242807708294d8642888b1916622c29afc04b027e00aa107c58907a21c643c2420d841a087c10753418b7e4d04329427f8bd209fa9aec60f00ca10229adc27d26b3021c9abc8090f7f23d43df53558ce21a129a9c11301a54d463878784a69f206c405534d912224143f2534b857a09f29a4c7230ca54d1e017811501a54d163d68856a687182c32785bf2683233447988b6a67f068c405428184ce00e4140533d8c62193a99dc267050107d6392865083db039c0f681f504714ce61fa88d18ca6216c40dc8e711a11ed63da881aa66f0aec13e486b90d61ed6479885683471ed4468864e8337068c0cd8238a66b17cc14053338dba061427e5331848608742cc87fb120a22a2997c86b11e61f2a996c1db01b14cae37793298fd622cc47753278cde1a12992c63d0bbe009416f53238ce20bda990c3cb02de1b241a586ef106e2414474531f8e1a15223adc0bf01cd1a262c385aa8cab17242e381ed03ea1d6a328c6550b5e1942341c6830eda1a2298ec6310ca51ec62f18725060a209c41487b10f6a233c462864d8c9a16cc3115317800e001498b413f828204fc11c5311905a23cc46e4813a622204a98dc67b09094c661ea82f48eb708e40bc8073027e4bcc98c47598eb21da43ad5319a5ea061a417c009000620ba98bc68f06154c562c6848490cf229c43352fda5fa206a430c8f310d51eb63d68860a627001c000860d05254c4647988c0a19318cc31890c8a61f23cc40d530d90c621b2985c007000618cc16753098e4a194a983c17b04714c16319863122f54c0e00480012603182c20348c38f62230a431c7b110c520be3188434902b205447a882ea5ff194c43592fd91e6233297dc8f5102921ce30085fb24ad0bc61ea82f08f731ee4439481d902a23d440e52f991e6204a40fc83111ce207a97bc6011f9d1f6646d87d8a5eb05fc0c1802aa5e706040be802a82f305e40bb802a87bf0f3c1ef52f18e1a071c2a452ef80ee0a9a976c58908761212975c3b304aa0f7a04bc83f120a23da047c08f012e00aa55ac5130a22141455a52e9844208a410552e7844608ac105427d84ce09f2972c7710ed207141cd52e380de01cc11c52e1a5c214442838c02a5c3305c2828c06a5bf12d426390949daf4b7c76b802f00663d7276bd2df1dae00e475e52df806200dc01e8ebea5bb176c2ec8095013a00aa96dc24f07b1) (ReplayFast.packedGroup 6 0x2162a68c20d25ce082ca688126a923095ca4854d1808a0244a5b54a987a252a2a67c40b09015336906905909b24762a65c069014d53269fb8598a98f08ac09654458e1a5112a62c40f090552be121851302ae52bc9f454c38fe6079aa60d3ab08b952fe03d8422a97b088c1ef54bb912222a42ce54b9853a0c6401553898f4a4e22a49c1b9292552de0e081c3005552d60e48238a9270e9ca4954b382de065a9c6c25f271952c60e3820aa95f50640cc54ad8faa235aa55c6d50f0952a6389839b0d3f1a7c3c254a784aa52963d283dea75b09549d654a38c4a52864618808a93f2144a4ec8b10b39526e3dc87fea93300ec06b54978e2e0e72a4ac1b90746079aa09c79b2825524e382838aa9231e8c2d4548f8c7a0b6a983c58b260d52363d193bea9171e9434354898e62521e46c884aa90b058c0ae802aa907038ca2f54518f325142a40c57504ae239aa3fc1c7288951f62ce9419032d51ee46188cea8f31e642b9942ca8ef0bc417b867505bd51d603d812ca8e71984341543f8ae61e64a1f54719022217aa14c3d92852065aa37c7190a9951b60519364a8d7055c0c954698d9a519e0ba84e8a8cb027c12c8124863b1c4c0e4831d073d518e3f987fca8c31cc43fcc7f91201517e0518128a8bb03dc096453b837a14eaa2dc223046206caa2cc0a122bd515e03582a4a8ab19bc07b93270256114c98a54538cce1a12a28c2570aee16a2a27c5730b5151360e3854aa897131491a54498456049aa23c7030a75511621d854aa88717bca119441a69e194aa1fc2630b5150f6071812aa77f095c9df543b83a21c642a554398816120aa1bc15703c950d607a9318a8674da40f3543181ea509aa17d3610b3521563c98854a85b09842d4542b8fe61f9aa14c7eb10a1509e3389318a84b19ec98c541191b222f29fbc8d911554fd629493e184ba1a229e5c0e3040d4efe2ba85a8a74f22dc4545395882a108a034c06700d208e29c9c7b70ffd4e2e10e88baa6ef19bc2435373803a029a9a4c40b09fd4ce62b08598a66b22c42cc53318ce20bca996c0cf02514c9613a93be890b0f54242530187aa50420f6c04b03d94b862bf9330a5b70f8c99c46558096195217ac27105e9243636393f692174fc4970490987aa4e9a483c271279524161f193769207501c9f048fb8f1e4e5247cc037265923d6139932491e717ac9a448ed8b024fd2473c5872725238e1e3938a91b70f8c9b9482d8c6a20b2459c3e52601229e01e9334914717cc99d427f84ce09fa13cc26704f10b3613582cc85a309ac16842cf84d60b3a21cc3e70871166e2bf859a88070f94201440987ca10221a5c3cb06950a461348290852709a4149443587ce10d21a3c3cb068d0b9e1e682e684f7099c13d430d84da0c3242ac3c725b50f661e383d887eb0f8c1fa440587ca1012203c3e5080d127e1f4849e8a77160429d44738b0a11ca3f7c8550fdd214e42a8852907b215441e482390aa208a10ec8b30439223e459888e8fef22cc3fb487d916621f2423c8b311451fae45987ea8023211c0084845908e2112415c8471055204642388108fab211c3ea47c5908e1f1241ac84710691ede45387b69113229c44447d3914e1f4a3ddc8db0f7521ee46d887a912b23b444a40b991f602e246cc8fb11f1227e47d889e916f241445b47c9920a1f2244ec90511392246482889090ef241443b483f920a20fa41bc905106d22fe46c88e2914b2364452489b91b2226a421c8d910851f1e47387c6910b239c442486f91ce21ba414c8e710511f3e47387ce910723d4441482791ea209a401c8f310051eae47987aa911b23cc4464767921a1d9a45ec9070ecd22ee4858766917324243b348b792061d9a2dfc8bb0b7d201645c85be900722dc2df4801917e16fa3ffc8bd0b7d0876401821c8ff7200410e47ef900a08723f6c7ff04391f263fd821c837f1fb40df47c78fde06fa05cc7c701711eee3e480b880231eec00847b78f6e00423d9c7b300211ebe3d780108f571eac008438b87920e2a29cc5810a71139e2c184e689cb160c27244e98b0613a223bc58508ed11d62c2847488670f9c219443787ce10da218c3e7086116662bf85988b2b15fc2ca45978afe165a96fc4cf25bd502e127940aa8030b0ca0053f387a24fca98fc589263d16ae2c385aaa7a30b0c9e853bd84e24ef29d1c58b27454f5e13993d6a76b0f449da53cf87e24f3a9b7c61926dd4e8631a93a0a71f097c9c753798d4a4de2a11c5ef05014d761f2935ca6470f5499152f18ae24bc2179c3d505e50be61ea82f88913163424442d984e60b6216ec27305b90b6e13982da8a8b16242a2444787de111a241c58d090512062c68480890f1634243435387a60d4a254c3f109510e7e1e8839e87330f441cc439787a20e5a153c271054d0a8e13882a2855309c415442df84e60b7a258c3f1096112ae1f884aa854309c415045018b16140227fc58b09fd13f62c584fca5d70f44975431f84ea0c7a170c27305c110561f68414895f0fc425744f98b1613e227dc58b09f5169e2c385a6a84319bc976454d8b1215322a4c5890a91151e2c485468a9716242a545a58b0e16922d1c5870b4516a62c385a8a81f0fb4a0754038a46500a9e9c5fb26d94eee1f893baa75709cc9d545dd8bba4f4a1e0c25507814cce2c59332a83f19c4343541d825a)) (q (ReplayFast.packedGroup 6 0x35cc26a84cb1ab235b420e95cf101e1f84ae9815a9aa32034adb95a51a0e00f4ad195c5100e203c09787e102b6561cad58333064e1bec6aa8d5107460ea418685b10d1656fc36155ab8bc217f46ac95c5101e2174ad28d07007a0fd2ac6c0b70c6a10daac3d5b7101a5694683803d2b8a203c3f0815b1ada133c6ac845718f60764ad54d77889235846b28d6981624d1a406d5a51a0e00f40ab880d1ada132c2678d731ab2571422b880f18f611243e98d610162035a406c3331aaa0c9c6a881570312569468387790ee20f4c1e786fb06f60aacab9880d108635dc6b984d5097e35646b485fd0d321b0c38e87572b0e0eb26bbcd7703121becad28d07066635541e983cf06f60aacab988070f5a203c42e95bd18725734405881b025e0c9c6a895b72b4656346b48693061a0e94add84c32b8556eead28d070bd256eaac6c6992b1a1b0c297856909515736ad28d07007a17f42fb8d59270e35eaaded5a51a0e0aacab9880b10361bec20e8d771ab217a426a84c31ae635a434c95bd0d8617dcae68d7aab7b569468385e90e3a56f2aecc68b06195716ad28d07007a571499d55c3ab863562ae9c1dd2b55573e61c95a51a0e0ae4ab955ab86663552ad1d5ab1aaa568c1998d7eab47573c6b984d72b45573eae995cf2bb235fc26c95a2abb356ac6aa95d32baf080c1e883cf2bab1d341e255d3abaa574c6ac845518f6568c0a98225045a0f3c6b9820703b62b42aeacd7b1a9a56946838d770bd2568c01e933f2675574ead28d071aee17a4ad1803d2ba3564c99d55cd9a9a193aad5c3cf2b46054c112822d074256ac1028c7b03b22b42ad5d5cd2b563542ae6d5cd064e35faae7c4571ab157361d095a52b46054c35483432b6a13146b455ad874e2d9aad1ccbf06620ce41928d551aa256b4ad155cb90761fac0c955c9901e1f4c06b55c7917e1acaae2c5f51ab217bcae1c4551af557061028457041156fead28d07007a4cec405881b2b7e35540ee8d732b7b1d24ade55bf8e9656f66bd95bb9a9a194aadcc6990d8556de09b81351ad23544adac3d107a656660a786a5063d353631995991a9956cead28d07267617cc19c8d7eab63565c06955af80060014168881f061956b61e883cf16ce561ead39586ab570f441e78b672b0e56a61e883d52b1d569611a8225045a0cbc19b83351aaa35fc65f95a518f608140ec84d91ab24e7c1638c39024a044c50255a5864635441978d55066e0f4411a822507aa0f3cad282c72b46569c6a6837f16922d9c17f812d145d569e1e883d5291d568e6bf8d550ef21e0c3b895a2ab4b0cdc6bf832f1aaa1de43c1877127a6568e3408d7b2b431d4cacfc725173d56762f1864eab3702bc06b559987a20f54315863105c2032c6b055978f9e202aacac27d2b27203cac8c85d07e9563e05f82d8ab1b13742758d5d2b17182c0308408a753182c9d4558989d64edaac3c37f1a99561634c93ceab070f4c1ea958180d60a82aa6c50f2a9955fe1e48705116d55f641b8848aaf709cc13882f2aaf3129428055778f3a1a0234fc6a30d3d55d63828730aae700f413c55718f4650b2ab7c76b09fd55b613085aa8de34fac378556b82f606caab4c0470055559e06280bb08c122be12680ed115e1672ab2c0e304a6082aab1c0892ac34d5c13e555f87f6108aaaec1d10e321522a80c78b2a01556e07880f30055556612e944f8f32513aaabc26311cd169e12b85a6aaab098434455538d9a05d41a5555185ee51dc3b692eaaa5b0e9c5b545dd81ea1774a969364aa9f15840f3554d82e21b1c273554b86121aa41a154618ac20e9ca305549aa86551e41e88b48bbb0d54a36938f017e09cc07a825f2a8e0f7c3b4876d05ee17749b2804300d64ef401585cb05be072418a839aaa8f51b49c780bf01ea0ec4a3b82df0b964ef49b2535f817e09cc9af5433848606ec2aa94330b3155165b0954382de1b241a5438b83720e9c382838aaa8307740ef8f6eaa7f17349de553d8aa6158456b553b830a1402a3ec24928f954e62a98a7eaa6f09240cb55358d8e1baa5aec16f02e22d72a97c16f2a5d54ce0e08204aa6305340a48238aa5f1e3c124851728f954b698c82f10cf20d9c1aa93bcaa570efc9c65529838a0edc1025527838a0e72a92c7690d0d548e18a93b4aa43038c094551f983e29bc2458bfeaa3b19ec0808486aa3703940b4820ca9ef05d4a7b5519817e5452a8bc0a30259545631e82dc907f0b7406180bf02550e2e41f838a8a771c1c29d47f58af21d5a14ec1c52769078607e829d05ed042e02180e6821306e41e4823f0216078408481130fda1fa40c8410b8fea1fc43f487c902160642a7cc67b29f1544e32282deaa231c0c398550f832e54363f5883aaa170bc416992f2aa130c64a0648af88e621ee43d88aeaa0715741249502aa0f061427f550582f613faa81c5132a0316649fb872ea9ff20f43b354fda81a0bdaa7dc3f107de151aa7cc10105ed53de3668348a9eb4c6c9d59424a9e7110c0e7854aa9db10eca7654f18fde21faa77c1cb047153b63b4876d29d7152c11593148ff31fe40f3546183721c14a3081e6a9d31fa43f65463a8c60792a73c5e707e9539604194aea9c71fe439754e18096039aa6fc17b26915376115854aa9b7230c402542582025092a6cc3f529af034c3ea885ea9ab217c1fa54d39186) (q (ReplayFast.packedGroup 6 0x108a630cc61195e368c7068df51a4e217c40888b30066346a706cc35195e368c4068d4d1c3e318403088b3006611347308e4308d658146cf80b7086a22cc40683d307aa21d4436881110c609f420382ab0c0a0a8a6d1c8b304ee57442f784591d5132be6308ca9195e3aa46d185af1c19368e6548caf1d5222cc63080331b4618ac7248d9f0c6a390c2258df5267651c46934e49916600cc1e883d505c202a415c81132b6209f2706c80d1a9a387c03088b304ee16b4ae8844b1cc2390c23580b12be6101a6d1ccaf1d5232a44598c6100664cec4068d4d1c3e201c407886110ba349c6fa844b1cc2390c23580b10869349e459803307e932be6548c61195e390c0588d27101e1f4c9a38e609a7b0fd46fa4d27a84622ca657c8b3195217bc63080332946367c6578d1b857209f2657c0af101e1f4c9a94c358c6618c46cf94a31c8522ce40688b31a4e30d469e8ca92ba600bc6304c35995e203461a95d31a3618cc31895e69a37203461a95d3195e560c6a68d1b0556580a61acd271166368c61a802f18ed368e4598d271b4600c4017833518e1368e6938c2b195e19243c182350ee2089409286812c15349e4598d271b46383401a803f066a30c2706cd27195e20346a68e491c1a399e22684229c9308d4112812d2bf938366d18d27195e19244068d4d0f0608d43b882251c92399c7068c449c9319243c182350ee208946258e0d8cfe39240968e0d2be1399e6578da31a4e22cc4178e49846a08946f08601025a38349b6482f88d620bc98693029b47349c4598001101a353469e8d1b2bca3454afa95fe9a4f56ac4064caf916620346a68caf1a7a346c6a1860b1b46578422995e50bce3484693958308d60aac98187ad1c6323043114da3916632bc6a1880d1a9a346c3c182350ee2089463b803b2bbe3452657c80d2ba6368c6578e311c9200d40178c829c9330fc01d8c2a9c632034ae98d4d0f061dc4225936b0d0e38c4afb8c2a9c6320346a6802f2bf132be657802f18cd368e001880d1a9a38c422684591cce39247548e2508d64c0c432886f086a18d463d8da29c632034ae995ea91672034adf88b32bda38c416095e19a2a11646a14e31abda22ccadf880d046a089471895d3025a3832718d5ed11660aacadf880d1a9a34f468d8d15089a348431896029c1b1e0c3b886490d022034ae995fd1c1a28ec31986312bc21134718811b189557f66fa95fd089a390a706c80d2ba61e0c3b886490d020aac6a685e31476193c46788c32c12383408d8c44abfb1e0c4068d4d046a10a424487710c921a0470f8c611cc211ac08d8a58abdb22ccafe95ecac1f034cb06c7cd0f7e021ab05c80d2ba628ec089811718a1582630596078bc6188aafdc60b0c4557b6af687830ee20f541e78d3d18ee350c2f196051a1618cc3408b5316f2193c17f95fb11a9581663d880cac07178c30596018c4651ec32755ff98f6342aaf6c8b32bda57f6160880cabf71f4cad155f9992a046c6ac55f7846a1e0c2438c4518a2312c08b8d54abdb56fc4068d4d0f0608d43b882251a36345463b95df8896121c6938d2108d64ffe343812b022e2962459d5bf101a35341e883d307aa0a841518059003a172c17093ff1a7a346c6858d152bea31dc05795df0896349c690846b0c6a22caaefc3d107aa20341e982a30b960a8400e82e12b7e4ffc68580591a7a353468d8d152b0657d461a8d3d0f0608d43b882252bbe049434095ecabeb113422c8d271a42350c318846b016e22ce45995f3a61a10d2af8c11b2bd957be3e9959aa7ff4ffc40655ed857e2892adfc3f3101a57b4ae995d11a7a0fd442c88c32ba656faaf6c80d07e657ae6a68422abd31c8c96d55e79a16528c69055e5808200d461a55e3815e02c4af0cd892946376aaefc11318ed577631e82e0abb7219c3ff47b58f6a0fd29ffc3d307aa0a8400983d307aa4ffc1514c7b87a20f4c1ea82db18f60b62ae9c2c32b055746ae885e90bce3452ae8cdf50bea34f2ae7c8390fd9573658b82ff163957160b895352b874ca40c955bf9a9a346c30595830556188aadec1ff02d556ee2fb87490d8556de29e84a8a75301049d4827cab67018404453a99012230c9d455ab858a560aad2c0bf05c1568e05780d2ab0f35341e983d50c0a182c154806b1889528e1e883d50c8e032c170549d912e22ea9a7c03304fd35fea5086229af718cc4014d778c6a10d26b2d49d107535862f494a304fd35762c280ef043935663c187710d0e08d42438c89191e35562358a589a9b0f4c1ea8d078c3201dc1544c7b8b9600741544c3983fa1d52406cd771ab25694683880d007231ec22c8d7b0bde35346aa92ff1aee3564ad28d07101a00e463d84591af635342268d61006630e40018d65086a11ac20c8d5c901b35946bb8d591afe35ec22c844b18f63584058880d101e1f4c65fc11701a5203640695b3197d35fe6bb8d592b4a341c6bf8c7b089a35846aa8d738bde4cec9a7931c9aab561c6b9880d197e1c8c6aa4d7f9a9a569468385ef2b0e35cc4068cbf2846202c40d865311e635563948d55067e35faac3d5a51a0e35dc6ac845508ae35ec63d85ef1a9a4cfca114d77ab4a341c6b6c5f5008257426a8c60b080520364068d7f09b235642688d6d083a30e426b8d7308ae31ecae2880f0fa635da406d5b72b4a341c01e880d1aa2) (ReplayFast.packedGroup 6 0x5142554d85866a0cdc63a84d9197135661f893789a8f0aec63c4d43991a503c63e45a78f161cd22bbc7990aee169a69bc71903a20e7254dc3a9074e2a6a348c6910e0a0c32698c57f0aba1abc47d93eb0dd534b61dc93b494f729eca9c8a7c9a431e5c9a84d13a9a6188a687c2bf0c45342e10f944899df0df416f4cdf80ca0a4a666c631267d331e374861e987b178c61e4cb5822a036264ac0b101a506860d781a1047132060588c809907182c0308406990318c421a48b38c1622ca638c34d054d312e3878752986b182c3124c2ba5f61eba4b9c6c10ea5205e06480cb07391ed636e953a8c4302c431892ff086916c614983051052205a166c53d279d0a463c883d911e21baa146c7b5188a203416686211b52320c66a95a9007a04d46c4828d0b620b9414848158be61a3c13e830b025e201a2d8c80d056237d2148c973100e09f42d885ad061620541484973a5f204bc6ac428d8f6a320c6228da918560a341998e00851b56a46c4868f09ae37bc10184d71bde17cc406826907a20f541e783c50e9e37ec3198acb114e25cc0ab8807150a200c1b6828d162d30ae4068c832b5230d2596cde11b11188616687b5188a188463884d9066632d2310c3d1079e2cb466384d509b236cc3108db8965b2cb46158c4b09aa33d263bd44104f9312e5968c2b19ea3a5c26c95d71d5d30ae40682b10c1a30ac63b8cef189617d402083e3101a09a4347827d100e200c31a845119bd31de2698c4b86663402615c4d509b230ac10183331d4530ae40682b10bea010413e880b10360f441e783c50e3a30ac3a6874b16b23a72615c3cf07a20f1438e8ea30e9e2d6475b4b2dab520f441e78cc309aa13646cd8da70c43080caea42cd8f6a0b346df8c810c4256a46c24621999a01042fa8c95100e4c3c40682690c423724172882c95c3357445d462189aa11446e842cd8f6a0b346b68c82859b1ed46228c7719aa00f46d4880d06862b845968dfb0bde32544038809261e230c1668d891896170c2e986c3055a1b846fa860d0c410b36406837f0c660b941664b2d985617dc6c4837f026a20341e883d5055a0b94ab98b2d100e0dbc09795d90d852b8666a880d07a2089411683d50e3a342c6fd8c2b0e9236246f7820906fe07745704d0b807a17bc64a880b10362d646c48d95189532ee006830c98ef01042fa8c95101e21745e2c5f500820fd25acc6330ca523c642988f08f6b311468a8c771baa1ed2575cbc5178e155457547b58f6a32ec19c8d470096130426684d31a5a34c469b8145035656f23dacd131a1e0894116815306862d640ea82090f6a133c69847b58df6342c38e8da31b1e350c2f6803f06fe114469087b5274120d618688351001363e2fb86c30d32130c6964d0b826a363c6a18c2b0bee1d2468586c306fe1a2c1d6830d1c0f04bc4204d8f9c0e18ac3198d8e9c0f17b401f92da96b32d646894ae185ca2b826f0c2e510192d6640683d107a60f54ad48d0b06fe2d645678b4902ae0a2c544836d1635376e1d48b6e9bab34541988333197613646a34da39a16312c2e18d9f8ba61b0a6cac62b0ca5363e6258d0a9ab30a442da830a988b31141918d59064e351a6accc4506463454ada84c11a5934f617282ce98c34be41494c4584ee57446308325188a33d426c83271d5d349e319864e992b09f4156880c991f017c157956299130104aca4c61988a37d2625c3d107aa5692622c80d056209ec40488c3101a18341588622986b0b946c44c2b87a20f5431e95a491e718cc4794ba7806630f2459c06118c120364598c2b186a17a4647827d1012230cafd8c4b174e113422c8c2b116630d42f4880d1a9a389470386310c9e235c408827d05560af4ac18c44974f30ac4598c350bd220346a68ba7191e09f4644880b1036567431986311b1e528c7034c8f986a0aec4594c89986a182c61588b318ff17a46284ba7974e20346a68e25185622cc61a85e9057630f613e8809118657ea5d3cc4b101a35343c182350ee208941ea83cf0896121c0958687187a322464a8c8f1ab211ac5e882ff174d30f640695ab0f061dc46258687046a0894095844b185622cc61a85e9101a35341e883d52bee0af4089827d101e1f4cad180d3187a02a4aee4c3d985622cc61a85e9101a353463f8d8f187a365403082bd022a4d6a654c087275e188a633c7ef11325532625cc2b116630d42f4880d1a9a312c6ea860b18ce30fcac182ab18a1319e61a880d1a9a375430588b30bd20af4628cd7f04f9312e61588b3186a17a499b88b3186a17a4ac9427f857a09fa615c8b3006600e40208c350bd220346158c4b10d2204413d82ab2b06349c22c8c3e9897203461a88b30066561c01c8041000235346258dd51906114c6ed8c611bc1312e4068c35116600ccac380390002353422c844b191232546308c8e9857203461a88b30bd230acac182ab195209ea615c8b3006600e40208c35101a353461f8c2b188a319c2268c51105e312a693d5ab185532a640488c3186a22cc15d880d0066561c2f4862298c311ac2034c35916620346309583055632a475485ef186a32be99f827a995332bc4598041007237d422c8ca8995f20346309583055622cc13c880f195e21746548da308b234f2657d6051b3e02bc4598039101e1f4c06981171cc131864068d4d195e31847548d1b88b2)))) (q (q (ReplayFast.packedGroup 6 0x161c2c5858d0a262fa2376c11508d61bb2560c0650c1e101a200c4e10b0e162c20081890e9b1bec29744e189c21d346fc4a018b16162425593bb003e17349c0474d87d63acc200858b0b121d3467c8159098a134426b81551cf63a3474d93791ba636dc22b8417083a3ab41368449195a39947118c651c8e0f9403080b108d61ecc485c86f19011d367598237044e361473d84bd096e3a6c7468457082e10746568e65024e388c63281150dda11ac2248e468ddb162c2c4858d14a6125c52a44e189c23aca271c06d270110062008df91c86242a270c4d909822b0467c4401880239ec6e88497080239ec2708eb3140219243a68e470f021dbc2c4858d096e3a3420b8e231cca19fc2358bf28803361467c874d1c8e162c2c484ab2776007c2e693811c46100475484e11d6628043a68e47190232b422b930c880316242c584ab003e4eec2e693811c4613847598d8519f20fac9bc8db7026a1a3c1368a010bd61d34723863107ce37443dc886f0ffe135c2008e9b08ae32b405880370f65138670f86a9140219243a68e4707ce374461387810ede161c2be858d1c4a3a3420e8c651d3a33e409b80310df6105c732867f1c46138c270846b00c23abc43a886d0f8a218c0428407020a046408685b92a3e004437680b511d61fb2757ce251d1a39943a68e47082e388c2358a010c6210c46408533195a115c74d4e9d8356242a712c90b1ba208cc113850309be388c20c8d41867206ca500ca01195a3ab46a08e7b1b0a365467c8eb308b64c326a0ca01195a3ab422d8e9b1d5a280465684bb08b237e2500cead1402350474d8e251bf2365425d8e7a9c4b350474d80cf0e9a391c4858237044e16242c68e651b2a39ec29984bf19f212cc74681a9082e31940938e231c1b04542358a549a83350474e87491c1a242a500cead1d66280474d8e251b0a39ec22a94489c4b3acc67c8dd389b2350622a8df894033acc50092fa955b033c22f4a01a6a23aca3a6c58b0b121d3473d858d1402111c01184aa94031d3473d85d327751d363a68cad08a21134556474d9216280467c8165140233e47128ead1a821d3474d8eaf1ba2162496d833b1ba54b6e39481df092e2c22757ca0119f238943a68d410eee1dbc19d87569b4317b496d474d9216280467c8e251a8236841008eaf0e9a3acc2249449898237e2757c5870b1215ea6d0ce0d0eee1dbc1a087529a834fac6d0890b140233e47128ead0c6635042f780391d5e5124a51871d08924b6c6fc54a3a89238362c385891c1951266e98ead019e1ddc3b78227045e3a6c3ab820b0e52077c56f4eaf9216280467c81651c4a3ab42f793eb1b4218cc75794418faa235c32753eb8b12163499dc0cb0c8e111a757c039140233e4ad18eaf1bf24cec63281151cc94cee4858dd103523a3426f84191c453abe2c385890976130474d8eb30e9a15ea712c44b089e2ab66fc84bb1d3528062618df9089212fc74d49fb803a039a485c90b1d1a374411b82270b122ab473d8a01195a3abc7238e251c46106c732812718ca045424b89fa9d5f37445568e7b1d5e1e043b78589089e19fc24b8ab89c4b37445568e7b1c4a3aa62358e649c4b16242c68497154d28065568e7b0b0e16247578a010e3a15ec22b81ff1bf2130c67c4aad9d5e361467c8e25195a115c5564e258b124eec2e9858d0b1612ac01184471c8e0f9c2e6801f2702388c6c28cf90d323acc2568db704da04c42c38eaf14021c742bd81d512163a3401b80b102b61f6c3d5806109b23aa4632490b9216387c6e884970b0e16242828ab69217140c3b7877d26761bfc67c890b1583361473d4a0194023abc3c0876f0b1a2b0467c8e650cfe38946fc84491c8e2aac2c3846b1c462af46e88505082e3a32560ca011ba216246c28e7b1582125c55d4ac19b0a39ec48586bd1581242e2c3858b0b1214bc4858e8c95831ddc3b783310ea528067578ac108aa28046fc87491b0a3acc2608e7a95832b0467c533b9d6613447464ac19d5e1154556ce251bf128067578e6508b608dc2c382270b1a2ab4560848b02562802757d33b1d36161c2c48eaf14f6089c11793eb067208229f5c33326774cec67c8eb31d364d466c284bd1cf54cee759930d89ae3a6a75bc58b0b123562757ce9b0eee1dbc75b930d1d5e1d52986c74b06623acc97dc4d719f13ade3bb876f0eae0ccc3a84a7b94f63adc55b856115753ade2aa855b15813abe2c3858b0d7a1ae49dd852f1cf612cc7464ea9883a37e2751c03b2b2138360b2857a9bc3162c2c68e0d17d637842458a5c9c87390c74ece2519f1390e0d58d851c863a3274bc6610d0139862c585890aa230226e8cdd51ba139263c0876f0d01390e25a8e7a9c4b13642618eb31c3f365473d4def810a03443e787c09bc308dc1138dee9ba3161c2c58b871ba239942c6858b17d608dc113848b1bc204ac52e4e0d8b0e162c6054def8142049a6f0ce651bc23a6c22d845708a23ab46fc8e470bda162c2c68beb091611ac52e8e230142503c6328d7900be24126f0c5510b1616246024dd58f021dbc3434dd18f021dbc343858b15653726ab0808c9b6712d46c28c9c9b4f051425848c7917e231a6d1d591119136162c585891b1d351e6a380411b0a31e26a3cd471959366e2608c9c9b2b1a649dd4d479a8e179c6c2959518f1351e6c28d469b1f) (q (ReplayFast.packedGroup 6 0x309e2c585891d650cae6c28e4d1cfe37fc6358e91083239ac7148c2709be3782092c49d1b0a3abc632832b1cfe351409284b71d21049672680b11b0a39fc06784011afa049420e8460824b033c11b858b044e16246358125057e044c50f8497144135f615582c718d6044c6be960e865727e424e845518ca0caca20c3351a310cae2008777045e536419d832b0736364ca2094d49b2702a46fc8d92a9e304f418654d99b0a130469754d5880217946c280cf046e089c26084cd1c72315c73983f50352106c0958e5710ae4f4470a87ad1ad6528e2358ac09b2702c40578d9298cb27e424e8eaf29461004a6c94d518ca394aa6ad4d529b3115468c83411c09535605884010bce319473783f5022e535a632c5e71ba23192a51cd4506823aeaa20c5e702265362757c49d0f021dbc32486811d5e3614a208d2f06823a12a20c58b0b122e2424b8b909d5f1e043b786490d0227e424e8d851d5e38e471ac0cf046e162c11385891c6a04ac08b8eb29d5f1aa420085e30c625104058876f0c9236143bb85870b12035c0ea857b0ea60cec757530d8b0e162442f885b0faa4c32a24c5e31cde387c9ffd33d08d623344308c809d5f10042f187810ede34ac33f933d1d5e38c446688d510c2217464083f508d6346420c8d1ea6a3161c2c4880f10161f4c986c81b01ae194c97dc1d50e3a15ea96dc60d00be0adc1494eb394c6125c52e4eaf8162178c99e94ad268d38c62f185870b16313c62b8c55016218c499e88cd11aa21843e98c81086e325424584971815309e6c28e7f0b16163420c841d1c523a44613846b09be2a926bec58b0b1a018402f8e29281e35f26fcc63d05bd31962c385890e9215ec0ea80d701623192556c60d0c16295e684940f1a3d1276671849d19ce11ac67380cf0f0208dc3b782270b1a4ffa204c8cd119e1eb446184090a16187a24ecce313f2100466e8a57155a336424e845519fd12762c6858b281e330420c8c3300be0adc0178a0119d209a405883e71d52178c3188e310f5612744014aad99ba100401d85e707ea2164461858d0b16503c6608ea9056a188a52bccdd044e08bc0678a57040a2ab466c84011d5e30cc20d8df906663412757c03b0bce16342c58cdd281e330475482b714a9295e66e8a5719b22ab620c8c33019e1e0411b876f044e162422a8ce7024e19fc08a8a6294af100452b80b10bce00ec1fa885710c210dc3188aad19fd37e601d84010bce33b41fa885911863aa46634aad99da161c2c4857b0e9213346824a578b1a162c66e940f198202c475485870b12106c619802f155a336452b85e707ea341442b88610af610dc3a48df894af179415b802f14ab344c1fa49f993f229546798ce31a0a295c2698cd89d53162c2c6860d0c163304746d40f19b9295e682840114ae38362648cec94af295c6748533155937e63188cfe955b339c0678237044e16242c68417083a337461981271c19295e1f580b107ce162c2c4937919924eec255826d0b9a04c400f841d270230cc66e8ce7005e11ac03087af10c6320a52ac9f9019e08dc2c382270b1216346fc8aad1b0a3a347548417083a049c7578e571c2a315c235811514ae154452a4eaf93f237e45568e8d1d5212f473780cf046e089c20b841d1c5e049c3768c6e9d53361475484b309923a12756cc5708323852754ce95097a39ca74ec1ab0a5d3a6e0d593c29d1b361471c84bd1ca539ee2c5858d0c1a182c6b1940f1c1539963f281969c8f53c42394e438b161634306860b1c4b356ca078dd89c47162c2c68d71281e386270fc58b0b1a3604a078e2e9b4f162c2c48da69bf327e47538d851cee39040678237044e37e46f98e5f096e3a2420e8417024e387a6fcc0cf07e6117a6e9c58b0b1a18343058db79aea503c70e49f99b6e27e45564dd18faa535267cc63d0cc927e66ca80cf0b0e162c2c6846319f237e46e88e891cee397c4fc8dd30832387426f846b17d1374e72f80cf046e161c2c582270b12049c62f811514c2125c52d49f99cbe3a240678401046e162c113858d0a2614142888dd31c3a503c20c8d75024e317c15b8115143e27e41bc8a5e9ba7162c2c683fb08d610940d38aa49ba336542008dd31ce6395c2c88e570162033c11b858b044e1634711846b1c2a503c20c8d6b024e315c02f82b7005e04540438dd10f8215643e780d09c47161c113822f0b1216345f885590aae2be45fe874b0415374e2c385890b1a14cc2598e5b1ba6045462d84191c3211ac5f8855d17ee19845f94dd39cb602c406782370b0e089c2c4858d1ba2049c20c83411c3234d4235803917e210cc2af88750faa03426e8c5870b12374c6e84df99c7238f42598e4099f3033c6ca8237044e10740938df91c72390471a8c4f19f204542c3858b092e154452d4df9819e08dc113841d024e105c6ca8df91cee397c70fcc5f0dda38726fcc0cf046e089c20e8127082e36542c3858d19f214cc72b8c571c2a0454235855114ad33e60678227045e162467c833f04162b5a67cc5870b1233e26e9c55f14c137462c38227045e16245068a61041615743a58a669b6f36540678227045e33cc671820719d214cc2c3858915ae33e62af8b8e850317a41404cad9186187a632c3411a49138647588b88803138419c8400984f137c2358c268803100474684e11b2a39ec25c8cf8984f) (ReplayFast.packedGroup 6 0x30ee305860d1b2a228c25c84b30012374c22b8d42984f36b4a078d52900b105c40248a38b1616346b5940f1c2920163058d951c2a18342dc8781046e1dbc11384c3097e390c6e9845708aa384464681270cfe309a2dcc58b0b1a3124a078c3a8b6f16b413e8809118618a2195c4530b6e351c671812508021e0411b858b0b1a387c2f2832b0c7a02fc16e84590b72503c17b45b99a3e33046ec432b8802387c2f281250b161634195940f1a3e382c6d68d9104ce0f9c347863518ca2012195c401024a387c2dc85e50b7e34246b18d5f1aa6353c13383e7270218d42e68da71ad60cac1bf83311aad200615e934e8b7317942c5858d1002503c0358d1f1c1636b46c88c4904ce0f9c3478635057a16e2400c5e51a12358c6af8d531a9e099c1f3806d0d1e18d46ac8c3b0b732004408934e8b6f351c67185bf024a002420086050b7216dc306860b155a387c6a184531cf6228c6af8d532702016400e806d1ab230ec019934f100e203c3e18087020a361c6a780b70f5604f46c28d6a9b0f012c3bb822f0c7a0b7c3ad81fd0735228e20087770b1608bc2c6940f114618f405f82df06620e6a451c60b1b5a114c73d85b50b66364405b83311b8e0dfc16895af261e201c4514d438b1616346a14d7d858a4ef26bdd2f90f79356615882bd1875351e19285be955b162c2c68aac9a1b02fc16e4cff8df63a6a676c55d17ed338e19c85be99bb332420085e9191133466a38c8699930aec20045bf824a00242008c751d5232f42f485bf19fe116466c8cc180820fd442c8c65918631562f482bb0c4516fe2008125197a17a40048c751982319468285bf19c611342288cd919e60104af445bf824a32f41338c65080217a46608ea91a0a31541f385be998b16242c680c1088d3306318863319c64fac6624c6598ca19240928cbd001231d420087810ede161c2c4858d195a336422b8cf3089a338c299867f19ce2fcc60a846b0b22337420b8cec995b17a402083f510be204499b4125866e0492479d4db0c45049619a8d05066a315420085e51d5223cc09287810ede114422d8ce319fe19fc67383e70c6233042dfc8050b7e32b2660c58b0b1a09a44e68cc108d63a322dfc5bf10361abc3254c558b161624346868f19d235646644aeb9182187a4fcc60b268123ce004833518e912760d493c2865b09ac2f18d7a824b0cd4679812519fe0cdc68287230eee1dbc3a887810ede1a045cf412580120cd463a8125066e0c8c6828cc519e61ddc1178cc9073e0cb41978cd0865b1ddc3b78587044e08bc2c483a10e4e0dfc104875515d50cae09e8693106904962fd8777045e18f405f82df024a0e6c196832a824b18f405f82df0f021dbc1dc8124865702fca8a863d0eee1dbc3aa941f0cc904963438664801310042c4858d00124fac092832b089e18ec2258447015223cc62a849d1a1a36746c6833b29ce27e46c34c55819e1e0411b876f0b0e089c1178589007634646f98de502561a1c19d811714c629a41058555142112762c4858d0c76111c054844b089e100424e8d2b1cbe379419d94e71b9a27e642f87d513f11276225844f0802315424e94e6997f122c5c24c55819e089c1178d191be60cec6e1820b03be045c0678237044e04ac50249f983be035a479ccc519ce33642f3803b07ea127642f87d5022e568a195c00908020cac4fc88f327d633142f1844919b200ec24e48f393f23154676800927d633141958cf3197e341426988f319b2235420e87d319ce4e146194cbf93f231546768cf3019e1e0411b876f044e36546748cbf19b2107433f8ce71866049c613c115184d32fe6ca84bb19d131564fc800918aa341465f84c919e532fe6828449099a336262ac00913f231546ca8ce9089212d466c4c5593f23154632cd9519d131564fc84b319e527e619581250012100419a89f91b0a4f0420093eb1a1a27e469d8c651a3218cc2f18d2b0c9e23543e9938518a931966c284bb1a5d27e69f58d0d0c66178c2248d190076068a24ec3f50c6602bc01d930c893318cc2f181a387ea068c42d440985ca16c2195c12519fe0cd46a24125807210042f480090b121634140880f0fa62174092863b0896111c1fa80a9197e3792092c4010502202c40d85e900124fac0928cc51a4e33fa092d3eb0f021dbc34084010502202c40d880f0fa600e42f481250656369424c95a28657161c2c4864f0ca22e5c5c886330aa63672092c7810ede1a042008d8508920a04407885d007217a40924009880227e424e800900720cac140880f0fa6102472680b101a6126608b8e6a881310042f480390502202446182bb081239ec31144098c6202c49a8432b88aa00e420085e91b0a0a04407885d1baa04961fa832b1bd100264fc849d024a00ec004845528810cae0678237044e37940958c64801300bc01d84010f021dbc340832b001237fc20e8c6a8013361401d802f08021e043b786810656102424c800898ab107461b4499805e033c11b8227083a04ac6328c54881337a420e8c56865700bc01d8d85019e0cac2048e391bd2315c20c8e15105e395a204c0cf046e089c00484090256319472d40098bc600ec0048003000e377c72186310c9e23344308803093210da204ce35044e08dc067812b0bc600bc00085870b1618c46328c550832193c708860b09be10246054c65822e))) (q (ReplayFast.packedGroup 6 0x11da6d8cdb11b8f046c08b8ecc9b633cfc0898fe69b5b134c26c90a29b4f18341494da58b1a03dc11c4d9b848e064a49cc5550b3124de49b89390bbd27c6120824b048e27c26a9c50b1aa536462bf858318192afe24b855921292ad655a8abf156a142460646738ce6177a6c3c567087653b42d4821f0446152c3ba93149b031a6c3614d7f817e0b7a6bac76d0eea1d426b3c7950dfd358e2c494ee9abf09840954d5b897213442678e051b2a37a26abc241292935566cd8c869aa71e3ca9a4d4f8d1e0c2a6a1c78f049252ecaa64c7d88d6100a5fcc46b09be2faa451c137026a36c240ac42f19c51d363c794328b7316e46b8842f001216fc63e8d851ad633fc6c084c1097a20546ad45b98656140c1fd841f0e9a31f42dc881588ae35d22dcc74d18fa16e46b1832b0b0e163422c8e491ace16442358bf88b730cac1fd85030b7231f43a6c42f001116e6226841e885f16e4195955f085e36543a684cf09861744739474d885e36542dc8de9097237b42e8c5870b161bec0d8852e885f174401e85b9065616dc2c585890b1a1d346ad8e05098a37a41f8937909564eec6d581310046173434585d3088e377c2178c431afa0d1415d88148e9b174401e85e90b72054c19585b70b0e162c2c4858d09b2133c9ed8d811d2a0fc49bc84ab277636f40988023003e173434585d3088e394c3a6830b068a0a9c15593a90dc214bc21780a518dd10be2f4826707ca01849a588070f5a1eac401842f19051d36ac888328ba316e42e8874d11463464695c4d91a95228e0a985870b16162469584d9099e4f6c6c08e9509564eec16088a29a57161c2c585891ab638146f482c109a212ac9dd8ded1147007c2e68d528e9b17446ca83371a5d17462dc832b0986131468c8d5b1c0a557c2ff8d4e8b730cac2dc841d1146115422b84490e9a17446a184d1097234ac6ca8e531972512475d4d438bd238f46508e5b27fe3a42695c5e9193a38e472b93ff1cfd1d3619b87810b721dbc20e88a308aa19fc224845706560f942db877d0b1a1bfc3a685e509a238f46508e5b1d2211ac3188c8117fe1aac4e6949a8e9b3604376c2c3273d17469e38d351a5e13446ca8d4a8b73054c1958237044e16342dc874d08ae112476b86ed1b2a115472481271aaa350c63c8d250ba234aa6aacc37189e31bc63582670bd2333445346ed82a63b5c22487810ede1bb461784550cfe38c463546ed82a63b5c2248237044e350c63c8d251a5e049c3768d2a9a8701841f285e9057a350cad987bf10124d2a6a1c2bd0bd2099c2db8189031e055413e880710121eac46186250dc24f0c71e80b119411d364518d431aaa355c25f8d2f18ae17a415e803300c2357c3a64d579146355469d8c5f0bd20af40198d571abf1f1446595fa9aaf317c030874d8e9a02226aacd551d4e131473b4d5589ae12fc7424d438b1616242c68d9509564eec01185d3088e355426b8d4b18de394c6a18e6e9aab34ec62f8e5f1c82350e15e846b269e320c684c867101d228e4518d9518ca3a9c2688e8898cb135c2658e949147228c613c4cb097e39ca451ce7709723a222dcc337065616e445184c509a2319473b8d75184e3a22632c1530eee1dbc2c38227045e162422b8455065e295e10287530af5228e3c082370ede089c2c68c6f1d4e115c22484551972049c729867f1cde174608a8d548b73135c26584bf1b023a546138e8486570cac2dc8a57024a357c2e88e23066e387c26288a3184f4eec2e68d5694af0cac2dc8a57066e387a52bca0111460cac2dc84c5024916e62c5858d14ad0cae19585b90066309a61dc58b0b1a38923a6c1890e99174626884b91a110cae2e8832b18760cdc68f4c3b8b6e17a415d8aad9afe09ea402c03d155917462c6858b281e10646ad841b1c46174426785be8ba30cac0a98ce286570cac2e7858b0b1a387c40285d1281e106c20c8e23099a356a402c58b0b121a3434788a326f220122e8cd871a3e099c6af806b1c3e179419585d10b9e17342e585b71b4a30ec00485bf1a8601146d38cc51146382c1f488030c6a364405f802b0262050c63288049877361c61d8d1e9b4b230440385e5057609f40208dd90bca16dc20e8e230dd218926c3cd5f065617046a7c2c31983011c1434c65a7d6382c1f380bf09c704bc1368803061a18ac677432b89c6357c16294570656319468f83371c3e1344711841d09b23762632c32b187700f4613c5b7155b17a415d8c50865716dc3c08237001204946a18d1f0bd24c6419593eb18aa38a470588c510364cf2402c58b0b1a309a3a6c5870b161d322dbc60b0c1a161c2c58c3b1c463194721841d0b72201409285bf155a06ac15e80330a5e1b842db48058c1618344028e1f0c0a30ec7118c651c86105c6af83eb0b5a16d43c082370b1616240188d4f155a4d2c403812f19821314451937909564eec6d681310046007c2e9830d05520df416f93189aaf0b042c3858b0b1212ac00f8d53854e0d641ad852e9a9f3194721860b0c1a30ec71184171abe351e160939e900b182c6328e430c1a30ec711841d10093196305860d18ca13642618d099c3e36544514cc1868a0d346d6813506153196305860d1876388c2df8d8519fe228c2608e1e9893206c3254c3b8c1618346248e1f1b2a30ec45184b51c853126305860d096e13444518d850b7d) (q (ReplayFast.packedGroup 6 0x2b6c99a94d92a59454e2ff90eb22a64cd63608b9ea2a71dd43b6871d07523c34a6d8ada8cab1dd43b687530caa4cd48a940d98d921bba06ac0d90006035299acb9f0e4a44aa8acc3250409454e32a90eaa1b700d486d512d89162e0286dc08726ea236a32ac7750eda1d4c19a86010eea1db432a8b79225a2e7c78683a921b544de0e2839aa25b485c89691dc8cab1dd43b683df043e44dc77e8654a26f485c30091dd066a44b626c905c90e705dc43985ff225143b607a82f090e705dc89492d9066a42a426c8872a16b0bfc5a94f7b963a2cac1d28b1a9de703d46bdc25302591b9601a805f25b635ec043463f84a608120bbc1770c7e0a141fb86e50c06534c15585c30bc2437c85a8ef3058a028c8588a3b105a045c17182e51ef6343486250b59d52216442d88c31036581c6b1c5b32b3920b6306882c8dcb0a143ba876d0dca17f43a9912d173e1abc638c36f17391b9614294d521d918fe0bb8c710c7e1b9459382b507ee170c2f0876d0c061b045cf949b1e1a1ca485990bd2976114485a937911aa21741fa803f0672401a416c6231182232497c885d26260fd2372c5c1164e0ad415f90b11de644dca249457218a0b8c319959d119a2354987885d261620b4871844d270e437a31fc5c30bc21dd43b686010bfe0cd43a986e5164e3c345cf82b522b21c948a6902d007e0fd4191885b0c7e206c9bc91528dcb0cd42ff8601164e0ad415f86e5203e44d426c913c8dcb1dd43b685ff0ea62e7c30085c10f02199c8ac8b6b07921c146b184670a9e541c48394570cf60bbc5c0858506aa0d641ad8b7915264f445ce82470f1a04ac471826110a21b9499a8b96aa0f04a476194ef822e28ea6b1d15916d60cd42ff86010b8e17043c187750f021db4067804d29de01ac4839457069e0d541ac82ef16f22a4c9e8824701ba038c09188e300562b6c6b1885117221fdc2ad8d56a9df3c9c76d84d91e2931c6a7790ed164e0ad415f8c71218153bea8394eeaa3f4eac23055078eea1db42ff8753066a18045938f0d056a45648b7914b09b240aaa81c68f026a0c328acc5c322b153be19a85ff0c02477c90c84d920bd536e0e294d9864e0e6aa6ac60329a71b04a68c7750eda3c345cf8367064e2de41cd83a9038a2b6aa5cc03b14a9526e3b68f0d064e526aa3fc60d0c4551262e185c128913a8e75188d4a1b72b6c0e28efd86460e6a638c5c30b823bf4035945718e20baca4d90db28fe43528acc323293544de8768f7b164e0afc779945705c60bac86286331d1a4bf4ace4e67826a353a24cc30116f105de0bb8973226e52e48ac8e670b861db45cf8f0d0e4a126488885fd29771184193863ea9730b1416081291dea3e040898a3aa26f399c15585e112e644dc8ac8b9f0e4a1ca424c90b72216183422891030c6258028adc8b711d21baa24cc6010bfe0b1c91f915b1e8e3aa43068498a2b30aac2f09159221e183430082c7247a3d14689cd131d5144de16282c1221e3bd45cf87250e52444488585fd08a243cc8818ea90c62216c40d959c9ccf178487291ff0c020b0416391d7226e3c6c30688db0933534c687417782ee1264733463f8eea205c1cc839b05ba074433d863ea8930bac152801d05b912662e187750eda2c9c15f84992972526ca2487530bfa17fc23090d7275651fc86554b98eea1e043b6834d120e0c8c77a549b8eea0e641cd82eb292b031c16e54498eda2c9c24c8f0d9e1a1956a0a8654a2eb281451783a7147d3c365cf8b6b074a2de224cc2bf0b823c6ca2b82eb093105de4b981771ccf25cc7334f0587be087c1cd4e67964e0ad48ac90b7226e17fc5cf872522b525ce3ba876d12e505de2e185c102ee0a9433e945700de01dc733848282ef17043ba87810eda0bac177817707320e74a93834d18e2087c05e8907002604b40734177964e0afc0bb804d00863bd20bbc2eb164e0afc0bb84990cab2b6ca968b9e893343948ff91750c020cd48eb9055007e12620bbcf0505d60bbc2e387830f02038c06f94490caa05da782c5c50b820d34638801f063d05de0bb8f0d1e0905de3c1878100d6029c01581ad02ee54c40e081509e1b3c34a3fc37f16d551263ba87810eda3c6c03580a706b2241a242d371090932be2f78caea88b143cae254418eea5492a19c275297139ee36a8e7aa7ff17bc99e53f1807230f29e3c03b07e934c63c48d30996b00bc65a4d0f8bc6343a457c48b115d4f0e121954ea7831e2ca81490d8a162432483d583120d3ace75989149273090c49c4ab5a7e22ad26a1c50b1a854eee01c827c9a430f446904e618aba39829d4c5ed26394de62f1933c9abb0f346ae48fb8afe23ea990c78f26414d4636a9578a69f15b4a22534b8ade51fa473c25f11cd20b6135882c914f099c45352f181ee4dda6bcc58925e116e62dc8d78a66f46341729156a61b087c115812aa29f182c306914e9e7f188c305860d229e10641fa91409d670bf44ac4eaf92fa0bec4ac4ea98bce236a746c0af0c660b3a73dc5db0bb24bd4015841309fd393612994d09c8710fc07d84829c6b1b74a834d318a2234c21a4c6c9069138c62b594909c4b02fc05d93188dcb212442588b711b21b94397459b8b3621ec23a4e1f8d06384622c81289c17095c2d24de18ef61dd435393ec9bab08a411082068c7f18fc2234dd380e208e26e6c0ef0cd2) (ReplayFast.packedGroup 6 0x3d408f87752a75557e1878d2caa7717e4094812d084e087c129850315b6198c22d8453173e152c1d4953d26c13d0e7a182bf05763bd2a88c16f06911ebe04387bf0f5d54262a5854503964ec27a1d10d05723d0aa74d5cb2aa550be3c9942f10a953463c78d6489d31b1c2744d6584923592177c277023e0bbc1b78a3b16f2092c33d8b8101da17ec164836d052a2d845ce86c916f21e4433d8b810b0a0f1c17587750cce2a4ca6c816f2a7620ec41c83a1043a22e40da838529a1534e2b4854a85df09dc08f85fb05920bbc175877516f204b410f82532a762b6c1d083a329a30e745b54d65aa86145c6b2427784ee25ca9d7ca3b216b42d45bc4973964e2de417d8b5284ef170c2e0867d023e17e42fd82c90846103ca684199a75e57ea0bbc0e125e5047e2e48199023e0db4549411f8b9206641b785c9023e06640519153172e09240bb827705920a245ce94d306ae2d84aa1953b10760e84458897311f615745cf54d38b9231840cc4dc980663722a68c35705514d660dc94e9032532be0a582388faf4ca40cb41f983a207242574191806620040309358823f06640bb81f9055628ec0c8811f022e32bc3eb4f918a2e1e3c79fc19726521baa3ebc5c30bc22d4c33d8b81091632245cb83f708c2119c2b38fd1088e4c2c0658f9a823f53442e185c10cfa0b8c5c080a51526091415582c500f617843339511023e00e49dd880f101221744618f3e823f03b408f8f910fae183443b862308ea230497c8cde8323066451d819129a319ec5a98caf85fe31861b38b78832305dc13b819905920a242e185e10b8219f4171829529a20aac1eb837306ea0642427cc61100d06465498a3b16c22e7418182452a8605bc413883b10121fac13e8033007a06420fcc19906ce06640bb950916f228ec17f81f92abd1f663188cae83f328ec5a9867b170203b4125807b019e0aac13b85e10eda0fdc644860326160b14a83810b277e2e5c3c9848b023e45f43ec82ed109e07e4a6983d8aabf28ec17f8b530cf62e043b68a3b05fe2d4c15585e107ee322491e848b172e4efc08582c52a0d54462f083f7191248eaa84c19902ee09dca68c3f716f2180ca9d86c106665342985c6330c9e233446b930f10224c2c13e4cdf8c1e337a77fc22109fd07a61d0839a833306640f48eff04be52eaa24c827101209f2990c24126030ea44714eff82ee2c9c15c81e903322de417d8b5301ea357c5cb8793025202840958a9304a61fe6a578ada8de300e41a395a28d7700e406a8347ab2e09f2109c1bb0ff25442108c503084d07c6019805f26b507a60cc85c30b8207a40f882110bba19f2108c76d04be03dc8a985a926fa114420d848283e307a40bb8b27055a0aec5cb836906d60d545498b9d26422d820f5d479173d07a60f5819928f206645bc81eb019e2e7c0f88adb04820ea447188510fee09843b6942d22a61a242a781b103d2055c54941f181c606620f5c177164e0aec067819903d62de45cb82fb049e1e4c5a98211074207c41ec8adb10a21fdc2af8d5707722daa108c7750eda1d4c3ab86a90d76153c5ce85110de223ea0f5c177164e0ae4156819904ee2de45cb955f03d507c62e081f083d70bec5a98793049e2e7c06785c70eea038c56d83a90ac20f64426885110721fdc6ab93c316d6085c0da839b073a03841849449068e3bfc5b081232a1107a60f4821103d507c607a825301b607c41db930128ed06660bb8a3b183e19ec5c080ed0b0a2c9c15682bb1822199cada8adb047e0da41b5835515262e745b0957926424e445cb41958332084c0ca55bd842e0792adacc110eda56ce1de9414ab57153c23253018eea1e043b6877b2a724c0260fcb2714760bf45a94c11964e126624c8a3a9587503c9b882f0871b307c561850d1821080e065846083f31e0c3c0838d008607e4034867b0b8e170c3ba82f1017e1d6cad5802b0406111ca988548ab63032c22355af8f2250a2a5dc5c30b824e3ca5d812aa853091ca1455ab8216080c22e43b39afe0ecc3ad55a59506144c59f550baa162b0c2898c1eab2b01dc1524ef19de20ad477d553980e654e2a83c0f92a0d4b6e15f860d25b6204e4098622aa4b1e44123952497a32f442458bdc977705c40b78bba91e71834479550b8a2a144455e47c78d9234c21c6c22b071a0bc23d9c7c70f655426a8482312a1554263c187810ef608e4a84835297b32f642ab8be2ab271ef404355918a2e1d32a6ac7750eda5352ac3d06f1b5a42aaabec1171f0955e61d883bf077a0d545b58b9f15b62d841e481b90e0a1e24ab9c6c902de4e2aab1d11f056a42eaab0c76d2aa9557e1998866aa9f3e040898ef4aa8b1e3c12485170b3927ee00989faaa770dbc1ab836d173a2d845498791048e0f6442688390cab550c14482c882ef05dc199865510cf0fdc301481d903a0a4a40cc81910ce4d72a9cc34f054d54b607a9458aa4b550cabe83d8a2a709842e185c126fe454a1c6c38d018e51daa4dc247293505e611881792a0f02fc17841f9844607e43ad82f0a9b7506c2ce54d985120a54aa254d58ae61d42a4dc517293552ee07b867ca93f2e5c9b0d40b26c22152a4dc793293e21529d7d3af010d4dd638393a6a66b170c2e0936522a7517433e48738046039a32ac32f02ef05dc43987750eda19542ff90eb22a62de41ef9415043e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c2ce88a910ee11d44568839131e264c9d2877b29b22a4c1b18b612c86148c5c454d987f62e7415582e30312536429784dd1032550c5b081852c7e1ed2b23c57528594ca69948d9aac8b028c9bf52eb8eda199c97583c1151255fc54b564391d605d43549534ac830a540c293332c7f1a941a9563d8eea1db41d083a90ea62a5a77ec32f1df958ee025816aa1db028c14a818521da0d4c18d96399afe04a2a32c259013e04b2983c0a304b24c1ca32563792fa25fc2ef563587e20fb427c552d932a265c2ef54f7930e262c2ef459b8eda1dec0bd85250dfe1a6427e41e98ce2166c608952d03d105d636681750eea1dec44a883929ed4c1e3c1877b0a464e8c983956b094a02f40258e7a83d319c42cd8c110eda07a41308a9316f2555412385030a4e146c2d4937f173a2e2403d879102e21b1c0cb87e50fd6224447784e72a6a125c3578b910ad22e7ab19c2490a2e57acae8d5d5115907a6338859b1822558c07a810913262a4c5cb8b79274a1e4c0f48b6102de5744ae9c5130492055ca0d93e883d31dd43388b970a262de40f480f528eb51d4ae941e9843e094c56d94090abe2dac9b0831b03d1350e28981711a8654d426294daac631c1c0de8538ac5f40a41569018ac5b0ae488f556384e609c48765415a82a558a2cdc5dd0b3555e697a84fea82b0aeca0a54f789ce53dc24a83090d4d539628a85111521505615691628b370da42cd4b23a59e0aec891459b8b362c8c293937c964719c42cd9391152619ec3338b9d14762e04122858501da55e233ec917122a177a2cdc671172e2c8c549876d0ef650542cd94e50cea19e408487750eda19f44ac895b0bbe1ae41df87528cfb19c45ce878f078219f22cdd41506d6166aaf3c55f2bcd166e1e08671172e2a4c2978b9d09ba1e3c33e867b0ce22e5c39682e30b362c7ab15c6c71a6150561b5867115262e5c3b68b9d0f1e2c9c51d8b9f01064f04a5783a1282a2b6a591c6710cea0424332943f0ce219ec5cb872d0ce219d408486650eda1decb16962f1646539635e86fe964719c45cb8675021219941e0867b0eea199c5ce8ab517021e3cb1594e51502285c6a188af092e10a4591856d2c6153965cb878f29c958c65408d43092a125c2a28b22ac5f19c433a81090cca19e43b6877b09ba58ac5ce86ff0e961ad41b083df0442088c27f83ed25de177c13982f0ac5719c45cb8675021219941e0867b05c658aab16d62d06d614bab16c671172e19d40848665078219ec17184dd0a422e74b15cb810f1e166ca72ca930cfb28eca728ada8b371e3c1e08667150219f450b8ac72bd603b42af88ad0b3620e440c95432c09587612e961cac2358445925629947a0bfc5aa55f5abea28e2b13c3a50e0a1abc39756258ada152ab11c0f3082958862fc8426ac3f028409455d9abb22c92b0ec5290b554dee9bd8ac684ef09dc595561b81860b72b0cd3611649585e5ab8b2b05f62df2b0ac17128515326a649574ac272ca45bd82fb16a958465a882fb16ed3c0615d82ad1e01580e1d48ad8a2af580c8ab560f85f62d42b05ca8105f62a12b02c3551631455e88682ad22ad5076a2b941cac070aec15a90b6ac030afc15982b9217d4f061248d310d5e1d849e055ff838e15bc2a545718ae251325a6cb7105fe2d32afecb572bf30bfc5be55f7950a0bfc54555f596ee57c617f8b50abdb570c37555eb8a2e1e3c2ce55e98a3616aaaf3d41b0b2d573632f868294575734af38a3105f628aaaf3ca172b9b573418082fd169557960c2835282130424341865f0211529e1de94a6abc3122c5a655dfa156577615d901cabb328e417e8b50abaf27d417e8a84a9ff2ca451e82fd16a94dee50282fd159509de51f82fd16ad042613b836902122a4a99ac17509cd2eeea839476823f069c0d58426821309dc08f933529fe1db413b939126f6146c9df83a1023e19ec1aa83b1177628ec5c08adb16d616140ab8108a9ff047c13b9335172e09dc1b3867b04ee0dac08f835529fd57560b787e911d6065c15f80d8a9ff28ec5b0872d173a2c9ca5dc0832a5d4cd61b38c1e8fcf01ec164472da25a28ea33ec249048a288a08fc277023e097c33e955708b652ea33ec76d04ee097c1ef83a1020a047c2fc85fb0c92170c2e083672a560dac1aa85dd066219f4151846901ee4cd4a5d807b08a6116c241841b08162eec5ce85150fce1244441885929fe2cfc5a295370d5e1cb2a7fd56305762f149265369a6d216623f3d08b254e135491b472d8f121f9c3f588d911de1cb43b086ea8b4f23642d348199032337aa3ec3cb0d9a53fcaa9427784ee51f460895d501422a4aaead47d12e6304407a811f0eda454c5bc947d12e6304407a827700f6574e5cb8793295e574656d943d84a650f2ae2c78b0aba1662adfc5670b4554ee10f8548a8fb09dc08f85f70eda1dec5bc80a3014a28ec54982ff16a651f428186ff0a2a2e72a3ec0a3147619ec5c080ed0b0a092c0528a9300f61db43bd947d172e4efc56d95bf2a762e72adfc3c706ae2d840b795af032e0e841d483a30fca2e7c5b588370f920d240da8309276951f633d8b810eda1dec3c9848b2b7e2e741b286ff0a422eeca3e55bfaa5e0d5c5b055b5a69a065aacbc56107524d82a9dc5270dfd454e6af845b28590bbe0b7947c84ef0bbc608915304ee2e5c1778b791822) (ReplayFast.packedGroup 6 0x6de11084fc82b32e645bd94e52b2d023e0db808f28e62e5a047c1bf1aca06dc0ac9473011d0eb670383ac811f0f0c099898f132625cc07185792aca070c0e0808f1a150e1e34d93b4851f15e44574159836e35940848159070e1ab43c787750eda25dc2ed86b9051e1c024bbc97702de574c4a2894327d91ab63c7953515b50e1e3c794d915a10566099810928ea1ab41c3815892f74db4143804702510e1e3ba876d0e020e84b14838727da2514a04897a8e03145c3c7885526c221442a788b10e021ae4457c6611ae91c069f693e91289056609981588d5b145c3c78b7912fe4fb435c8ad10eea1db40ab855f0e5a0a3e1d095d6836f35940df8133021222bc5cb89871316584433793ed16fe520c2c2868b16ee091c3c883c717362d444c289890cce2b641d483d9109a2144424883911d60d5c5af816f0d9254941a48d5d2afe22dc14781b70e0220d435694e50dd551d64b883571d5d3c361cc9495073522be6b281bf02663c34b249475290622bab26c1c5076e5552a3ac5170f1e0924a3a964b9a621b245ad9597159959266b28f0d02660d5c457c78f0492585c357855d1a6223ec3b088ab11b222bc39556298cd61dd418795ebaaaa0e64975c1cd05b93c3628b82490eea1db45bc8b9f2b2e4f046988adb07423c3436487d716c135960df952b1aca2a5454b8355150e1b2454a8a910f1e15fca728d310f66090c47492eb14e535960df8d652bd654ac5d055eb9aca0d545b1816f17322e743c595d3294e2b726b2c1bf1aca2e5c1aa952b0cde2dfc2c2876d04be0f7c5cd878916be1b2433394e50f6623a4abf83b116d153fe80e82ad205935963b681bf04be0f7c1d083551aca529ca95878f278251d6a7f8ade92ef25e44bb93ec9acb145c3c7824916c254ac1b383bd173e2c9c56d85612baa22b42cc4b4d846204aa4ccc9991336177a457c6490d0506fe099947508ea06fc43bd5f713e911d6b148b7a837f04cca3a95f5145604240df8a3b122e24549f68357145a05bc36484748a6f565c51f44758f1e09243ba876d2ba634c45028a3f07860e1e35c95d6837f04cca3a95f50a2e1e3c124857f14560aac0848667216a19bc5a680ed091622bcaf588ad11521fa441c88eb10ee11d4b208d65079a0bfc4be897f16b64fb40b786c92a5e590c1a480d929b2064c3e488b72b1604d405a83870a6e218c0df4d65849257ac45685170f1e25d44b88b4727da3594b218818a9b353645ad564182660d5c5154d099a12562ab1fcad12bb30bfc56555d78cc21d4aadec76d07625554ab0c21f07bd5556335877507360e7413a831705ba00949f654758eda56cc1b39474a9cb539454a8513173154d6a6c8b60a9ff2d94a6cc16f2ba551d609994ff26f657643c794e5048651942af93e902ae52bcae988ab042e05bc3f981e302260d545165465abae2a029f0c36d12e54c1e118812c8feb1dd43b687f4a1db149caaa4d43a83216624c8c2491a6126360ab95ec90f3140caaa48258c6e19923ebc1c5076e0c3c1cd472d847a166445688ab0fd21fcc339d5bd032515deabf8705074e147647b872e83d3227c45e415986ae25ca0aac6770ce504ce0f4813302aa59143388d430ce20dd45bc8b970f2605645c480f502e2574c56d825328e9056633880f506f20d945498b6102de056428e956082b30dd45bc837915262e5c3c995d315b6094ca8b41558ce207a415582e3026604141828825025e03d4084815902aa519454941558ce22e745c4857702e2141c33d8671170216144c78993274a1dd43b6866704921e3c1ab8b6102aa590cae98b9f115a2b6c35c85990786153c3aa4159826603d40848671131e264c9d281e902b24c1c54941598ce207a40998109131e264c9d286750ef605642bbd645172d055628a816f0d920f2c3d988ef11d21fac41b88b703260d240aa869082b32e743c780f5014643b45b0816f2ba635ec56d41338ce228ec39681e906de0564338876d02664f8454943ff862e0e6a099c671173a056433d8b8101da1614084898f13264e940f4876d0a2a09141ff8b8902e204cc1ab8b9f16c215dc1b383cb15b62de43c896430fda06ec2d1856717210ffe33882450a2a056433d8b8101da04244c78993274a07a415582e30eda199c3bd84dd2c822d840b783ff02364df434485a316f2095c2b995af08e72b6c1d48b9e87ff05bc364851508e61ecc5cf857715b6055c0c987e5106e21dc1ff47b38f121abc375447391de23a443e883707ff11d440c834a82b319c42948a930a4e19c45ce85030212263c4c993a503d21dd43b682450a362e240998b9f06ae2d841b38b790f22590c42686b907b20e842b98754826705c412281090ce2263c4c993a503d21e2435781332a6a046c3eb41338d5e1e243638171048a19ec3388b8101da16144c8898d0cce0d5c5b083cb2c86511443c87ed117204cc0ab815908ea11cc05a87030e0a0ffc3d94d4386f22a4a396c10903d20dbc3388a3b172e093433d872d170203b44c78993274a199c3bd8b9d0f1e14442ce88ad115221dc23a83fb29b2350c54983632a0a2d84b218b889a8719ec3388b810e5a28ec0768667173a1444126878f0b3a22a443b8475115a23ac3bd963f1a862e22b1fcb9d0f1e1cb415582e309ba59045b088191ac9536633d867117022e5c3968a3b01da199c5ce8511049a)) (q (ReplayFast.packedGroup 6 0x2f045c98abc9783145c2878c0a9727142c5594b8389d6108a5b7c14f0a012db6308841496c703dc2414b5f8c16343a5a7c24f0486092453b4b4da2ca0b948c94b47a31e0b948b04af197c62bc41d38bc0953f58d4abc4a8d84424c1a43dc87b28152a1e306915093332a7c11e8aee932f1e3461149958bda436a4bbc7830eea1e043b68976931702f405d82389313013c0734987818e08e24c2c5232a0925de9dc82a892b7008c0b5492d843e531a495c5172b2d23c61108b4c812f025caba48e38a2a1472457c66129a9225e28995e690fb15fc9ba893890f303dca8b48778aaa06ec970482187e255744f146ad8ac24da49e1466bab861bba2cdc789047a14540ab86af037d15de3819410871301343ad43858a5e10921a4c3b7062e44da13bc3ed07d64f342114185869220ec41b88b10fd623a447d819309ae1baa0bac35518210566094813388b2109a04fc129281e346a047c08f06de0614336866b011e04cc084809f06ee28ac13b82590cda19bc29680a1084a04b42cd9622813f04cc356809f0eda023c876836b2c21027e0478133013e582c1b58a8a813f1ab443b8249030a023c2bf866d0cde19ac09981090eda199c3bd815904ee144c35b86ff0a42027c5ae8879079a15dcb26838505f62dc45ad8b6701de1b340ba828b0fda2084aa982e7037a20ec41e838916ea225c3b384e70f1612546bc9616870b0f342bf8667163a2c7c58c8b1b0f2603bc36681750fda22e4426838510a915de289824910fa0bec2bb8b5b02ae0a2ca74487d963a2b1c3c995d290f3144c0848133030a19ac336827716962d1c3c981752ba621344568acb10aa502c12980e30742153c986820a90ef0d6c047427784ee58da356c08f02660dac51541eb90fa21420c2c08f06de023c099836b12e505661b5808e813f2dcc59082fb169d023e04f808f0eda4fd204fc185013e04ccb09836d011d027e0c28159011e04cc0f585030a2257d4b08809f2c3e109c2d5c4590d0507ae0478185026607ac1b6961083d70424099808f02b206140f5835906da04cc12786ad0d9234c42d5483f87464d82356cb4705f62c6213bc2770bbe3abc4b8427792ea0bec4ad41eb92fa19b4335897f0bbe0d642bf866704ee59340f58b7d0d720a3a0f5c6af03d509de3bd897d0cda19ac4bf85df06b22d6c3648b4b079a1e3c2bf866715a2090c9f4964b115a22a45be9643116e09dc5b98b670e0e2dd4250867d8a464e8a339c4a10d4d16aea3996168aef2b2c17d8ad0830b0da40474159811e04cc1b493e0811f0564549808f0266061443b8a8b2c1615dca468a728aef09842d58a9515160d5c54386c904c651e454b426384820ea447188f10f6506160ac8a93011e5234047939102b22a4c3378a8d0b0a2a5409981090cce29cc0c295710a9e0d541df95bd150e2a5c54486c90f121abc2bb418582b204cc1b3946482b304cc0ac8b55173a19bc5c180ef079a023c0c284752c260984ab885ab04c6523456e426396f6091c2c2815706ae2d8c28e816f1742064c2b487e5172606ec3e4418582b22e74a53808f02b22e7413185ab02662d543378b8301de16141e6810915ba08f40ab83552b7a2d8c3568b6c82b3023c0ac948d030907ae3c48b4b16ce2d6c1e687050d92456a0c2c1330eda520485a9647147505660c2808f02b251e40f54277877219ca0f5c1eb0cde04cc084851510f2055cb20892b0f2219f435c88af0a9e09dc1d083a30ce628bc17f8b4884ef08f413b83d88cfb19b43358133021219f441f82ff12e124ae11e8b4b16e22d6c1e680ef0b0a05bc0c987e5106e1f241a481b503720c246968b6690f358fc502483f8cda19ac09981090cfa4fb4380c2ff12e91a6e2b38548830b1dd40998159011e07ac335866f0cce0614b1f8ad115962b4c56f8a05078e1e4412382fb01de161428a86af04c22b1c41f8357159a05bc36486eb11de23a410e88372afe06d41a48acf06120e7a0c2c76d0eea04240998159011e07ac335869b04c221e4ab8854f107e061438083c506420e7c11591530d051c060ab866d0cd61c045be899916ca19cc0b78b6f1b3650ac9fe47018f1208f4380418582661a6c11e866d02121deca3a83572c2e50743c486af0a3a25fc9f6831306a6055ca22818516e51a6e11e8a2b06ae1a6c3c4851502ae1c06357851d037e2d6a34dd5fd147d19ce3358775062e57aa0f5c13316f242d456d8a3b0a2a07ac28ec157048e0ea42b188e304ef213442887e90fee19ca0acc08f287e023c13181590b5619b43379391074204cc084866706ce0d54ade833306620cbc15182772ae2153c34d8ad315be2b3456785850f121abc36487052afe147234dc23d0d362d5c5c28b6516de0f342c280ef02ae1ab60b793588d3708f43c486af02ae06fca7f960484ef4dec13b823d02ae1e2435794ff037e2c622d5c5030b5506fe0b786c92bd90566047813306ce307ca3c808f27220d9c5938adb02ae2e7c357833306620cbcaef408f826604246b2808f15262a4454a94e502b206fca398a96837f2a2c127878f0aba23ec45588d92c4e59345444159952224ac49693ed151629cc2af8159152e4d8435c8a730cc258f20acd5971515023e6b281bf026604240478b9d2c260564a418adc82b32dec0ac8ba1132a265c9f6866b173250245b683b9062e55549f98d0d2619) (q (ReplayFast.packedGroup 6 0x3a4e43288851d07046c2474e2d9d622bec44087ad1a92380c6a884191c5935462c285831aa135262208d03007e16142bf8eb10bce2ffeb2f83f4955702c421944419a92380c2208e511556220457dc5850afe1232555c5850b02218421884330c6202c475c8459196d11066a48e0308921102221c14500551106b3f8ea51a92380c02983eb0b0a160c2bf96810886110421d8aab13922fa497a8afb1d2612cc74184a117470fac1fb8ba295f7352470185850b0615fc758841d082e12346368e2d11021eb4ac54aab9d4a352470180532a7614a4a9d850302a61d942c2821504361d7c57d9491277e2aac3cf95ed17fd2bee5c9816b0282152498f87690eea19fc57d8563180154ee2d196751c1616943b48b932a755a067528d491c06014cb4196811d2659d47058b9309663a0ab40d6830b0a16042c196812d0b146c5f35681acfe5a0c2c085830a365a046025683acfe16042bf868318295a063d19326acff35242258e029b7759742474d499b763524b30c5850afe59826ddc5850b02160c2bf826f00a25a0465b8eb10bce59fc636848d1102220c3d68861111a21641fa8003000a4c0c2198e2d1ca20fb403680c1005605140a18e831b761a4c24f5681807616142bf8117091e220c42c94e71d6159fe2c2857f0236123c44188591d523ac2b3ec693061559ee3188436acf300bc04345258a4a0232a17c24f285d59de33895fcaceb09742d2567387861d62971d2e3055159c63d2941eacdf1b6427f5513871e544ab31c6712646598c179566d85e64c6407e82a6acd7007407c82a726451a76350869d0f0959a625e90f4accf130488a566589a6136480b566381f20b7ab30cbc52cbf59742465449a8920c0ab2ec88510b5596e34b86950f09596638185570e55595e0b08169281959561cd81510e321c4c25446d182ae14240c9934d09cd1b3e36886cf0bbd594e369965188164d24b27c231090d4cbe64a932f190159363d1868689d305c428784e8ac971e543a8564988165472b23c651295a035235ac6b51acd023636984fe81170234000808aaa4f0edca9356438f3e149c2d15641965e289417f8b32ac7f18ec22354858c2a1e120b1c4bb09a64b0a0aec16302ba0f54a06823903865212b1ed57b0056503403582f6ac6f155c24b92c09b3f17dc6cf8664ac530fbc1f585d50b8e199422e56278d3212a2a87d50f24b1588e2ba8e0aac2714a42d256118b82172c332560b8aae1abc9ef56058c72199240ac815080114ae12e852b2c031e7c34455fd8f3a1a1a24dc0610bc60afc0cc43e987d210d443a87b90022126c3ff55df87da577a577c3a516252b965728aeeabd70baca9a4aed8abe154457655e78abe154458355958bce4f1a486c5511219520e2fa9482a7fb07fc9fe50b5848a42d2a69c70d29a54eee2f793baa1db1e7c87643498e260d222b8c70d0ae14d4630c9594877705fc9a8429d87760a72723c5851c8d20d61368834abbf18442ef55d78f1e1662ae9c883119d570e023950483a715040e94a8f8a0a144c547549fa93e2de24f0c9d9092e278289cd1d9227235e487355bd833e08e2abcc7cf106155564819407099e12d484c5139a41244e415890e6aaa74eac22f553580d651c22a1c0c90a86074aa8bc4c51f91543e96184c3215550aea87942b2039543e26084d9202554162fd8286a9ff0efc9c454f18faa235c32846138c260a8a559c50515652ee60b78171177153a63da852ea9bf2c645928a812a5e2ca2a6cc16f112f090c0ab8896a9ab2e745498adb172e1e3ca5754c989d605425e5cbcb16ed35de05b8d76a5c34b845bc54c789a612ec7a54f01a22a405c26291268dcb0b943724ef1ac023c0477854958be244aaa49c34d0685520e2f685e7225152062f485ef0bea495aa3ac0f5283951c630982a4a8cb0ac40208d608dcb0adc3725437a86e3b7477284c11ddd50dea1b84d909863d2aa1bcf35098a3cb2a15c4c3223507c615781f0a823140429753fd80962e4a9f9d0f5201a131487f53e1892e055c84453cd857a4d6a9e1c16b06854dee36086b927d94dd635e8d66a6b700cc9ad5369864e1d4a77fc6a51dfd35ce01e8d7284ff00d4754947104fd29f63608602933329f44cc535984de0a0c0154b4fa3ca48249058fbd27e2439a4cccb4f13314ce6a9884aaa5c34b8456d4285850a180a983d095098241b2975c14302d52f2e5e58ad8a5c30e8c5b54bcb87462da20bbc0dd02ed2f1e9f992eb276929f65a78247048229f2572cbc7074a0ea45724bc7978e0e8c587485590a62152574cbcb074a0ea45744bcb962a0e8c5e55193940e29428adc6af0a221574a8051598236543a8a8c563286d291e3c485172671281e5038a09074e291a89bc56125c1025e04b949297474f742ef4a439746290a81ad02705ca40d2503c3a50752281a85ac247047a28225d9c8d90e552e8e5d18bb29f3f148ca6f4eff829e12ba6cdceff0d1135e62fa8c889aeb087c2d44ba385fe2e8a6b2c2570d112f865f08a5c97bb2f745344be197520bfc5eb4bdd97ba0bfc5d64aa194de2f8417f8bae93fb2a844fe82ff153135767c982e51f3d346e34794f0995f077c50a42e781de0b9a5f1c56129912f7e0e29159073521263c18781028e32ba1c5c38b10912f061248f90977f1e441ec4aef95de2efc1d38bde972705140b5438d871a) (ReplayFast.packedGroup 6 0x14642208071087237acb3f8e3b2d1e11247434519888201c421c8deb07da16142c1857f00a6051420c8c592cfe123468b96811c76222c64f8d330faa4e1408a826f1b32191c065802b0826103c16e939f14a659145f444398bca2becb30967f099a220444187ad10b2354426c938711b6134c260802d0076338465b83ef018210e46998e1719d6316428c8e708873130426988db087221c42288e7490e303041f784d311b613642288c2919e2317428cc26f028a01b401544398982384c6818c4680e311042f28c2d00e237f42668e8f09a613642608e9f19fa39f421c84eb1c4e35443d6887110ae392c1fa803b1ca110e60a285830afe12ac29e85670ada118460793fd0a5a1abc606407180e2116c6168519113637c42298ddd088216142c084390c56174c2188dbb1a7e21b221ccc2d0a3201c444d845b08a637742c2857f1d26362c75c8438914f0134073489b88a6116c22084d317fe38fa438c5850b02229a038c519185a11042f285850b0201c444d8c4d10e2354443287ad10de215c1fa8003007610cc6484c4d8882179428185850afe0fec246888310b20fd446d803b19c1226e6428ddd0a8221b443188832d16310420d8c9a90e3322c4358e0880e314646168441089e21c46f884bd1bce135c66b8145190a16142c1857f022e123c44087ad1aa2375c27595890956173421d841b14a62fa4130812700e21052438c5e509a6328c01d83f510ae21643d688831aa25a5420d8e1a8a3330b42208c690a32113c6588deb09a63a1a28cc5e50b0615fc22f8c4d0dd213346428ddd0a8221c4436889b10c6220c28c8d512d16134425b81891bae310466b8de7008a2e4c2b785752d0531a622d845318d232c626684c91be131a66f58bff1c7531366f58c9f10d638ea616ccb118d211642258c2d193e38ec2a0886d10c6220cb458c59083238b2616ce8311021eb44308c4d0a8230b2626c41d0b065a4c6264e83883a3a0c4368863185a5a2c20b8d51188d30b620e8583185a562c20b8c8a9d071074741569599465a2c62e4e839d065a2c2a08c4c9d0716142bf8e8318595a4eac584171c115a2e2c2857f2d153a4e2c285810b0615fc6bf8d0d28764c6c5f3851b17e131a66588e8f0b0a15fc20e8c69082e389c7498d50996311042c2857f2d26132474f8457089232c4725854110da218c4418d51091e389c08a841918d15a4e22c8455089611042c2857f0992328c71f854110da218c4418d51091e386c08a841918b95a4667884d11d0d5a3e26484d719d55a364078889091d5a2e08a848e9ca310a47284bff8bca16142bf8bff0b0a16042bf80031d7210cab44c8631aa121ae01d854110d60fd2b43d65d07e933866458c2d0836327a65bcc911c7e38dc6268e3b196e338221cc5850b0202dc31a8438ad0716142c085830afe300c2058bf0a5ff18c497f953aad0316142bf848d11162044400567f8b0a15fca9d8eb9891a3a96441886c9c5b354470b4d178b0a15fc226848d1c762204430953a95572aac6a84c73803e05aa575c60b1aa21ba43d68aea880b16142bf8e2d091901661fb8058859b2184b3d4059880a01641668c73089e3772639c5fb1a2e31cc6fb42cd880a01642c2857f1bfa0b34752888109193a96430953b08a23772166c059080a11042e28461059a37ac6fb85850afe37f424688810f5a35446eb88891192220c467959d0b66343c20d8c409c5b222c710c81128450b3626884b719ae0b346f3440580b237dc02c8405088136ee25e84d71bce562466b4d3f90c6326e6a88dd698e716142c0857f091a22044448861119210c42d98c54880b17146f885850afe12f42468de711021eb46a88dd709ae132466b95891bd501662208059080a31cc01f84d30b8a33c457d84cd11023a1c3d68d511c361304ac48e7498e717841fa885911062bea614cbc509a634e2202c5e10b0a15fc202803b17fd101622084c10809229e43287ad10de215c219800307e910162208059114e2aac6a884d908092aae2c2857f110b2194442848c880b16142bf848d0b8a17842c285811102220c430885907ea000c2198c29080a114471b95891c11229e2e285850afe123444087ad1aa2136426684c1114d15062c285811555016622080590a8130a62288ce0914f326c6398c8b2b12327a2a0cc631c5a17842608e790b8a0a149e784d919ed0a162c285810a7a391446d885710c254ec2198eab0162116c6554059888217142be8dbb00b219246148603008e133426984d909823a2c74c8cf71cf206a49e78b930a820a140fb94ca880b13342698e871ce20b3471d40599a7e2f1442b87ad10be20442c28583114e33dc710805900da1012710c4c11cf22f1442b88611c4238b62698e989c4317242e385c50b0a16040228145279e00ac29e80a90866391269fceab0bf634fa6ddc1051b76016403685850b0615fc24788810f5a10162028e209b7704142f085850afe38b46dd83f49ca33a7c65884511c9538b601f803b005a17242e3857d185232ac67b8123024204fc06e802a9c0703040154d49817e00aa681c4d309b2386c66d8cb783524ff247cc0bb01824c52220cd491c06110468185850b0238b46368afb1102222c43087d51d7232dc08a88f91556394247cc44911f23a9275cc4591d7254ec2268e50aa7716142c0863108613ac604387c51115)))) (q (q (ReplayFast.packedGroup 6 0x87c110854b0a924f7427f8413110a11142b28be8914b060c2b384f88cd71db43b596508a4b13e40c185850b061494335879f1b0e2fb2335c28509f256fc0c1452589f2060c14284410b0a160c29286af0cd6168c344856904464bb45f7466b88821abc27c81830b0a160c3cc88a48a4b13e40c182850eda56fa27cc28500e2110429289c908820164142818309f219ac03889e917d33a2c2688cf693d310ec1f585830afe014c0a289e914a6102c20789d500561c44a7949e980a6160c2bf856d0ade2e4c4f48c0f0d5e0dc46c849e988163e7c3bd84809393110403889e9050a01c4745466b89f2060c20686770876120227cc58500e20a1427c866b139211047458c631c8a132474c845708aa32ac7558115005e4cba4f4c4b71cf1072e0e5802a939319ac27c85850afe272c4e4858317d2060c142807100b211047458425096e104c2088e79088b128c250853d0bbe111401580532d1e5a42442c885099a132425b8df10a7a379a442cdeb0982134c738853d1d0d19ae142842709f311040388285030613e4292c8851d1513e62c2857f0b062fa420c80491d16132426884b71d3233dc73c856d0ade2e4c5fe817b0a4a1abc5fd4405845611ec2a64183850a16142c085830afe060c2028c0317e25a0c27ac4fb09f208c43bd8486880b0a142c0858309ea1014604866b180e1e7c398466b8b06160427a840518121abc220440589ea060c1428071088219ac0db840b080906deb0086d3036d279ea4483d889eb0a144bb4183850a16042c1818309ea279c4bb8c0893cf160c27a85810882060c14287310f3e1abc6034731a6fa160c2c08bd30ec61d7c2d18d650a9e2bfc1d489e70fee23fc39886490d0630124f3c5810b064fd45578219042a454227ac285030601c4220866b081613d44f384050f3e1bfa4f3c285030625de3cc85730b4519ae2c2858112ee0884111825d04ae13fc046877b090e2fd45538af702ae14543354977ac021a243b5876d0f3213fcb278404910b13346fb4183850a0164220857f0b0216145f896832a3a2eac2c18c031c6a2ef44ee83f11c8621c4118814925ea060c24384af07f225dc21092dd008a2cf4145914290e359bc9a4877b0daa120421e85de850b16142c085830afe21c4442828518062fc44f384eb090219bc60a49e790e222142c285810afe0a145f8858318065a0c441c48109061dec2b8c2310a010a164388071088215c414288830902120c3ba822b0a990a162b88871050a12044388571050a294c2b689e6850b01c42208417083637dc63185f109a60a1474c49e78ae2221402c84410afe279c33785830afe302a4f3c3f1094214840aa89e70d5e27a257dc70d0a99294e24084830eea53722b8c885088216142c1857f17d215c45fe86af14a52bae666942295530744a374571910a21c4038857f0b0a15c457c858317d2148c2c1857f0b0a2fa42818aa902ae14843358bfa955715b42a248a59b0e2fba442c5270a36140c03884410b02160c2948885180e2abc3578c0928a22bfc0ab866a910b146c43884410e2a361c2c2858311091c563cc8714880b16142c084048e2b15a46ba94d28e231c4438a85de913719bc98a48718b0a160c2bf889b087622945f488710a4e2fb2438c87100e23a6444d843b114a140c22085830afe16145f486af09ae2fbcaac866b15492296452889b087616142bf851b14a714845fd48a5913610ec43880710882146c74c85850afe148c35784d3097a135c5298bfc913721c444d851b114919ae3b2821504361d7c33548a590e2226c291887100e23a642c0857f114a305c22086af09a612f426b8c1914a737dc73c8cf708960fe4b398b9292b703dc24348a590e2148444dc5830b0215fc601955717a6140c03884411136301c2c0857f0b06300c3b2821b0ebe1abc604955928a22abc57f815726521bba44dc5810afe160c2938c0290e311042c085830afe21c444d8c030ae630243578527180d226e2c285830afe159c21d8be8910b2fb43578bee9107105c4418df690e3221443848878ef611e42804885910a140c03884410b02085410d857f0a3613642918521156e305c0c987650ebe4caa442c071088221c429e8883898239e2438c071089237da2b2c019004e05aa28cc01512b510e63cb8684880b2fd43578bf680e3159428c8405088201c421c85e50b0a15fc24688831112233c464841b1882343c2d9864e8acb146420b84048a33110403884390b0a15fc28c88851bad1466038967f0a32101422085850b0215fc20e848d1102221c3d688a51aa2386c6238e090e46135cb40844d0aca336c68e8c8b03be0cec6e24519888201c421c967f1556226a202c44100e210e42c2857f080a59fc4388519113622164428d509137375c2248e0890e316142bf848d11021eb46a884c91c2d14662f28e8715d6386a202c44100e210e4202889b10e2146425e84c91ce1226e6f584b71bcd21c620280712cfe21c42248e3a90e301c4b3f8441096e112471b45199d0e12dc73a4405888201c421c85e50b0a15fc28c86e9091a220c44488cf1192187c31484c90b660aac325872510e210649cf840518ba5a0469c44058882179403885190b0a15fc2468883119e1ba444488c90c3e16cc31482ab087259fc325872510e24e7c22b84491a461014648487189a2335c1988dc08a33) (q (ReplayFast.packedGroup 6 0x170c662845c8bff15c469d842d18be16be02382c72a0915ae72f87810ede1a1c2168c5f046e161c2c58227194a04ac08b8a6914ba119c20e869a885b15c469d8125006216bc03d856b080216dc72f8781046e1dbc11385890b1a1a1c09682bf023629644908923010e298c3de87c50f56217c465842d1d52343c2ff8e408d371414744426b84d602bc3d546958226126a2b8c4011ada37cc34d8e1d0832317c400880b10361a542268e4126f215c234dccc908021a546b68df3089a390422c8ea11cbe20bc61e46959992329434d8df30d2a39042258ea12776202c40d93eb1b3a18cc2f7864e8d2b1a542f484008d2b3294058869518be1a6c6f984191c3a0f9401c826704fa203c004856b0f6e0194378c42f08011a6e652869b1d4e365473b84c300111a6e26c84c119e6361473b4697a9ae236a34acca500720ae408986951c8202c406985af2c191a569f58d9d0de217d42f785ff9be6112c75045af8b16163402f80611b6d15f62358a328ae31164750456b826e04d46da8eb71ced15a693984c124d114ae05784f589ea16bc2d6881d059d13d613e847d100e16cc98782ce88ff17a415e8801294230d223ec84f04f90a2e01e8c508437158412195008433155c4764215913e224a0c1c3d50cf21e12038d3ed0d0d01662c2805900e216040c1828b0b065a1202cc183051601c402c86a90eca161410a821b0ebe160c28d85270a522fb4552847d15ea38c45f541838516016423f81830ace15a42fe85a50b46087c3cf95b90ae1060e02c847f0bfa0a2c03887630b0a160410c82150ebe160c5f3852b26fa2f3c35485730aea2fdc57b856b03061a24b008aa70ed61b0c34c93a288ff0a2c9be807100b21aa43b185850b02086410a875f09ea2f3c295854f0afa2fdc2b5960117ea15d423f8af68afb15cc145456b84ba2a9c12b818315ed14ae2c280710b020a2c2d187a317e513d6145805909ea171c2e485f70a5615f410f822104ba17fc2d185710ed61da42a5856b094613fc2338427082614922ffc567051515f62be828a8a570a2c295857d8ace1692295c05900e21614145852b084e01ec2c18af50d521d9410a821b0ebe087c12e8a790afa06dc57e85151e7d15f62c1828b0a5601c42c28af50946159c02c84f50516107c213806d0bee17242e385a30ed2152c29284668ad70a2c2b4937d00e2016435487630b0a086410a875f0b062f345f78183154913d6145852b0ad24df403880590ec6161410c82150ebe160c2be85ff179a13d457a452b8ad6382a27acbef0d52158c0c183a9154a14ac27a8bec8bff016434a86990d2e0a2c27e82290d3515f6145857d0ad31e642b485a28afb016414586c30f3e56fa2b8c5490ed2168a0e7c569263d072e0e781ca8a4b010c701447d82ae1454af64405876e0832145c0710b0a15fc5bf407188fa10140388059051653b43a086f90d8513e63ce87970d850a2e145847d00e201642fe85f7084e1db43b4843b26964c5423080f701f6042a145c4f908fa01c43b6876900b21d942c1857f0a061bdca76843b26961d04240828b09d62c042978c0d181e0da41318bd4850b0a1429744f99b0e11f223fc3a909e911f623f80710eda1dac02c86a90eca160410a821b0ebe160c2bf847d1806102c3358f9f090e140c55b80f71e7e046c530447d8b0601c43d1858108fa301223fc07108fe16042c1857f18061e7c603447f88fa01c43b680590b0215fc60b86f72ca511f6038851b0cd5111613085a4880b01c422287a3080a11f423f44f58e5e521c5df447f8b061604602447d80e2016434c876d0ed60a12222c40500b21a64038876d0ed616042c1857f18060a162058284880b016434c80710eda1da421d828b8902101498a42858ae2121a038c071051611f4a28844500e20a14145847d08fe016435484f90eea13d42d4821f04ba15f4a7d85490d324ec401381550bfa14922bec7650b02085410d875f0b062634557452580b217fc29244f989f211f402c85ff0bfa14962fb8a7c89f311f4145943f00b201c4145857d0b0613d42d4942d0446089498a8487081a1a1c5f0965b27ae509227ac47d0ae60a2a23fc5810b06140c28a86890b4609742b48aae88fb0a2c9df828b00e211141458d87050a0a2c03885810b06302423e8bd327ea2abc2cd8355176d11f647193f5155d11162c085831b0e2bfa145c071051511060e8871907350a1603882850517160c2bf8b86850b01c42c08583050a168c6c387310ae63022142c5810b06149c6c38c0683070ea40c1407180e2088c1188285051611042c0857f182e1b4c290934885170a14038823100b21d942c0821504361d7c2bf844513be2774205847d0516140c438428b8afe160402c8071050a11142058101175603dc5308235044608ac2be847f0a46500c27a8e3525c62ef4ac28d6f2ad60a2c0528b3c88ff016435487650b02085410d875f0afe2adc08d8f3e88fb1aa42fe841f0846140c291807b1e7e2ada222c0710446110628d8688850b0a1421d94ce850b01c4118877b08fe13fc290877b00e208c423f85010946016434c83f108fa294c07f80fb045656ec9a782850d8600ac2fe84610086108a142c5c90bb61b0a0c1c56329c64542038c40b011e121a02cc285030613e4adf852509f2060c142807100b211043b587692c6a2294b3a8e0b0b4a) (ReplayFast.packedGroup 6 0x2f5420d887f0b7245944908629119221749e38f97017a02ec0cd49218dd22fda0cdc80d099e12d4263902b22ba066c8b4487f81f20fb4036826f008e00ac29285e717aa106c3068623119221749e3887f017e20b41fa82e5169a00fc81c84cd0682466243fcff9099e13347ba83412009149607c841900da0fb4292914b0c1a24848c282730f3e3f44520887f21f9290662a94a10501248607c84190a4a452c3068bd505ca248487e94811247315446088cb25f22044989827c92431064292914b05ca48f43418bd507da09bc02389211fa2045c5fe8b2f01462902490c3ed00da09bc023802b0d06541c1638b2e90ff011c101802a8f3f09cc03683ed00863522292c92301f2178c3418bd50832106c54c860d0c4623244628889103621fc139879f21ee14949bc90f090ff2f5407c89231532178c306862311824c3c97c885508321e7c863485585ca18cc6d3800b059d149620c90f300da0fb42928f7d1a4e045c86384930196163c015809b013a56923cfc0f917aa178c4918a990c1a188c462881b11824c3c20c806d07f60fb41378047005602a442a8525017e4c149bc8d3d0f3d21562f1860d0c46231440d88c1261e21547e3892122fa032c99e922690ab080c2f1860d0c46231440d9379119620ac46488890fa656743198f9b022e19442488493060a0c1c06a8dcd0752215443f4a998bc6106420d806d07da4514859826f008e00ac54c8629118a206c9bc913f019644bc319959c95331ba45f6492381f2178c5ea8923036e09f2491c0f90bc62f5420c841b007a09ec40488c30c52188c306914520421ba419c914c8f3f010c03683ed0a4a00ac05f917a836f202c57e880881f32f5420c83fb01f252040db8c892476495c7e7811727761aec407880b199a2224414881b09220c1418386511b9a07ac99041b7883203e45ea806d07da010c3cf802b04e606da3cfc0bf036f06dc8a492571246460a0dbd481191103e65ea8419083603e4603879f015206dc05f80c1153243ec89490bf21a64324a4182e5059e4bf43274a99817e1a0c5d68bff153245245d4918297ff1a0c5d7c0a50142307a5d6c0bf22c62ea48c84a99817e005426784c7099a2a64814903717530b945a94a9982d607fc1a092d48337066c9fe479f80da0fb45ff826f2ad106de341846108ce032c0db80a10146357cad28b2f22c60b948c841b7981229045978af5014a2a6428a85090a262ebc5d48bad0f3e1b4c0db89c90dfd302699b94ef1f2a0b947d04c078832301cab38bfe980f106403683ed04de011cab3802a81f30fb45fd80f917fe09bc023940c97ff1a0c20c841b00da0fb487d911f096a133c88b9019131e110a5fed40d17f7023c17b4af595ea4aa25f3c4150b96111a5eacbd508322f3420d8be728292f5620c841b17a92fde19b916e97eb045c0ec80d497e7358c30f4bef919a56725f4c6d309f92f565f48bef17aa2fca5f7cbe917de2fce19a914297df0ad4926833509a241ba5f4cbe917da0ad419b925897db0cdc8a64be997aa2fa4267833722cd2fa619b833520592f5615a8bd497cf133c2668be717d20aec803833921852fa65f39029067245b25f3c2b5055a406419c912a97ab0cd45f3833717a92f9e26684d921392f5685584cf259d2f4e17b9323179f04244124aa78c7a2a9a5e6cbcd21660ad487d4bcd85760ab48a44ba5856a3e2217ec2fd17492efe11182f685fb0bf417d8a4e974b29041808ba4977b00fc1fa4b7f87da10440bf8b7e976f1a3c1864bab8bce20b25bfc4fd094a177a5aac5e70c1a29525a5c7a30ec915ae01d81170ad52d26954947f22a92cf69be8b3e965b216442d8afd9186206c6b186228ae3179c08b857095eb045c7fb4aeb8ed61dec3434ab786fe32ec1684aa79bf20b6c06182f6954b116c1044a859c4a58f253ecd79246d13a628781712b6a13a253cc66f16d929a607a82f6913703dc44d4a5d8c7a35fa52cc6dd2bc928ce29e8efe93d3044c793452b8a56503a34ac02f0d290a4e172829293931a6429e84ae852b0a5417b498d82de573ca8849878ca64bf49d042138ab6084a0c8c2bd0321248e2f782ad05ca4c2a490c2e51d1922962c594aa913f1e5c330935491271e5c74b48858d3e0c7a342c0f51abe1e8cab8845b0d0921c60678d5688870114221484f879605bc3f7481d903a135c2659122903b449c268911c8f7b1b5c189835287ff1c4c1ff47b784be51523bcc6130d0d1d9604786868ec71aa43aa475f85b2030c4c3453f8a7e12a23a0c5ef15d51cc609e967c8def117cb1f84668d3717b42f385f125b117fe2f394948ae3374406a456bad0e124a2b4c569243d14ae99992ee89eb52dc102429398560a4a146c03703b2035a031c063051a56a41e8951e851b018c6c48b2d09ea36fc19884f51b7e37ec1978d1527060a3227ac3d507a22d241e78b4b0ef21dc41d083a506fe2d5c9b48da880c70f441ea80632b4e36245968b4906fe31146d44063901a018c61f82b300be36fcad38b2d1b120cbc68a8033066214ac146406380f636fc2b8832f1b7e569c59683d5079e2d2caf1856b101a345401c833309ea3804031833119aa13441b6836f150a56bc5aa4571865e0cc4146456b901a37d415a95a7165a0f5458b44f59b12203459682ad09e910b62168c5f0ae234ec16385ff0ad615c469d939f26da))) (q (ReplayFast.packedGroup 6 0x2e6c1c583d885af52bc56e8adf159e0e949e0410995022c9458e8ac7165224ac59540bd95262dac56d8b7928122e5a003c419083601b41f68b4d0a1a001c04c80bd0a1a001c07a81090a1a001c2ee80f501420f54341806d00f618646be938106b62a4c5bc838d173a54c43c8826104a61fe45cb40bd817a00ac30c8d7d05ae4e0404794351c4a032c5d78484871b143400385dd01ea0284341841b07f601ec0848a9316f218646be824726660d6c5c4828b89d22e72003c6750a1a1a0c0368007008a069c05382c529f2047400381a700da011405382c5017a058420d8683000e069c0368045014e0b141b3810916f22a4c56d82230b4a58042b981eb973a238c5cf41b795e206dc57383a9179106de1d18aee823b28ec8968b96800f001c5ea86191afa0d5400386830931043e1c59300800f1a0c00382c5164d001e33a850d08320e34581841b07f6043c003911f2032133c87d410f85c632240db906f24ae493401e944904fa203c40588891052206c182864f0ca2047408b810f0c6218b43c68fcf245e114492885910e5212341ec81eb08ed06de644828b036e09f4000803d204218344098da68517452c14590708ceb19d415582c510fd0a2e306828a90ff14341718419071a2c0c43f8c89228248ec306892290ff10641c68b03000e443233ac87f0c3235f4341817485af0b5c33a9434821314345a6841b00da02f4a7c82f70ef62db433a810916fd2bf659a848b167d14365eb80bd002e2f54341806d0a1a02940508afc8a1b2f5c05e801717aa1a0c20d806d17c22ffc053850d167e4df4876837a8a1b106c3418bd717aa2ffc5418b3d17c22cc41fd807b180e2ce42868bfc980f2f5c5ea868317fe2f8403680bd165e106c2058b350cd225cc5418b3d002e029c03d871f06d62d0a38fc57f15062cc40b783cb0a2e1e3c36481971e7e54ac3f287e9168a22dc456871f2bad2ffe1b3868301464eba5fec6cd02e256d4a334be197ae02f4341841b07f601ec5fb8bfd01460d741b28be1154227f42748247048a293a5fec41b17ae02f45fb8bd50d060fec03d8a8316722cf41ad84e916852fde52c814f26652fb65418b4309d20c4452c8b38967b091c1248b3d16652f5e1629350975b43dc88984c320292ea62898c0a969b09c401380bc967705fc5f44b03a902520c87e85e321f50e36023868300da0b1c1c680a712430da46084495a99a125482784cd20c1125626784d123c10e36490838d011e50d21c6c921058e2cec30c9539169a4bbc1aa936f0142011c1378419083601b403d95eb065e0cd4143835b0b8603d4095826104a608ec986861927024bbc082868307f60fb45498b97175e503c242838d08d253d40658d2d0056054424a8ba9175a2c0c60983a917ad2ebe205933308ce118429e95b0975b3ef48fc91d9241212442f3965d278d2ea60b8850d032e4d342724b4d80da18649c080f507aa011c137841b07da048c4c58239005605340e494f50a551e7ea98879f02552cee4908b2d81ea2fea57ec0a706d259024e4c5110a0a2cea490c2c726a221fe5ea887b8d062c9a292c79b18950b3683984c920d9066e0cd909f099a42b20cdc4cf09b24b4207cc6450735001e05e8bd50832106c0cd8007059a4f1a003c19b01f20fd401f8525000e448480d84b5028a4462003c03f000e21ec25a84cd10fe05148038f5d0c1a188c462881b26f21144807487fa0260ce488d487b87c642ec7c290150c1a05140a18623222643644608693100618c422891048a4b149480a911d028a4f12292c4b5098e44540a29016833704c487e90f321ee42cc306862311822324462888d0fa6222440d85251efa066c87c84cb278a05148064525822e124c06a959d26f219442c785910a0a07542dd90f10e3a43e42bd85310a7a127c87a42cd90fe216486088c328fd066e9bc845121e103e642c88c30c46183459690c0817b2f5407c852510f621fc2f38c89033602f426382cd1f0e42f43cf882d05ca4342166c5250336133426784b510f62f5407c85e7017a322443f8b2d270e000c4908f791f1a3e0c7ae860d139256143118f7f0a620b3446049218a4a066c26784b510f62f5407c85e7191202f4341879f124218ccace88cd261e4be442a90b9200e069c9fe49218bce402485790cd105a4ff41718bae90f703e405e85250bce2f5443d90c10c1a188c464885d278e3e2c3cf90d505ca20b243dc0f9195a14920cdc41b017a03e429285e717aa066c890916500821834628419b8bce2f5420d8c8910fe42ec7c2882d05ca1e7c86740bd90f6029449080bd07da01b413780470056149407c8bd50832106c0cd887f0bce2cb49c3803f15fa20b47c9902701be05aa57ecd5d01be05ac81a487f8bce2cb49e3487b92420fb4036826f008e00ac3418bd508320fecab3887f014e037423084670256357c21480cb087e153c12f8b3f05e22cd45998b2f10f6373243fc41907da01b4137804700561a0cab380a110fe0bc460f492187da01b4137804700561a0c5ea841912420b1c5a1956715fa02841bb887f05e2590257ec0a721da569254cc6150da61052490c2c701f21ba429283ed00da09bc023802b0bce1a0c5ea8337124220b417284cf0a2a21fc54181a72075248619b86e9066a133c816487f8832066e3cf8202817b0fb4036826f008e00ac07c85250bce) (q (ReplayFast.packedGroup 6 0x25e1d38096959315544f14aab8f360ed4ab093b4954b2a942ad856113bd2a964aa855312a12a262b1855d12a92a0e29086d32c6929ee1f683f1148f05ec29184fa92bb0fbc1f8870d1555122633d83ed07de0404244492b84520884104491392260c0417d89189227244c17f895e92470fac1f892bb24961304965487f87d60fc495d924b0986426a425c66f090120b60e394fa8e031c0448b479fa91a58a23a1c25102ca08220e0c1c102c2082238fc6a109511ad6357866d8a2a06fa1ecc249148e551ca88424b942e2c745928ac71656092c1ec464fa5de53e231bcad1060228122d3c3a522b511de3a187390f090dde2fb838c855b44ac156916c84b706c4a0a40bd874a55d204dc0c9088d01b603682ad174901b67ca82bb1ef1001e003809b083601b43ce86870ef61bfc2fb863707da02f45ea866d0ce2096c35b85de84b725741b58eae80db11dc04d825b0f2a02f4003841b00da0fb4a7c8a991ace1ad42fb87370e96169c1bb938d07be029c11182270032060c1c645a7800e106c04d80bd1822558c07a864f05ed096e05e825b08ee169c608464f8ef61db431b86ff0bee1adcaef45a7800e03d45e9447784b625ca1ecc56126020ea42d3884a84b70dac04d415d8c6e18e43c2409b817a2f54003841b00da0fb40ae809b01324c34478825b12d611dc1ec83cf04be04ac6d2955b0c9e2fdc3cf464f817a2f5412d809b07b20f3c0ae88f1261a097c6d28b35271e2cbc334841b26fa2cfc0508a83167a2d0c03d871e87b311dc20d80bd17aa026c050825b15062cf45a1896b013201b403d83fb07da13a459c858b06f60f4c5f6955b01b60f6223bc0bd0136096ca9583b38c9e25ca12dc0070cc202f45ea8b29017a2f5404d841b2ada001c047948b164a028454082490d0e1dac32c95cd013201ec1fd83ed12b213a40848b21287a2dfcaad41798a2e05bca9b409b82ba02f45ea8419083605e404d8047164e023c343948b0f4628ac59482e3142e2a04592851715ea12142f483b3022e3f2c4168f9282f302f45ea841b02f2096c59f937d1821096e05e8bd502f2057420c841b04b628945a1851107672bd47f392370bce00ec6d18b4884b702f45ea8179144a122c59a94f9183d05e600380bd17aa01b4053961d1652057420c841b07da573432c95c3011e1a1ca45876b145653e4abd94fd16fe285c5928b1f1642122c2858a7d090905760bc806d008621fc05380bd000e0fb4047868729161dbc3cb8a2b17a6541c179957b0456088c118810b14ba05741db847682f301b4021887f014e02f45ea800707da25ac608808f183e096c17b950702f20bcc1158237021618f422d815d0766082243fc0bd02422fec050804317aa106c03683ed011e21fc4b986870ede1dc43cb89732ada256408480db06f521fe04780a1017a2f5420d937d29162a0c5a18b3f017a2f54047948b0836001c050812117f64df443f83a12a5602f45ea8b451246038c56449238a2e09243c780cf00f6291c35688ad042e1fa4a9b487faa324e349c48b4515062d0c5978b3f01c6116c28b8ac90ac22d1a40ec6990685204e5df83de8f3f584420a464f965a304223bcaa509e90a2e2bd86f683f30ba4a5a8df8817b4bbc1ac92ef06aa11dc9a886710d0e1e8c3ce806d017a029c02193d103f2106c23b806d017a029c02193d10516001a27bd36114710a2e9a886710d0e1e8c3ce828a890b55f48844477817a30421eccb451666238c564438da74a177c31e931885174d44a72838d2ce20f046cf8b9d164e0a2c5cf438d811e4d4497794e518221a1c3b4838d281e1f5ca7a438d811e3044343879708164ccc1c5838d147a2bd41ec8b28871b0e3457a83d9164a2cac58f86af09164ab21ecc30105762dc45bb848b22110e3650b8a3f05171abc59141f9a6a201ec20d8419000e01b430c9381017a4f8c0538015051607e420586710d0e1e1cb388797156a0f64084838d0602193a1ecca3f071a28c4acb8a0483f34d4433886870a560e2ca0784f725de1da4b3882650f2e3534a49847703f21284b1f83d883f30f140fc823905d20e7a23bc30f07890e2e2fb869909f10a2e05e8c1106aa4bba06dd4b704a608e409580db25e502f600380a32b864d4407a92ef014201b430c93811a9a106420d807b26de54e41a880bd0046023ca1a8df9039208e411d825f04c2094c23b940f090a0a2c0a8955f2caa0e84a89878506b61e1c3d4850d28420e2a33ac81d2029193e56894af15150e2ea728109071a193c9b0838a8c9f54f453d94af15bd143629e857a8517008c9a892ef011e50d46fc835b03924dbc1fd8331073651045c4828b152511de03686192702028ca9c935101ea353405e80070046106c04794351bf2072411c82530246098420c8476893318dc31e943488ef008c20592ef2666128cb1f814d26a2023ca1a8df92abe0f662bd845e871b2b645bb8a910a3a2e6a1c5caed27de0b5e15d911c817b028c9a8809900da18649c0827107da00ac04794351c4a032c242938f0836028c977933326a20fb4036809904e200ac30c800701ea02849c08d4d00f650d416582d30f3e08ec13082530179025e3c58561012d043e90482bb21cd02f632480bd283e59dc3c38797021e2b445bb8b6715162dec5be8517074e2f8a087c38b05ae2a5c539810f15110e2e5728ad916d2) (ReplayFast.packedGroup 6 0x27ac9e3893f0a5e215c26e87b510a61eb44da88ad26ba2bba45ac5d90b8e1b0c564802900360fbc1f888b511fa134c59e84c109b221c445c908091fb22d42ec85c70d862b24014801b07de0fc494792950976130c43890871173147c2bd48b58bb2171c36180eb186a2b2401483eb00360fb41f783f115522704357928f252a130c84388a982d606a4211487d87de0fc42608c0c90e30fac1f783f1245a4a3426092968b2b1e3c2ca472f87d60fbc1f89227098249fa28fc52902d50b8636486ea84370fb41f889b90f6a26a20dec7730ea902f605e93f7281503ae07581bd15da086a0dec1bd0437086c4a241bd90e21cbc41682e113be155c0de42e18e5e20b461a88710bb2171c07586c306fa00a401285d507d60fbc1f886af0aba169c9ef88a90a3e0c7c17091cd232a0dfc90981fd08bd1cbe2a7856f10fa22a461a8871037a1cbc36489788e5f1cbc2bf88b88e5f169c28f83ed07de0fc43978883134a273a397c5a712fe09542a787050e5e0e84a52472f8d5e1e24564872f116a23f22d3c705049e169a450c3a526c106f64388c350d5e17642e380eb0d860fb457889df0b0206f4450944713ca212c4e588b908e211b493348b98f121c141e48ac9116a22e2450caf11592228445ac8eb0f6521f64548871186a2b2443e89d715e2277c4d88219987e085410c48a987da0fc43da89d3186a21c43c487050bb2171c07586c307920fbc35788a913ae2bc44ef8219092e211c947926d117611c44e5884b13c922a61f683f10f6a21f64c08c35121a260a438c0eb1335214e47d824914f624fa427c9ef13a1086e075821b133520fe2948aa48437158c10d47f18b0a2b8210dc3a7186a1e2438281d50bb2171c07586c306fa2b2401485d507d6006c1f886af0e5e086c47e88eb0fe220fc0b593db27b20f141e78c410ace1e9c38d86eb0d8a023c3c2483f986a1e241d387050d5e1cbc480885306d24c844bf47f183aa2b2401483eb00360fc449193df035605aa075c95d01d51c1e7e38c091fc903ae075816d87d60fbc2b98c0708bd03ae4c18993186a03ac57886610e0e16043cb837d07920fac1f7845d08c2153c2bc80cf107e1e444de816d0fe120fe1f783eb0cc211742bc8461004a006c4bf94ff01cd03ae33083eb07de2cc42a88c35121a1e3c42586610e0e16043cb83c9159203ac573894d129e20fc28f89470cd222dc45488fb049229ec493483f8f1e502c454816da8a622da075c551159203ac41f851e81d715445648c35127222ac3f9890d109619841f583ef154a21c41218c350f1e06f43838581079203aca7f890e81d72b2461a8939116a090c0de858101d6267c4ce80ed109e0da449740eb986a1e3c1e48ac907da0fc4075887702da24644d5866910fa1b1428083690a5d24665648939116a090c3c781bd0b020f24364884f10fa19a41b48934921f247448c891b06d203bc3349573121d31062ec85c70baa173ca7b4c3f892e4cd248bc3eb07da245a438c87108c1269633489a4986b17642e385d50b9e54b2614c46b185130b61f583f1246a13649524c2ba12213048334c2987d60fb483e84c120c5305e1f683ef07e24204844846b20ed303626c8fe103fe4202605c4fb02d530262608fee980f009400d945128f2039a5ffc24929b52ff6047848092731e3c49c4bfba832575a488c8ad107222a44888bfb17fa1f2407680eb129a12244a34bfd836a06f44a58d2d2abe0c24a88894897f70f1c1e6851f128d2fde11e8245122126861f683f10d8e26825d2c3ef07e222dcabf870317492fb60dc9136852b03d414a4af187da0fc436386c915e1274e2c1858113a524ce1f783f1126526ae1f683f113561ed44e2491b87da0fc448d4be1955227025ebc8ad0fd2064c599c3ed07e205c40b78b3297ab22b4475878f15920fb41f886eb1aa626863648b32933b0fb41f8899d0f6a2682573c3ed07e21b1c3648ae695c319a45704bc995920fb41f89445037e274c3da89ae97672ecc4554bbf8972490a5d7c4b320d126f64aa8d571379207e349881e93470f1c1e6851f13452e964ef8aa9137927be42589ee93b327649c4891e969b08bc3c2487f87d60fc45a6887f097e13549204b4d87d60fc483590930976426a40fc13d06fe0c3440f93a0969307141cb4b47a48212fc8354b438f1621da59fc0330bde4cfc13e46ad8f161ab2438c87112fd2cf61f583ef07e248ac260928a967314ccac64b35a142130c95e4b33936a1ed44ed4b2f87d60fbc597899b0cc22cc62bc845c965f00941f5801b07de039c230866113352c8601283eb00360fbc245884b13a2198422e8b2108c12c8e0778876964315e40734afb87de0fc457d4af58a065552576c5750f3d13ee0bd84fa9593140c552c3eb07da107a425c3ed07de212a28fc51f0bba25fa342c6710d0927b65528ac912ad245e05184228a3f25fc28f8af52ce22c844a28917077a0dac244939106ce2794576896d297627b2590c36912792bd628f897f06aa252412a83bd294a26ca49dc351054d147e4bf8af5127513ee1f683f10a3e13ea49dd671164124ce49d8aa912652c860ea80250036039c2e385d50cca0fac1f7846095eb25fc1b3879b0042173c1df835507be0a9c1118bfa95e326c43da89d69237246c3da891e95df20e4aa14ac9959227aa576c48b139d2b9e4a487b5129d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f441f846d0f12213a236c0eb186a0fb41f7846d138e24cc5b18bf7179111b62ec85c7186a17542e7849713b6253c49b88e30b3625fc1aa89ac8403130c564802907d6006c1f683f10ad2147c83e41bf8a6606ec26181fd004a06a423785d90b8e1b0c0758ac900520fac00d83ed07de0fc42bd8aa911fa26dc2358569115241f20ddc1fd004a06a423785d90b8e1b0c07583ed07de0fc4936846b120230d40df853307da07f42ec85c70d860fc4936846f08d62b2495e81a9004a21f429483f10052006c0b59099007e163c61a878907da49b42358e810a9e03ac2b382010e0606ec29c889d11ee5964b2f9386840325440ab893283771e2402c83ed07de06ec381894d124e2b9c4a784812a9a199ca4e41bf87da07f42ec85c70d860fc4936846f08d600940d480eb186a0fbc4e08957155215ec4f181bb037d07f60d48c350d5e255c1f883ef01d6270455489e3037600942bd853309b2130423785d90b8e1b0c564802907d6006c1f681bf08d6305c28f8568837f255c02c83ed07de21f44e889db09122d8c2418481134e2494074876d079a08fc9fa893f1666319a012c1a90a6611bc2ec85c70d8630d401283eb07da0fbc1f881bf08d607f423682010d5e130426c89d1212a117c5b194e0840306a429985d90b8e1b0c0fe846d07e20804960446d81d60fbc1f889ed15122f82100c533035211bc2ec85c70d8606fc23581fd01d630d41f783f1040226dc554882084030fb41f78bfc83fb17642e386c3159200a41f5801b07e207f410084bb1246147c9ef4201959200a400d83f125824af426a851f213107f62ec85c70d862b24014801b07e2134c26084d91246147c84a41bf87da0fc40df84d3098249aa0dfc3ed07e207f20d4c1a90f3e06fa0fed26d097649da0dfc1a9040206fc416846f0bb2171c3618c3507d60fb41f783f11096268c4ef845f08ba155cb05963703fa192496089d708da220c410484b835208040df882d08de17642e386c3186a0fb41f8855d24ee4b04235890f1043247424b89c684030fac1f7845f01c621c20dfc1a901d630d435788b5138106a62998c350a9e15d40d486af098213644f581bf127e059460b884e837f2b241248b33283623ea0d4c5750a6611bc2ec85c70d8630d456483ed07de0fc410092bd24da11ac0d481bf0a5e137444189ab13a2272c45c8934837f00fc1f88ac9257a07540c481bf03623d2a0dfc3ed07e249b403081bf1fe6116c96285ed023624120dfc0b1022a37ba0d4c53307da17642e386c307e208049368e8115924af40ea856f0aea153c23783eb07de42640ff8ff308c202c401d8649037e06240d48f4b022a01846f742018ade15d4299846f0bb2171c3618c350986080448c8497109508062ba854f07d60fb41f7846b1c5641f40ff820108c219244c1846d88da016429a8497104226844f589db0f1e4e9c429482180b22b241f683f10f12596447f88f7116222dc3648af10916502c48d897f271227643da89b28a672084299856f0a66208423785d90b8e1b0c61a83eb07da0fc448686af13c624bc90e846b109d24be357854f07da0fbc1f884c5092e276c441857718522742486c5d90b8e1b0c1f583f12492208429983ef07da489448c8497186a15d4425c90d10962472486cc35121a24764e889ab138a272c45c8a7b126924361f683ef07e2243248cc3ed07de0fc44e3884b121b220c4f04533904211bc2ec85c70d860fac1f683ef07e220b448688b524aa48949248533138e243e4259628916b071461a86af076e5594438c79f124a58a459089ea904311bc2ec85c70d8630d41f583ed07de0fc443888b5121a243c3578957104215649219221092e11ac4ed888313a1243e1f583f124aa492429989510ac62082486c5d90b8e1b0c0758c3507d627044dd86af0aae495245ac5d90b8e1b0c0758c3507d60fb41f783f11552294c4e089b70d5e4892438c5d90b8e1b0c0758c35159200a41f5801b07de0fc4438924924821abc4e08957155215ec294816b127e055c83448718bb2171c36180eb07d60fb41f783f110e2489445a89018af62aa44db88fd909626fa45acac907d617642e386c310e2493c1f783ed244a03ac61a80290036159c43e88fd092e2544294816b116a24ca47ecac907d6493c2ec80290b8e17542e7801b129e14a40b58937116b055c839487d87da0fbc1f884dd110613ec4d589d1129a166c49a487188de17642e386c301d630d4014801b07da0fbc1f886af098a270455489e30af6125c4ed888309f627440b58c2888df17642e386c301d630d401483eb00360fbc1f8846f245248cc35784bd098a270443890651552278c24b89db0aee302c2bd4577959215d40b289eb127e214c1248bd688df17642e386c307de0fc445a887d251e12ec438856f0bb2171c36183f107de21f494784bb10e222d42ba85d90b8e1b0c1f7887d116a0fc494784bb10e2130c84381ff07da49847278ac9252a0fac2308649035606fe02c8c3507da0fbc1f8852f0f6a220c0df87890aee2bc44ef846f139515de61a87890aee24c44d782492cb24fdc47d4577986a1e2402c80eb0d9222e449a893308df11bc2bb965891731b244c841bf959227ac49f89b50f1e09240df487d916a17642e386c3186a2b241f683ef07e21abc35884d3167a130426c887124ba42042ba887d02ca) (ReplayFast.packedGroup 6 0x8523f3d52502de0a243f395ae92332a6c53a83a514ed245e32c865f0bbd245632d86630d9d1afe00a801d018e029c0d695bc8d6f1afc35b85de8a1f143cb0a4489a1364b7c83643ef922a0fbc24449058ade071c4824913951e2a442848b8680eb01d46e9471983a21c64aae84ad0735244647f8206921f0ec49c4490d8196191c16e4909862a00aa482c253279519a607f802a8c5309348ad462781c618fa0ccc06102360662308d5db080d0b9e33482e68b5b55742288aa8871b18a42d68626842b1844a4241a9842a06a200dc01b0719036e00d80da86ef006c1bb4903803653f2221c01b08851c4600d87108397006c0e544f5803613d2038c01b00e1240600d963c91ff006ca5b46cf80361b3a47ec01b2cad23de00d937a82ef006c0bb48ed80364d620aac01b02a9239e00d8de091a3006c72648b78036556a45ac01b26bd22c600d93a49153006ca19489d80364fb243fc01b264921f600d890890e3006c9b3485380364bca427c01b25e900ae00d802a8bbf006c2ef425d84ba584a10dc3a92642521c10d484b80360264542812a907f159c4734835826a1a3c41a45498a921bda416c22d169920863c680bc8aef090c2bb46ad84861ab23dbc78f2c651a863d287b684030724100453f8d4214fa3cfc70d2c4917fe2fa85fe8ec702fca89405980b233923aec0591bc51cd602c8c528e670164731472f80b23972380c0591b5d1bbe02c8d968d63016469446ab80b2325a333c0591cd1176602c8e328baf016472a45d580b239b22e7c0591c1d172602c8e588b8f006c17183e1281915de3c58be28ad30edc5ef45358b0651f206cc79101b114cea128ac28a3f4c34ab244fb81ee4c52273c1b1014d064e28b9545032622b2244c3e105fe25f2236c5a904420d4a1fec3fd08da09bc13882c907c2028c17f891487fb0ff44be447180b2372a237c96b13860bec1f0446d87fa10ae75783e087fb0fbc9c4898e87df0d9c1f743f184aa52c21f7ceb307c10fb60b8878b0d8e3e44a9b87271a850fae3b694bc87c325c418cc98f04e209cc9984215842a23b210cc6cd04310bf62e485d70cc909de0ab8abe84371cd43ae873284030c641cf41938d9205bc3f4883911d6064ca8886eb02a6552a0f8c5f503e107f61cd83970c8a34320dfc5b311a106ee30685e9056218920dac77b0eda1bfa0b9d40712062bd459a416d8ab2158c2af8c1880533ee48fd81db20a9008617e96408037264c01481b50036245c380401b837e05b44c9801b037605cc01085cf054e501417d89748377006c3ce81b5283e244a0dac01b02e70dac4bf416d80360fac1f6816d0a5a107a0b6c021037e173c153816d12da258413b83cb00362b241f692f1280a258c4af858501de05cc0dd90ed12ca24a44b481710d9a54dc12487e50fd222443e488ad187e06d4ae2896715f625ba0b6c07b02d906fe1ad801a83531b3461f41739506006a0b6c3eb07da108a075c7750ea900a6b3b801a804b1e2c2cc401b87e20fbc0758aa903fa05cc0df8249186a1e3c2bf818902da0094564802907d6006c1f6820102d62b9c4a881a911f622b43f4883911d61bbc37594070a5e1ed44a4816f2a8605e448882b7122e2502100c0eb004a0a741848173037e30d4564818501d6009438787d712f10616124878f0d9205bc0c240eb83fa05cc0df8249186a1e3c0c4816d004a03ac56483ed07e2252c100895d0af226ec2a888fb115a1fa4475819302a621fc29783c309ba24ac10d85010d921dac3b987630dd508060b980eb02de05c410d41fd986a06fc3c7817307d60fb4a5f94ae837f05b46204173804a05cca39893c82e705cc0ddc3eb07da028421141a9835215442af8950835325542ac89de82e705cc012871d165e24f20b9c17314f6247c1b4897f06020db44b2417389ba05b4552852f07d60fb40d8842282db05b4012c1a9004a05cc0dd89ea804b06a40fe895702e627ac0df80250bb2171c361802907d6006c27d893f02d6055c6158c1683fb05cc0d48aed13d506a661a86af0f1205cc0df8585004a17642e386c315920fb41f781a913462bc43d988e92512499c2388ba483532a9428d8529035105ce1f683f10b1e05cc3da83590a5e2a920b9cac9186a00940b9855d0b2a22b447589790d921eca0b9c173186a2b2401283f107de03ac4e08aa913c615445ea859482e730d43c7858f037e161401280eb15920fac1f683ef07e21abc35886ab1382268455489e30aa2165445688b1112a1cbc2158173136a0f2c61f89db03fa130429a921b08e222ea0fec3f107de03ac4e08aa9037e00942ec85c70d8630d49508c2d0af615dc60b417387e20fbc4e08aa913c62b241f083ed0f6a0c3c4ed849724c6139c8dd83fd02e620d20dfc1bf004a17642e386c301d630d456483eb07de0fc40fe923f254a4ab425d84c3256630ac100878908da26dc4e58aa90b2a271c2bd88ab03fe236423086492cb111b61f683ef07e2220c74e420187da0fbc1f889c113a22aa444189e3092e276a0fecc350d5e213a0dfcc3503762bb443e41bb907e06a601280eb186a00a400d83ef07e206a435789c113b624fc5548aed13c605ac9f08956835300942ec85c70d8600a41f5801b07e248fc95284c3097630ac959857502d500962ec85c70d8630d42378533035200940fe81bb098606fc2b3820108d6)) (q (ReplayFast.packedGroup 6 0x8cc37d8d2b001108ce09381b301123a6c1578cbc83670cac11981bb01120cac11b8947190e379408a84010bd206ca11bc237190e32cc20b8401191a0af440094a12c1108de2108dff082e100471482371cd51086a118809118610042db82bd2c0d0cae0dd833f085a30bc1958c430892313c4a3874118d50cae19581bb001230ba195c4d9098631bc6ca8c56855f130c6978d951a550a4e2fa82b926b508ce13f8400844f0cfc228842c83770cfc2168457024e162c2c684010846503c778845b1606089c6bc81ba844f16dc0938c371a2634620ddc5b7067e10b462182bd10022024461960708b637fa0d9c1271886346419593cc811302240d98ded024e34d419f842d0376328411384491c79089e19f842d0e82115474841bb83660a4c6f641b398b6049c69a83f308420fec71182af1af10226044858918de089c0938c370dc2100440a84b30b6e06ec6b088cb008220440d98c42844f08cc2c3858b044e350455a45898b12134461945899b0a12dc62b41b3824e30dc19f842d08ae1154617942318d502260448589024e08cc2c3858b044e2ad40d9836d067224fc6a582bd08011626354833f085a1ddc3b785870b121a04198877d02ca15ec3a98455023d1df604485870b162ad2340c0890466161c2c5822703662ad2044c681024e02246a58d95067234bc25c85be81130cfc2168089067209ac224845708aa394c65c87411d7502263b7877d0b7e063c04486fe8d031dbc3be86a90dfd16e66978d8519790a4e19f8457085909ae6ad826b1c0a341425a8d851d0909ae6ad84cd096e33646c28de8846f04540c8422f8066323a044c401102a02244004127866e049c1558125045e10042f385b71a26252a117c22f067e10b422a8127058208dc3c082f70ede089c3408367025a4eba117c127080216dc16085b9024a0aac19a833f085a1e043bb822f126e310c1958337065e0c8c6d5839b026a09ac2278ddf05262a9c6c6429387ce09a405b829284d7370c70287810eee1dbc34095a11bfd049e19b88a3024e0cd413548a39146049c200833f085a1e043bb876f0b1a115c19783371bfe370c62187531c0a1c94228867f1bca377c5a289491801228e09288a3066e0fcc19a858b0b124db42e284a909b24f6a451c127066a0cdc135c32f067e10b43bb876f0b0e089c117858914ad049e19a8125065e4f4c19f842d08aa049c1f18cd1126e089c11782050bf6162422784010b0e15ec3a494e7050e215c1918d2d002a228c6c98df904d60cac4a5c4d918dd09ae3d5826b04da360a093c227045e08142c6833f085a113c200823719a2370c6218ddf03b2049c6f281151406282c4a4c2b708d630ea4a3c33f08aa10b24a2c3e307ca37620ccc2bf033102269ab8088925f17dc49740898066017c15780889283008c16f493f8b0e162c49ecb3713922d0249cc2f7275d24de49b803f006a30ca49bccd90062310a49ac2b9167d24ce26f935c925f18f43a586649257045434b4929864a1a9a492c367275d1a2e4618d0e8aa728545068553141d12ce2008815066e0a246ac82b7186d0cfe259868b097e1ddc492876f0a9e24a43ab833f0b7d1a2e3bb89250ede153c4948757096636543458de909aa24aa345c4b31b2a249434587770ede153c494875712570cfc674468b89661a2c4978d95184e107462b8e57125632742268e3908d6105c70a492b846e161c1138589019e076c08a8127141e154450649298d1624bc2598d95125224ac6f484590896327471c8e5708d638540048417184d24ae2598d95125213542638ce919fe39ca494c4bf19c612ce492854f0eee1dbc2c585890b1a1d44259963f0896008c25589291d0a12ec7024929897a24a2492c68b0b0e16240b689250aa2155c58749258b12161c0b68b090aba2c12259c68b124a24ac259892e926315442ab8559161e1984585492f925e1564498492b9ca612f449549318b0e16242c68af70abe2fc2259c46b126212f425984bb1c5e3a5420b8e04925738e46c2892a926324c426484d3125636147398e15082e37a2498ce85140238ba497c5870b12163457c855115ed24964928e571b0a39bc495c4d70b7d249625e8e6e8d172494199868b125d04de2c58589026204dc2558e848d17153c11782271256081c2c585890b7e135c25f84d51d0a381475b84a91402113422c841d1b7a1a2c7178e531cde3aec637826d07ca0184200863108d6178c2db8610925f24ac6328e0d1a09228e2c58589026212ac451492b86622492494c4d31bd1249e2ae855117292496117854f044e08244938929125639840a985890aba15442828743157624943c78793183a0dac5ed492b9256161c2c58589170e125c5c7492b9252153c113822f0412361472b4929924e153c113822f041236140a9820b2aca24a44958dcf125e161c2c48c190e4e0ce4742492f8b0e155c6108e4908b237a42698ce31d0924ae493822f0a9e5594113820b041224a449581530b0e16242ab84bd09763054724845919c63812495c5870b1616246078497183124a62a885890b1a24a42458cec9253157453349278a9e089c117820904161ddc3b7875708b21ddc3b781530012338c61c8cd0924b05c45ff432b80be018419549238d4e177a346c68d0d1e37a475b8daa923f14449f4491d895e1a64384875492370f442c387990e1e) (q (ReplayFast.packedGroup 6 0x88cb0d85cb065926de19782c8936b1b5c11349b3ac222f3cb36406f80de0a9a45ac01d11691b3e367842293630c841a946cf884e14845b643e18ce20b8c1f083d50f3a1b3c1134243848608fc51149af888650424d6c0610c164e4a4d5c4d509bd26a626f84d927bd269e0a8802a934b0c541cf49a386420e7a31cc6390e26177a45ac0131169229645286d90bbd2686208861a8e0f50dc08d81130e0d267e252852e89df13bc0ff499d8e36089a38bc53308450c7618e839f0e2e177a232d3ab08c919ce38886728b1b174c2c6499b8a7a4cea4cac4c309b23fca4c9cf651eee13047b647478e8e089a4c8c15111d9262e5c1852e930f07ec2d082649307547499d450d8a1a11824c0d3ab08c525fe1f4815092fb2c542ae8b0c8db7133c26884cb24a91b5e36d86d70bbd25e638889758396152a4b8c4f1281d25be28a87b292db1bcc37c822692d72a9c17949698c7a177a4b3cfd31eca135c7e6496582a2171a13bca09149a09dc5254963871e089a4b0c22b0462171ca64937092bf1cec3a282268deb1bd437e822692bb0cc442149579a1a170c9b64955857e1f4211ac91b2c2108961128235025925460618102929f046c4ca494d884613cc21344ed89da1b7a4a5cd0b0c7d25164a28fb892931c3c48542d9817e07f416c4947aa0e042a4a2c11702263c6a49fc22b044623f4102493b8bf633e249bc617127524ae08d8f9c92171af4483c7950ea522d600f8900914705bc126851722b2550a442c22b04460822421c453263624b454680dd01c2108c2138077281e00ac275831502a10dde1ea8376902b09940ff43ff87fe245a1bbc5f706ee0cfc3324187830e07fa19fc73f067d1ffe70f877d08451f462f38a54833f06b40cf84008f73023ca4547858bce52e23c0c25f02551df61ab8d068eef017c3068ca88edf08dc154475f828600aa3a0c8710ea1190e388864287a30f4418a8401005512c600f84b08de3089411a812a8d7f22dc066802a8a8b1c442a24279ab9209e234fc3af10861f421a3c11700720d1c01c8c948c87190c2234395872a0b7a34ec633130d1a3694f91bd231247e440f92808d031c442a5467f82564c340a888b68cdb09a401541cd839a18460e4802a8beb0ae46bc45d1805e4d4a2dfc5a50b460884ab7417d82fa05422dcc453113516de69b8efe8b1b4f5c31e84608b1717e400d407380e601bc0ff4589806a24aa246c46b0919161e3068a4089bf137c2c3909909a641a22c3c4bb097a41ca26fd307214d04060809376896b1454a3544b3818e07fa03ad3992c0900260048074893b0024a6542158012085223bc0090d7d07e600481f882bb00240ae4435801211da06dc00901b5068600481a0885f00243af442d801222120c1c009030510860049338880300244c543e980121a7219fc0092cb50cb600492e28657002469042af80121a7a135c009116909a6004953084730024a544069801201a20f6c00903d908de00493b884670024483413f801204fa113c0090f0907fe0048238826f055c336412788d6018475884908113003400280d2801308cc0048088824b16cc21a40898466049c1f98089026e31d46c28db31aaa328465c849d0dc2100409288150b6e519463c4137844e08cc09b812707c6022419f842d080216fc09285e703fe116c135963b02860abc69285b91a8a344411b8693083609a468f42af99ba049a135c2330b7e069c04442378466049c2dc84b51a6908ce2008233056a1bc2119c127007e08cca738400846721644618127080216dc2f38622826f04dc72d81270466395c6ca8d851cde13646734233811208cc2e88e6e8467130409341bb8a06107a0d9c3a9285d04de09383f304d612d46ca8e56824f0cfc21681bb08aa0cac0dd808908320cfc2168457089208dc09b8e191d22328471e812708d634d4640886d10c606cc5608d7083671bb40444137826e12dc09b823703760cfc2168449011210640d987810ede162c2c68e2f1ca6137c235867f17d504de11b81bb067e10b42248457011210640d982331c5e3aec65c8e531d0a0f9423580b11b0a3adc6408d051b7a04dc43a803704da10040088065085d08ce1198d8509a216fa119c1bb067e10b42248457011239fc71c8c9d0e8234bc11986ed1ad508de0dd832b036639bc72d82af046e395a195c1bb083a0222157c1b3096e39ba11bc0891b0a107467384d11cb506ee19f842d0376116c64384010b6e08dc1578a411a310abe0dd95c3011108de0448237058e346211bc33f085a06ec22d8c87080216dc52041bb9bca06cc702868d037637b4044841b128a376411b8ddf1bfe17ac134c63108d61e043b7858d080219fc2db89cd0ffe18443dc800b086908de04481bb1bda106c4a281b31c0a1a3419f842d27d6113c6c68dff0c6610042db832d17dd06ee13581b3836602242e88ded0672356c66c41b3867e10b46ca8089083a106422b84550892100440a8e490b6e09a40d98009006e08cc0dd8e191d2238f472d80650c62178c058846b07d108ce044807b1d5a38e472b8e7f294611ac48588648377022419f842d1b2a107420c845708aa112472481b3097200220d9c58b0b1a32846498c99193a2fe464641279d2238f43a08ca08113049c0d980890466346420084171a3e06ec63c8c37128e1a546a242338376049c0d98c790112) (ReplayFast.packedGroup 6 0x2d5c5b28adf170a2e540b78b228d432df45688b670aef0e9c2bb462796562c745928ac716361e34a3044018d06501425381292a320894a208a8d125a04b420080e901e6189c16489b706de0c8c1b388ed066a0e740a886830bf609bc0948453019e51044968e1f01c6116c16b84270a9613acab885030d0619244cc899f00e21e1c3508b9b15b208041098b8e8d431ef45ae86a116b62df45688b7507962d0a350c3c7017a2b7c43b8b94817b54f4acb80bd159d189e09680f328ba1a0c0948177162e189c3ce86cf0d0d129e350825f04c2094c34184a706b619840bb80a30211129e03d80a3094d1ef65458a972b2e29ca253c17715022c641bd816f094d1a8634186610d420d6c0518177165605dc5948a8112b25734a20868306aa2c742b48b250f46454c03882310f7915a60bb85172b2e2b1c07185690b4e2c6a350d40501461a82379d0d7220e440c865881f21c91a860bb8b170c4e05dc5408b1902de01ec253462782ee0dec31386a1163d189e0bb8a81163205bc1e68b2906f61b24487952b294e2c6c5958ac70e0a1e2411e81b90fe1129e341817721da2c9412485132a6e1fa445695c50cc22caa152c25928ea5162100ca8516ed05de1528177282e08041559351054a0b5a100c2a50556080477842a5814205da039c073054905dea39808f02ed0d4e478812b06a603c413a8311005512967a682b922390fb6297857b09461ed21cfc6bf14ae249c53a42fb857e0aec77b42018d064f4c094417782ee080416bce1f0845080615581770d0604a49e98ef10266522c55d834d11ea24b4a209351082e50c47128df912ba0e6a0bbc683094a5934a4588f50556570c3438aeb288201ec55f8abb07a604140488099073e129c14f861905ae048c09084532a32038c0bb845901ba08040ff8999083e00ac281814d0f6a0bec4f582bb13b50b5e30c8abb01221a0c2e68abf0556570ca2088f10c4e0fb420e8455089659bca72950905ad0fb620f88f505561a0cae18aeb10a6524c28c89ae85f72b949ea82fb15162df41f68b728c4f4c34048825312f2189c379856f279e53a420f44a78c362684560439f8132024434184a52c9a522c47a86870f0e2baca208abb138a0a7c30c89a515760264048944111ea07341d08683157e0aac03d88f1094e0f14187839f121a205c20e84552cde278453f86bf2876249c5064817878a23d40e69441073e24341d08abf083e117c281854f0d7f295c9b08a74894f2afc55d83d301b622dca728a5702c226f42a793612c1d1296b26948b11ea2afc34394410d062aec15580990d7e515ca18849913a612945258a5d0556515ca1886831576510404c849913a6292c6fc80232756129c47a809107a603d406d8abf2b86573440b841d08aa539434082d782da0b5c9634817ab86117c504841f102e214e1c594e8902f05aca49471b8e362a2a253c89b29ea205c454839a894b026404883d328ae03d406d8683093250c44e986870f0e522c03d964d07420f14169802b10a62724ae6801b094e1294a728a5702da29fc9b08a0d96ee2a442878b8691eb0aac21546bf8d0602640488aeb1576573435f81230242037450646bf91e24c343de89d706a6177c47a83110c761afa560c41b156a50524e2c3d3136208c44e288f0845b071c1164abf86b62aee54d808f0556522c1bd4aa98e1e37e217dc2fb07ae0aacb0b959715952a962fd897a9537023cafe43a995ba0ea45d04a8f8746376a25ac23d09692a260dc8ae0950b580c5cd4a8395aa0ea45c6416982c205a4015482d8f221e345d0471b952e0ea4539422d845a20b40e2871a94ff2dec54a8add0a3a2e824f0c9e106f5059e0b38b990a0e2e1a0b3c5110a0a2e2a0afc16702be00aa0e6c8ff039929ee406823694ef422c88492ab1ae64a0253acb9b15222e644718ad894af2ddc5bd8a8b27822df252ac557171d29362f2877694970e6c16988a89413106c30c940f0a56177c250857a93b7431487290e113b6438a4f5d1e922ee47f44ed91f292f30ff4105820d008a23fa498c411082625e22a3c1cb0a8d05b6498816d141227aa507d48d0a5d234611480cd10a51bce1fe845511a105ce1a184ad02e51ade37986b6872717dc361431f8726052c18f4a0d87a6214c01581ff02960d4a505c3432a520c7a504c55d161128060718d0b137927be050852d084d1ade0ae86b693db04fc0b5418780d2061a4f5c93102da2c12482c90507891b6636c89a093cb19c4a9a49c590a6036c71283c5061e27124f1c3c5061e0e7a3bbc2b70eed278671a8ab4839b07341e249df8b82173436140c98192072c22349db88d612447528d7693b318d405b846b2be6528a4ebc30f06a5274e06382df05ba072433889008cbb246453f45b98b721a0a32bc6570cba21c44da49d1876237e24e7c16f2b96550a4bfd23f2896419a157c2af12fd268e4d183c4939b39ec5bf83ba93971b6c85349c986420cc40a8471b82ba1c6a4e3c6630cb61b5a4d2d51901ba038c01583c5039226924e2c3d3045208c447880db2a322712100d51901ba08024e2c39f0789270e21f93148d9f11643674905920a1c6a4e0c073054101d61e783dd044e0ec403a49bf925a01ca3a3c747059126f612982069377023c3d48226865b08dc1964201840200aa131c6c904c51d1e68384228e7b1cf43a349b998f6)))) (q (q (ReplayFast.packedGroup 6 0xd4c3ff4069ab8601a203ad24b1ada4472034c42b011e001c18d825f025623c4a9581872c220bf42ee83552b02026445b857700d21e9c9c8883f0a360cc403a82af0dbd01a618d842b0bba0d54ac08007030e54ac17e9611011e02642bb825f025622dc07883cf261a01a447883dd07be1dac4d78d9f0a5e2dbc1a144a389ee2b1a1eec8f1261a54acb08835506620f74251807513920abc27645778bba097c09580f12a2a4c34a95937d083e17e4225845529ca1a042b59415124e2c9227bcb25165615dc58d442bab860c6c21584f6902748dc6b6910889332bf4512442b8ffe27449c88355030e5454047842b2c224ef4a7c849888571ffc4e8879b0856204a24cc07b277a047424c48a591620bda23ec06508f9226e480876d0eea3c1227bc31b06aa061c60f808f13664c641df879b297912668ab94de88571e6c3ff8aa904650c6eae1831a87db357c07a897286ef496426b92508637001c1bd83d309de0c6c0c383b312e6023c215806b06a20d3c20e849901ea0a7ca1a83771abe13dca498045261a036c1f6955f113513de047833112be33e44dd85c509ed0fb61f6845f019626ba1f6c3ed02d5128e4e484a30a5d15263ba85488f3b2964297450f8f22143a1a9d58300d6560407a82f486370c6c1bd879d04c2357c34485a500ce03d43b584550132107c9a883528f3b0c6c0c385b90092115405385a300d6019c3b682f7004119d600b93c88a3f483482c84d7240d0f8633a8d6d05990c6e1bd83d3030e0f841fe831b1b3e271c39f8737011e089a18dd5c307c20ff41bd83d3030e13bc18d89c7011e10d43ce930d0a3e557c4b99435113714646fc431b86f6061c3d4831b06f60f4c0c3815d0cca17e42dc479da9260eca1f0c37b030e0cc460883b306a21e7404783e08f3b1ea41e9815d0cca171404789bb12e613dca1a452b811e257a27bc38f120913be0c38c1087c30f4c4af831b86a20eca0c3c18715d6510434186590cbe027c3ff831b2a2a37e433883e12646522c11889d706f50c6e0c3933103a3027c047948b1455061e341809f0ffe13dca8a82e9030e001c9bb41878d060c6c227809f00d6029c02480172882560c57589e5044e1e743ff84f72a2a0ba46fc948b2c9a4f8cb1f81d10a56557420f889b053e101413284ef030d226eb1f889b0d450c6e04f806b014e0124a20958315d62794113879d0ffe1a0c27b951505d237e4a45964d27c6570c32c86610cbe0fbc22f9315114a107c18d837a90a70884102431b8f3a1984429829f0d460c6c353852f094215ec1db83428b170c642c54137847a04da35ac7890d69006e18c801a89eb0ff427a46d1847a1b42481c2e913710b863c882e08ae300ec2b8487daaf6240a389c31910f91a163898684921f1e3c48f46a3921e245a18fc6a3063d243e04f83ee91eb027404a80a307de00aa476c28914f51a5e01a86968fe30f343f848e387962632454c1c92ca91b460b886d0914b4bbc3eb8a0889ef027c4f2948b09ee509451544f78d0613dc227809f00d6029c1fc89e50d0e1e74a45964d28821ffcb1f852b083e28ac1bd809f07de509c14f822b122e152444dc4a10a5d14ae04f83ef0c32503c29584a1122d21e698d935089ef027c03580a707f2117c4f286870f3a522cb2686830cc25104ae18879083628aca13822b044613dc429953f2b7513de281854f27c613dc1d0820511360dea27bca5709ee586244dc9e3292521e604f806b014e0fe42dc44f7860213da321c44f0c861522416c89d0c35205e1bf88348ad7463c9379161254e2764948406da2ae2f3403685ff0ad51ffe00a937287530ea45bd46db95062dca263c4c70ffd0b3640b86db0599205e925924f09ae41aa23bc0c308ed1ffe26689ca8f7b58b47a74779a1ca0aec8fe46f1897e26ac924452b883614aa367cf21057e483a350d4292b5e265a0a5c14b03fd1a1618b83988c4f3254a56933c8b73001c20f440980be18342044569862a0e5a253c78d13cd10062c2816f0f121b2411e870515110ffe1c8834285af0b5c790439f9a0e0b221cec84f09f9009e0138b7e865b4f7c4d493fb09bd0abe378930d055d0b5e90790e908fe479a152c2b9224908dea868178817b2294113409f817a027c11b82c506c6457c07a8400846f02f404f80a1054a186416b41778512203403589be813f02f4144880d013e1e9412f8177058a0d74a0f892d28820cb20bbc25f0f4a02f4a0f8236813f02f404f947302ed027e13086850f4657a411b82c50d0621e404f423785122034a0e9441046d05de05e8271073a05dc1628683025224b4a2084a728623bcc14c845914ba109c21185030b72114ca0784eb0a9a0e7c1d083fe894f02f416287fe8803341c16b4177817a0e740bb8a81163a2ca40848b2504a605dc59594410ad10e763ce835b06de59dc3bc40bda8e602f41b4839d017a05dc1ac836d16322cac0bb8b29163a02f4b0e8b25049e1f1a1cec0bd0d06587c22c89ee84271ef454840bda8e602f4109817706b60d541ab8b29163a2a0459588e3158d084e2539520817b51cc05e4211879a05bc0dc882d0d921c143f840bd894e50140bb8129125a1a0ca2080cf2a321924200823b04be098412989a3073a189c1b784531136387c22d854b0426084405e421396ee2e6c56c8201171e20b410940bd8f7a1a841e3882d017a) (q (ReplayFast.packedGroup 6 0x12ca37fc01710e51be653c964c8de315745bb83a5150a2d245b440258f162ecc012448b95b228142458ad28da7571c46946cd8492064a35bca23143a28a44508a1a8cff08c4468467b89162c7a0dfc3f5037e1f4233ac3e90951193e3278a5b0a0e29aa32ec67110f9193e288850514bd18fe48c865d15460e8c54e414795d2051a31cc0512a0916362c681288c234dfc4b94239a7ae08e49d545ad8f464d522c6c2610b4a115c213417b82f638d4b3782a683a7007400f81d3001115de072802a8a57196c2ef42f984560be227ecd8f0ade2e4a263c879281d12762ad8a60891303d4b0d446f82aa1202200cf7903b2401a1e6c39907360b4c3084147828e2f0c1d38be486c302c48c34353a5be0d4c2658bae86a74b7c5df8488859b131c166434f80ea2eb46b68b4681e3174c078434da8564fca18dd2391ada442a135c04503ee07bc24e42699ada08ce88384c1222107ee950918b2506207c8df41cda34e4904915881f22fd048e0918fcd03ba3d920a3cae915e5048e0ef81d920d9048633d8b6c81b7122c5b840a78452214a048d31b281d01a60fd81f303fd019e22d832c804301a41b580670042010e04f8b2d12e500860348021008601ac053812301221e841b083df04661d8c1a940918042010c03580a70242048c04f806912e6023c42580910042010c03580a702460484ac1814704d204fc04f8973011e4c6471286fb069a1bd40be951328020d0a048c021008601ac053809f12e6023c7128007083e0484091884b00d2560c1348b3b027e4c64876893706b64ef49ba85cb05be07242d680911226084c5c48adb16c22e443668099892e1b42048c3b72b8101a60488069083a0264033937d013e4e7c18d409180d2107404c937d079e008403381210122010c03d81cd04e2027c06d94d4839b1774ac0409980ce027c1d995830042019c09081230122027c034841d0832010c03d8973011e212c0a38269013e25cc047943504d611bc1bd8e3501b605f40e4809880d300840338007083e04840918091008601a41fe81cd06f60f3c27e41cd811e008403381210246024404f804300f60f4c1aa80db076625cc1a7884b03fe09a40e481cd013101a60108067000e023c4ad81210246024404f804300d20dec2ee952b07620ef45a98a9316c22e7456d8b6b173e2e041e6840089fb4e441ef876b01ba00ac134814b0a5d01a604f835500d20eca0a5c84f09fa106c2804147828e052a0e6d33308361ed2034c3d304e20d3c49b81ff03960734047852b07721cf422e93ab26324d44a2b85cb0b19019e2bb80210086029c033806b0cea1ffc021810b00d255440e8458d88ba121c04d45778042010c053806700d6137e608932314550cb619684df09ae1bc21a6c08f0dea0d3498c450d8bee057439b866486ef29f48844237ab0e08dc1bb4509811e50d44b944f78a7a12aa277d0b71af24502276d23f1af24442215c6390d4d0ffe0ca82491a850fb63bd84fb15310e56322864112d90d363228394846f561c6d684d525a9083e1e989b4840747ec7f481d9211906d6327951c830f3fd40ec909a825748d425e923e81334b84215408d8b96170c2c6406d8e52077cb234069811e240460f402180421074003806d06d601a40c3808d06620c94107408d80d2061c03680210df60dac1ad808f12e630441ea943514d21bd4a0082030c8a544c1ff82de8043061c036836b08de001c01086bd06660ce460880990b720124046930d046e18fc1098b79173e147456d402180da0dac1ad85b9036a05e40c38049004243b40954237846e2acc55e42378a122ea2095c18700f625cc07a8a69025608cc5cb8a9304a61e1c3fc408d8da6023454f88f10ffd05e63b987690dfd02669c883ec80db0264024806d07fa061c03d939f011e13b41ea88b5014e177407a837b1abe036c5cb8b7915262b6c3c994ae8133001c0368069030e01ec04c8325041e0d549c884670a9e107c2818b61172e2e74549817904922fea107c08f12e63044a8e8461041e50d204cc06d07fa01a40c3809906aa4e4411b9401008e0c8c2778c1f271a4c34478825f0c7e13dc33f423780da01a404c939106aa061c03d834d06122d845cb8b9d152608dca88434da722061c03d83430d522d845cb8b9d15261b240b78bc08133023c003818706f625cc1d98c112a3a50d41a6846101324c341ee80cb02fa240227bc50d08cd13be2ee87ff0cea171c44d9476841f4eac220933a80db083c197818700da13b620e897306aa4df4ac0831ba9ca5054593406d841e0ccc1978187183e25cc1aa83bd077e0ec4ac08007030e1e04074841f0a062d845938b9d15262b6c5cf8b6b079601b40b7878917d9083e1d0818700f60c6c2ee837b000e083c20e8e3508572de45ce8a930a1e2e22107c007063617740488069030e547410743dd88c2266c233420f81ea357c1ea83b3011e24dca1a846108ce4eac99d873d0f52083a18dc7ff0cea0c6c024808f12010c6e003818709de0d541de83bf07622b6c5ce94f5083e140c5938b9f14762a4c5b58b6117021e24076823f079206e4aea816f0b0a1fb2010c7ff0cea240401042fda3b235b487342af8df21ada078c5c50cc901a6034808f030e0d6c1b58c1112e629a49de96110d7a1e540358937277a1864ac082330dfe5474387870d0e72107422f86f72756) (ReplayFast.packedGroup 6 0x6e053809b00360d9c9e9401b813617ec0be8639041a08142bc961101e2006c60f409b814e095429783ef02fa026c22d845901ca037c0e0802b08260084211409b82fa029c12a83cf0a5e075428183ef06aa026c2fc8455083a105c1fc844b07e24eb410692e725d207044dd8079123a054c1929439003a0a242808df90ed606f4151883f05c618ac4dc811d0de607b476582bd1fd507b60f680af06c107b601c80d70f961f4c987880f059e0a048c6409b814e14bc0be835504aa0f3c1f781ed2a360fc410692e725d2117c0e089bb0416247431d84130c2e026a0f6c3ef0af203c44d581ef11fa307a0bec367014d058620984eb11fe00ac188816102f9029e608852f07de029c22d845901ca037c42781ed066a0c8c16382030846087c20984eb132107b606f845b03da0b1447a816103820d0c111831528ee4eba0f6c45908b60fbc07280df109e0b24211877d09d607b419640a78a5e08cc2fd833506460b1c1068205014e113c22a8579084603c43d4893b104a104c27584f1045a03344c8423384661074162809d0ff2083422f81610d7623d23fcc56f0ff20584047887d275d1fe61a18eff08f908ce11987f908aa105c22592e7090604723fcc233063714bc211840b023908ce119951b041a058418d841d058a23d422f86bb819625649d7431b846608340b081532a360d5c155852f09ba075428183ef0636105c1648289275e0a5c4dd802b047602a44df954f04f23fac7eb89c11d9509e601c827886371aec3fc831a84670aac29783ef08aa15e4492893f04660b145e9423383aa108c27582329383342440041ed87aa0fbc47e81ec937f27d451689cf147926f6b0880f1003524769e780f10f3624724bfd1d71af243921a6c34d0f6a50dc6bc811512fd26ee47f820a910f27ec2299611017e5464085931b27291a16162861a8c2f221c2434209a756032c486955d2c7e00ac207951c84070834072820911fe104c21140298052080a14dc11b022e3b3a135c28905360a6448241ef84d625340f7416389761a1430b81629373285c5948a81163209144e749b7811e25ac9d749b5973a145454949af8c7a2f1ca4749abaa66282a4d4c2c5084d0e461c88226934b0c5443e422f869a08bca1b42ed85da586a27ac09309e926863b5883e8da3280c5108a19144e27cc50f84970d921b424cdd193140e29241d18a14932f3c7408a8fba932b47ec90084bd23ed19de5c985b7068510362068677090103360e180cc92bf27a47e2495187d6135c25e90888c9f0c043274913a6364d44489491fa1d23efc90991f10be60d1a480c4b909a24812014c95f00511c361f592a1098a42321f5d091254a12fc95941c79b1e071c48042d78e1a3fba0a3c95107d630940a382d70966158c50943eb85920a2448f81b71e4e12cc1f5491f8236247c0db921723da0644877491f87d61abc31f89cf123d2546164828906a625447a38f41097a3cf21a9c14706a525464a8863f139e247c3578a0702263fba4a8c4b307d64802450d2a7255a12f494f45ff914217fc87f85e521f519b623b89510cd9264e6bc90eb175642c2468d1011ada486a2c3c22b090e032223ec7b5069a40942c3842c84d313bc27688d104d217948a790f324363f1c01c847c90a70dbc429498d869e121a13dc8a104f6201c0978bb71f460d1c8d1454d8d9205bc79f41cb839615321cec51917260e724bec02b069e270a344c2230d11028e05180a1004125e63cc942c87d71abc5628a450fce294204cca6514be284c04c89fe85e30bc41f582f292db046c08b8ebf1af23b124b2c11b27c908ce35d8d7904651aee79590f31f8e48fc2f981130d75257e0ee81df1ed525766bc901c8e271c4c1dd89598b8e0bc24a2c41309e91f464be855f0ac6308a152c2a5057e0aec77c42a5854a1f421cfc35d073d25067f481131e8124de9b882f681230244211491f97622ed41d18ae292331ba4359436585920d94683477d8efa4d421b1c2c906c6341a48bd02f209e417476d86e5203d244e241848101fe51c2482cbdd13fa2a84a688a4292034edc6c785cd0d01207e275940e8cd30bc4115823112c908161158223040911fe2e3931886a747f478d90e508fe478a1a7c0fb0cd103ae3b680ea85fb1db430d41bd8ed606f20e6c2fd103e35b40e641f786a60d3a0f7c1f703de07fa3e8c7d11df523c6066884e91a348ec95184c1256d08be11790248ceb13ac33a48b783b23fea450c5ff0be617a492c479da1de35e48f044bb8f3a12ec45b4617857a185a342d39d0f3a0af4342416382c6228245bd66921fd228692284bd24b11e76893966721f11a1696a925109824afa30bd4c71e5a12f479a46138f3a0dea17cc3fd0d0a0e5c45882f8863f004c63942a38546270415086130c2e0c7c2e6822d0026007c9e1412b863609a4095489ba24635e4927487988be11e437b431f8546270418f88ec8a8705342a148739af246ba25dc4d30976446a40fd113219e441440f90d890a70dc4010484ba24635b4927483f8ee61dec3bf80bc903b0d6401045b78b6e56623fccd6d09a644423f6ceff103a12ba3e8cd6d1e6110b6a8793f9212e130483743918c8a0e444a0842c8a9b1c442a647b593261e864ca95171fa51e563b886868f0300fc01a8eda8e7b21c43a9470d82263d1a259c945022e046c76140c38186))) (q (ReplayFast.packedGroup 6 0x3b6c82e82bd2015090e9069203098a4162119c37b08da184a0a8c8ff02a108b61598408828f0f4c0a3420b856a2152104c50305990616288818481ff03fca6241ff876a14920fcc22b120507be32082ec838f0d5c40e41c384ea1d7a0e0c27312d106f61f7809f131d06de22c884282bb17144e641478f2e195a0a0c27507a104fe01a89548267249c0a3412b862e0f3206fc01b01be008409980df003600840db85f908aa112c9cf8141037a4df409594e51b62285c51c8a050abe1292095c3cf041a4b9c1f88255078204fc98a815d01e212bc19294e5025506f606f8c10836f006c06f81958042109a0aed3ad0416070c6fc414797362e3c2ad8ad881bf0d9c07580df07f20b040ae40eb86ce03aa095c11d0d1903ae06f801b028d037e095801b036e11641fc844b032a0d9c06f89770b4a584407882230b164eba06fc0df172653949d7931b023a228206fc0df01d604720cac1b7089611642fc812b0556006c0ea8e0b25ce050498a94e5023a4a0488481951fcd06de1b3812b003606dc2d185a50eda088c4d48938836f0aac00d89a929ca00b601694f9275d026e04d897c832b02c413c416b838e17149db412b803611540b5812a828f051c141815c82d70b1c213415d811e4ebc17b82f310fa25ac11595231275051e9e8842682570d9c22a801b025615cc098c9b510962e743578b9e8257115422782ab0036539401680eba6364eba016c11d06ed006e00d802d0ae6555c608802d07de198c00d87990ae61d54438870901d6513c11181bd2aae04ac098814707de108c30c88a5275d04c620d93d10c3504ae01683ef0cc6006c3cc85730eaa21c40de80eb2aae04c40958147882e186c14c93ae8263106c342412b88461864164402d805a006c9c88c10805b006c9c8851b01e200b42fd893b05065814332863b026254240954131805a0a0c49d80f100364e4428d8567025712a419a8323058219a49d7402d80364e4428d83ef06ae070409893af005a025404e841d08360b14a8e894708be18ec064812b26761c649d5412b8cee256417980230a9100b600d851b272207049d79611005a11644438716805b006c28d9391038204c49d780f12c220d5c1558503005a17e420b83f90896162c67c96050cca08ac33b9509292e04ac0a98147216a27c4545412b83f206dc48f817d022e266a016c01b0a364e441f78131275e03c4b0883570556163c281845f0c7619942f082c908460a2414b8533281e4eac06584691b0e07fc2548153064a04ac0ae8769079a00b425d827d12da5a320aec5a9047625b44df4131838203c4b08801b0a360d5c36f82ab2722140c227859f0b42159c22a845b09524ebc17183d502ba07bc164807b012a027420d8209045a0d0c0a9851902d637e4098837d04d22e740ca879d132609ec86f41958e361b6c0ca86c70fca1fac44888ef2a9a25bc24b8b94845b0f541c8877505da212443f4209811e0bca0e0c3ef003603c4b08851b04ae15d49df951b03821db49d8822d10fa171c23f82c50b160824048422d80364e449d74219869a1b420f7cd7d012106de0db8a2f145a28d451f8219146d06de0db81ee83ff0d0c02b890883f300a41a983eb0d5e2b7a04dc40f1319006e04d83cf003617ec0ff879b06ce0a1c1ef83550646004c00a8223155637e417a81f883ff006c2fd809b12760d9cb08828700260d5415381f985e2307a0c9c46f09060eec1a7401b81360d540ff81f90042006c0c9422988464bbc7784193823a2e7456d8f4316322c945408243032507fe0fc809b06aa06d460f41fb88461df477841938f1e064a0fcc367013505fe7e38d791f0102ee91c8d792215026e04d8c10814f08a411888f08137026c22d801b014e17ec1c488a7028202ec062d319275d029e04d845308b2116c00d86ff2c760d0c19687ed06ae07e204dc01b0a5e029c2fd8283018a115420b844b01362e4c06f8141090204720a0c0eb1049026e14185fb07de0c8c160809b12761c4c9d740df80522b6a062c0a70a5e050406f80a70bf6117c31d8665037a03ac141852f003609941f7828502fe104c20884f3019221c43218755018a1dc40ff417f8bf6117c31d8665037a0a0c280817f02d60cb206fc0a70a5e037c0a0c4eb0281037e00d80a7089e0a0c2fd852f07de07ec209841109e2072c2bd832301bd07ee0538141858e108a053c52f0036029c11685f9083a105c1fc844b06ae05045c983431dfe07e6a1d95988283220c08e82c9051220341ab826507de2b6c482826b00521464192816b132a213c0a081f9063a07ec2af8bca845b14bc119842309d608b2119c3ef0036029c22f8357012a02741168b930cee0d0c065814f005508b629780a702564ebcb24811c83df265c25e895e82fb3dc47ff84c51fe1040e17b896b04564ed2053c01b089e14bc13283ef02fa0c7c28c8325014e027420d82c511ea110c427814b0282220c3b9877b0efe07fc1cd896b0205029e0538455063505f6053845506860c6c04e82c5011e4ebc4d2896a814f0d5c00d84550a5e1374155850307de13b44928b9d0d5e0b8c1ea81ed08460b240be841109d613c41448153064a037c05341ed8556106c16288d1103213ba0bec08f084613ac2788707086a28fa06fc65b0cc61ce449140a79332084c5ce89cf16c1026e32d866301d606f430d88711245) (q (ReplayFast.packedGroup 6 0x1be0048057058a029420f852f017601bc6cf874b0e7e1d249c885a9043e367c193874b276a26da037c0bb0012015c052841f0a5e0b1400d806f0e9e555c0a8406f8176002402b80a5083e006c16382c505560d9c1ab83312c2203c436f801b0a5e023c9d789b701ca0bcc1db859f110e0bc4037811702fd02ee0048057014a02ec20f416d8662037a0a8c3b9136d03ae5dc86a081cb023c9d7816d011e4ebc1ea822680af03ac072805702a2002435c87370e7e17dc1f7865b0bbe23b4164417f92ce35e4b328f8c81d7015c004836f01e20e4c072c42700120db41b7850300ae03ac1d0815106ae0d9c072416197a2293a0a8c00906de0db419b832f01d503965ce8b7916c21f9c54940c98ec20a0a048cb5b15162dec35a8b7c80af00241b7800900ae0b24a208aeb0846109c1b68323066e024405dcb4b0a5d024620884eb0d4e1a8a02bc42300ae19c43be40578122002421186190d46109c03b826b058209e46a6944115d6573432c866105560d5c1b6877d02c2102c4a684eb02fe0fbc1968327066602ec2298057041a03244b0881481770fbc22f85451c4a054407293b31af20bc409980bb02363cba0a8c3ef0056054407341618a5e109a048c42708462baca20844f012213ac30c86a302c205fe19c892882c30024213842307de1984ae682c104f201dc135844f0122116c2a786190d46140c155864900ae09a41a481fb12da0b3c0bf4091884602443be40fd85ee03f40b041fb947e28c451c8821145d0026004837100120dac60880090042109c37e876480df13b405d84d309ae419a00ed42700de0bca004c01d03f61d2c1018009040a0082101c01d0012080c0fd874b040b504c6084203884600740fd873f0e6e1d2421385f707de0c9c35c852b0c32185410a83cf046507ee0048d9f003905b64b5838f05e500760478009003a2484010401d8012248400e800907de037c3a283bf0e760dec1e989c7044d007600489210012108c21380f12c22007427593b1095214bc00f8d870829007600480df0662019c00480df02ea0cbcb08837b003a307a004c08f1126002401081b10b7105861e6896a8013002419385f7084e108c575948b2c9a0584adc89df050219f449b81d082c3109cb26948b28822bac211800906660c9c19c83370bee1aa41f7877d25de18641ac83930d320a1429781fb08a6116c712854502da03940b0416d8c92092c0b682a483f7186403b850307de015c4b083cd26324eac22f854f03f61adc7bd84b283f73d0c038830101b50026330800883031e5c0f94009801206042dc41f394f21a1a0e9c1a700410606004811f8362008206dc0db16ed01c65178a39146228fc2d38a3c80d3179496d40098012109c291835908464bbc08f836903121d943b6807103020edc034418188464bbc0c093d3040a137a038c00906d20d64213850300e20cbc1148b1d16322b1c5958263165101c600484270a460d6421192ef023e58740c48071030317fc1a184ad045d01c632c950527a60c8c00a81d129f2598c220828a801300240c0949100e20dec21384230a5e1b7420884eb03e61a8c9b7820283030024038837b084e108c1f781d3064a146418f94e104d6146421384230a5e1b74208865f03021a8a0e9c00900e2109c0e9832103f6184c3d18aeb046507ee03881d3078a0c841bd842708460d4403b861904d60fbc29784eb0cbe10ac35141d3801201c41bd842708460fbc32c865f0dae074c0f987a304660c4caef868683e70dec297861308220c4c35141d387de01c41bd865f0cb21b5c00483d30846109c9b793510c32524c33886a32a0a4f4c00a81810a5e1e8c1f4832c8303102c33986f680d325ac0e8400980e20dec1e984270846074c19783310642261c22d8057030207cc004826b06f60f4c21384230a5e184c208894d26a22584034418188b60cbc02b842706f60f4c21183ef078a07ec3d1851b0cb2197c22786d7098e26c40c0867f14f2258a0e9c07106f6109c21183ef0cb2197c36b81d3141e104427586a30626080ea2086a683a70fbc038837b0cbe196436b844f08b60f4c21384230406074c1928313061e015caef82690a5e1e8c2b3899c83a701c410183ef084e108c1a181d303f5080e1f78071084e108ca828323002609ac0fdc37b0cbe196436b86130a5e15ec30c86730d45074e18f826a80e3109c21183ef079e197c0e9807107b60ef41d883212916239c176800913f6150c22f407183a6555c17a8355084e0fbc17e832500e20954101852e80e3555c21192ef0f4a197c213850300e1074e32f83cf084e108c1f781fb07b60ef41d883212916239c0e982ec83f7116c17a842708460bf4192805703f6283c12a894483f7116c17a82fd064a015c227865f08460d5421383ef04d20864b3881fa84d3146c208841309d609a210cc52f095a159c10c42fd85ea197c211842707de0bf41a142f1940a28b451f82f114790bf63d2948b2b660c7c17640718c9201c4778831709450bd632f8423084e0fbca82832300260bb4a4542f18b3627d2176c8e709d629e200ec33107620d5402b896b054e007400f8df908fd0b3e089954f1af23caa166c76b05f90ace162877d08490a8e583855716250a0e3c4872a85031bec309427d94f2522a13dc29b128109e6a458671073d09aeb26851b14f109a60e5857a84cb) (ReplayFast.packedGroup 6 0x250c141843b08be53ac20683f70e210a0e2a88ad685032b6c04f8a0484f30274a2f826a84eb0274010812c84e30274135c021025109a602580450251098e31982d084c317ac6248830846b0b140e941b7836e4e7c11a809f005908d60db939f005a06dca8280151bf20c8c2fd8cf91a5a570c9e98d0a836f0984163833507aa0cdc19181b704690986160863d2646598c1158259a8823bf211ac33703ef0db41b780de838707dc5439270829729cc56c8acd29a22b7207cc637158d03d63c786cc81d703ac92d923120e246b48c283e70c6a205a079c5790eb103861b7945f01c203cc19a845901c6012c04e92eb06ae1d1c1b3892d26fe023c07a94351a5a2972079d45f06ce03cc0708335064a0cc41ab815301f21d1c16480f90c060ff449680e3053203d4696873d0f0e03d43ac854f013a539404f814b04264b843968b9681eb0274a72809f01e903e604e94e501c6027c0bb80f584220392079c0e100960374130812d01e6070c546892d26fe08d4a3c80e306ae0cc407c839701e9095611383510edd061e12a9541030d095682c8fbd03b6481a11ac26128b905e61fe8d6702f2245448341eb88d2123a0c2c91b046905de22c84570eb1038607081eb06de0d5ca3c8309013e084c5cb8b9d030a2d820a5c09f15b503860f5832101c20506071894a81c30d9c070809f042103861b7836701c2163404e809f2a160274072c1730d7d03860f5832106ce0dbc1ab80e502520504070874708ae027c1098adb02ae05cc108905a81c3027c3d4812901c203741648275052e00ac18a814f29ea052c4b8808f072250d20a5c12901c2140c211844d08ae151c04f92e1013a027c0a586be828304a407080e505922a3449681eb06ce0dbc1ab826126fe05dc6d2814101eb027c10980f515b508d628d8414845f0fdc01341f992a21c320f5c1b701ca0d5c09481eb08ae1d1a0f5c1b701ca0d0c5008129019e24b41d0836f06ae027404f8adb03f225e43a394e5089a1e7c0f541f98592027c1b38adb04260e841b78357013a07e4a728a5702e614749b08c2083f324b4130942d025a1da40fc89a2836f0dbc04e8319025224b4546937f036e115c06e80e1045106de072834302520b24779831906ce08bc11a81b7078908be0728343025208bc164829705322a34496831907420d9c1b780dd01c200ac4e482550772023ca1a93ab0a964dfc779809d013e53940a5949e84ab04a4117937f1de624b418c809f078a268c3d482d505d60fa443385de8497008c18a8df8846b0ee40478a5d286908ce2a7820c845f1dd43b19434842311cc5bc41fd8f3e584434041eb973a2e5c3a68b9081cb04a4072832f06460b04047836701c61164534892d03fa546404f810504262b6c0ab92e1122d03d611e8b5316f22d845ce8b6b173e08445c040e582520cbc191892d01ea0b641b3836f06ae039422b80e30eb2027404f821315b608f40ab81eb012103d616080f514d22eec3ba8efc81cb0c8c1b3832f02520b04071892d072e0392114c423084e14bc4c58413134d039604f810525c2245c07284d9227a3c9c8bc822d242d0866ad68b7c84270274102c09f1525080e0ec8fd083f70f9403087ae83ef182c307916283e712c420a41ed8eda1dd43a941cda4d63d2495f8191222903e6b0d80f9085d028618a88a8813b028404e41c9813e142204ec36904b20db404e417382e6157c2ae8ade8303156460d417f84e201dc01541739736158c56c4151934214020a5d5e7172d04c634d80eb81d649642f5925681d7178c2f2925a81cb477478a9135045a45ca064c9af19f102ee17d87bc813b027c9b18972812b0ed4a0940759fda423c0ec91fe80af00ec75e402d805a023c033800900ae0b1c04e82c5014a0d9c1b793af136e0bcc43e81c9062a34b467c85f7026100b6016851b00ae019c26e8009058e0b141b393af05c653e408e81ec80cf002402b8aeb288200b404e8095058a02941f7808f2bfa522c343964d0f0e1e5ca7280670bee13e41c5832706660d5c2e9814b01fa008c786897d154e01c403a80db05fe57845a84075805a13740048057058e029403d82ab0c92204c03a81ed12fe1bc4afc40678012015c047964d2bfa0294a7286870f2e522c575802d058e027416286590cbe019c20f866b1096204c013865d08ea1abc5cd8cbf147d019e0048057058a00b404786d90d46197c32c964d2bfa029434387970f0e522c5759441058e027403d841b07761974afa94e507de019c0a9832506623c343398071124e0ffcafb406780ce12843f68927074202ea033c06708f902eea72936114ad01d623a95f50b2a22b445588eb11b201d435780c90f6501d654b82ef16c901beaf88a38805b00241b7800900ae0b140378075005a106c9be808f275e26dc11a8936805b01d402b806f0836002416382c5014a2ad41558367005901d602b806f08360024163809d012a0b14052807b03e6510453c86f903022ad403a85f713be3604adc84f906660ce449b85d31e1a2a9c0e6844f03ed01d655a818104fa0aac1ab807507420cc452b80bb26c2153c1f040bb81d62a4203acab503e61e1c0c08a7904fa0fec05d889b2272204c07280750e4e2e6c54b8b8d1742164c27440e5889e05cc19284fd25ca2a9c0e640bb956a26641098b5d032e1fa4456913904021b6c2cc84e90fa1))))) (q (q (q (ReplayFast.packedGroup 6 0x27431e8273067e089c05e81c10c2a0e1201ec423084e4d4403b851b024100ce019803d1dc507460e88c1e85db53e430c951c83fb35fc9d581fd08c50b96155939e80cb01941778eee80cb0b940328a3b215601ec15f80651a0209660708b2680cf04a451d40658d0601941768eef057e42aa032c2ed1dde027c03282e5142d019685582ed1dde027c0478259203a17a4032880120fa202446190910d0e046c3d1838d1b9228e403384170a2e428212cc2c105da3bbc164825905cb046c8484259a1560bb4777902d00be18342d882e305ca40eca8a948f018e0962176c2f505ee0bb47bb907321560a1c80e85e921221a0c1a3844b210d0bde17685ab20e50bd685582872bb90bbe17a82ab05de23043d690ab05da41cc20c907d0c164244143901d148231fc7bb930308d6113484342f5a1560bb4839841920fa182c143901d0576290459385ab1eed0bbe85582ed20e6106483e860b050e315480e42ed850e407485582bb12ba0a1e02382c700420a1cae6809d12410bae3008cc085b3045452642d18456088c103412590c21eb4030846b024a101a167c65f105a1a8a15ec561093904fe01a813e850b0af414283d5079e4eba15ec7830f290ac622c802c854b17a4556428b924e29545cd42518f46507a07dc44901f507be24081ef090507160e28251076e1d0c2289528850b028c1124203840641c2140c401216109ae01c95a282eb08f41208a8a81df16140b786c90fe203bc1c188e281af508c40787d3100e218401c8631016210dca2180d70a624bea037c2c5004101060e38d7c8013002486e8175008200e48d78fb100de11648e9406f82ea002486e91d10bd201bc899860d0562188c462881b0012437401c8fb1008246bc8e8937904d505d6037913323a2183400490dd056231fa037c00921ba474415d85e905020a148e9806f2386045c0ba428580de002486e91d105760a1414591b32386045c61e8fb1105e09aa145c285238601bc08d84191e250a1600490dd23a20aec2f48281991246ba037c00921ba474415d8873001243748e882bb00de3c4c4008191101646cc4148163860a0b8c3be406f858a01bc00490dd23a20aec0b18f13014628920b1c00921ba474415d88010322202c8d9882926a20b8c182406f801243748e882bb013e285c03782c51e2501be04f800921ba474415d88010322203c405880923661f0c41488c3082e022c1828307071a47241718517011e593403740658bd20af45d34009a3a20cbc03281631e2600249e98fb1050246bc2f39505002a0a0c8b880af0b12470a141c1b72a290a069cf8009865e468403281631e2636e40a5836d05820d9c1ab836f0136023c8e18475275e1a1c08d87970f4627d45188a3f145a57d41ec8009074a4b94517406580ca4742135c44d237101960328f13066a413401891d3057e178c8e1868302361ddc899824d85822c9a09fc5e3027e16cc0d1419f833e1ffa032d1d1058e0084049826f23a6011c04e81ad036247240329133038e5002032c0072366182c2f18db900ca0ad4afd88c1261e1eb497c820b080e24cc66f917108d24714171866c82eb11647d84163814600b420c91d1238646cc305816300420b14163913321ba290462a8fb11182114c3d694a32371058e051802d23a210648d9860b009202940d39505209a201486e414b858e0382039c073183e052c0ba89b2829703c4b0881c10bf200b4039d61101e2023c04e80210252114c22c93d308b613ec03981c12a3217dc5348b27084e108c40f816280e70274010812927a60894496961100e63bc45934073811e0724a1a825f00e5038e04e80e304d5040631e963880af0fd446d805681f7120498a8419082e516a07cd55f06f5039eacd94ad16b1036607d81008137026c047896a81370cbc2fd8323036e0be2034c06914e6026c1eb806914e602741b680f881370da4568406995b6023c00495fd15b900261408ad9050a2b7c0048ad5049258aa004c28515be0a0456c80090dba22e45664009849a027c1408ad9011e01a4004848b07f2026c2058e4301cd01a6568828115b2145c370809f140a0a1456f878b049206242ce8301115a2b1c17f88eb06ae2b340a580d92a5e01a4170424d813e0a0456c808f079e1e94113824d0012122c1fc809b272e10fc073c0e70505093604f8a05049a0a0456c94bb06aa2b32142c08f11262b6a140c08f2c9a2b6a126c367158d040628d840b0cd61a2424340fb88161db43bd851b1b35026e56c80fb0136002456d409b88762b5c21e894307f21124226844b0136007c0808417090e256ca8e85872c36281456d957711264c9c56e8adf0f4a1c0c56886290b4e0e842b48ace8203040404e8a0515b655dc56e8511022e3fd2080ca730a263fd4080895b022e2812080c4191e9a045414040fb95b213ec98a8481140a03ec56d840b00122b541fc84170832039c2828dc680132b6404f848b020229cc004852d15ba148c56a86c715b219bc04f8a05049a224c6988ade80130a14337809f084e107c052840b158e0a2c56e80092aed0a2e56a83fb013e2814126850b2bae22b444a946906022b341af8ad0850b19bc04f828311f2042c2134101813e122c080840b050a2b52080c66f29162b4404f8a0502025762142c09f091619bc56c8a05049a0fecafe8add023613a2141c54f0cde) (q (ReplayFast.packedGroup 6 0x1940bc86310bd6194c46a87d31ed602c42e88ee282f317ac98e88d511a6222445f86b302f23af408d8493092214442358f6f082e3d9a0bcd31d11aa22243e986211ad211ac76f8117082e124c2888ee6810f0cdc19a8065001a04ac096868f00ae1c942f58f691dc200bc089813b0d6641fc32888cd11aa04bc3e187d31112174406a80890926002c0eb8d4f0a22243c3c780872ba2021209dc8e10273206c328412d858e106419b833500ca04ac347800d0e4a00840d8812d0bd6421483a90830c1603743748178825b18c41f3868f04da17ac9a086530c0a233446980410f5a22fc0e186b301ba141c83d935d205104ae02b8337066a019400687250bd60c8c7b090430c6202c432988d511a6233c3e988bf1186412c09585b50ba23b6420e8cc7208d04ae06e9047083a3b649a3904480af04e422b8057009a0cdc19a8065001a1c942f58649065e061407981bf015e04ac842906f206e4ea43ad88d50146217446d8eea82570cdc19a8065001a015c0df80af0d1e09b4324832f030a03cc0f68893009a1c942f5812b00c6419481883e70c621d6c9bc93410296234c59388bf0c3a1aca095c337066a01940068057027206fc057826d0c920cbc0c2857301e601642a7804d0e4a0c8c1f18005027640cc315875b098235fc04e812d01464204387890b131500161f1868f04da1c942f58631275209849a088cd11a6181c3048861117e1acc26086e70c3a04ac0018005262e10dc5db83cb070607a4b1841bf866e0cd403285eb0646410c825903f208a18c40d184cd006a20bc8238ed908364102057c7250bd618cc5ac88cd261e04bc057419186fe1a720c2c337066a019400687250c92041a09dc5eb0ca6235442e9043210a41943478ea926823b84302860d0082408a09cc337066a01940068725065e19243ac81078d062e7a057c68f156d015e19b833500ca0c8c228844d00ae4124269903e80af0cdc228844d066a08dc19b833500ca1a3c197864908a21d64226800d0e4a0c8c02b906d0ca22334987812f015e40c43198ab6815f191c6868d7f173e11042d6828a80af113419b833508a20824032800d0e4a134c84d865111aa21747548ee9058e047a006c00d065e0cd40579053066e0194226904f09a6015a057c63107ce02bc19b833500ca0cbc191903d0d1e09b42f5810705560b0480f88f320b9041e31885eb273e413c3c081a2815f0cdc19a8065065e0c8c81e868f04da17ac0e380af020e414c1f3940120ba407c3068803119a4de2083c32f066a003419b81070362113424a4107858e0082057c0a3058e003419783350c5618c43199053205e35fc1c481c50041015e228905a801b0cd4197905d066e0cd403285eb065e015c8278f6300760fd442c88c3001a0b1c0d185b30c3e1ba408f905880af003419783351ec60cdc032864920ba028c20e905920aa1ba44298683022e29ba006c335065e015c827800d205e3b6c7b1939f02260b0482e822d203d015e19783351ec6003481780af1db60cdc03285eb02261a5a006c337066a01941978edb001a3d8c017811300ae4eac82940578bd6189a006c335065e0df4006904f1db63d8c017833700ca044c2f5805720b61124313905280af0cd4197833700ca0c8c22086490a9e1c8c3ac832f066a153c1068edb1ec6415408a8129142a1564533400d865e0cd47b18edb066e0194191903d0d1e332c66785eb09a6015c42b885f025e1f54186800d0272022409d9499020e0444a31418392ae09c2019c033202200c477a417d8b9a0d641534179918e187a0aec02f02b61f743df82e5011503e62e980f8825b028c2134073813e01ca095c5e3037d04861fe812a820315941ce40f98bb6057206ec5e5123102a61fe873c81332a0404e8a1680f308f411f824113ed006e3cc80f92b4e01cc29393f500f21dcc286873b003501e6a27821f047615cc3cc93f501f2146c293866328a218f4139807903fa0bbc20b80a9125e37e401184ab28a2146431e8a5d2aae1e6403992e105b612cc354850304e6037435c85df03061b141488098815337e401184ab0a3202a452e875506420cbc76b810103f2048409681150572099c0bc817d097a135c83b8191212d05f60328009097e04d40fd926c82f307340bc927703224b520bcc5f3098a4d6c0309078825b05f40968065097e3fca096c4bd09ae3db2090d39b1dd2019425e8ee482033c04080901d097e446a080c4bd09ae404a06ec27713ed01e6a27821f0f32198cad380790896108c10a81c101ba1a9469640dd8cc6569c3cc80790896108c10a84530196513c10f8573039e21e41dc823880f315ccaab8073275e03e42b980730202117c20b83f9289e088c110955704e60b4c06e802b00f20a5c60840dda89e087c06e4101a8a2546405f898913f64c6c0c2842281f325dc17a40dd8046092c6968df880e7028c17b807301ba04a2039c073024233e408081792b4e038431e8489013a54546fc85dd01f2087c096410185ee33e41dc810085ef01ccb1042f5ac4233e2113c0a326fd01ce03980a3044e0f54090809d125a04a49b2808f14ba1c3c07086f501f101ce090822707aa028c070807284f3116c13c42ef94ba554a0f9c4eb03e5089ea8c82788243028c2fb8cf9125e09cc09081292a3229744968387116104862fb8cf90d7a1cfc39b94792b4e) (ReplayFast.packedGroup 6 0x540c1be837f017101fe01880cf00fa29342f2872509ae1a3c0c6807f025e540c733837d06fe02e446a88d3111222fc24986b32a9223ea05cc64b0c5618c46bf917b08a2460203fc68f0e4a17944208881119a23741d584930c961acc1e483830c5a1b8c37393a711f501f609a872500621794086811900fe056c0c5808300fa02e446088cd0c9902e6347813504da1c942f2812f2a06399c1e4837f070208743fd883b0172192c46988cf117e230c359947f2a8502e62de86310f761eaa03fc10d0d1e04d41368725006217943ed87df0fba1f84097881b11862394a81864b0d660f241c1837f070216cc2de86310c5a1b8c3739607117a01fc05c87aa811b118401885e50e4a039c09691a522fa023409e814b827220c209ec0cb19de540a09dc725025b53c465a412b834619442d985bb0c5a18bc390861f061a0c2c36487b307921382075c37f016e098a064d29b256e00244ab936d263617042e185c51afe0df4220830d095207cc2da84dd18fa49ea063c69523cd026e04d81dd03b23ff204dcfc303b6484204bc26d26810226347826d000a0774006833702620a1c04b8f2f1e663cc476284510e4a18340448f28812f1a3c002813503ba003419b813103aa0c8c19a803100be025c92992570406114430682b7246203ac1f380bf0712138c0829592812f00140ee8063001a0cdc09881d5050e0cbc1918725010e49447e78451245e0f9c3188191230602fc1c480e126da060c2e085c30b8a4c6c16f837d088220d4268860f249a488c26281f32489021e30682b7010d02261f386312681021e392960702722312008c7e30faa056c008807d01a101e609f921880cf483c96a872525a5019603281dd03b63f02032c8b7241d010601b804080af055c31f4041806200fc76240359e3e0764766402f8a3e13442659212801b16bc017800d065e0cd422c8455041a4f94034402f866e00d42fd897b00590036020802f04e20034016402f801a01ec19b802f00590106006807b066e4f4c01ac02d005308940a5400d88b24e7c160836d06ce0034165807b065e0c8c19b8335005e015c04d84550c92023c9d780690d0e510403c80290f2e1e8c1cc811b147e45d4afa8a31145e1c142b084a6801b4e7c002807b0c920cbc1918337066a0d9c1b7836d0582003422c802f0136037ca208399011e1a1c3cb87a32bea00d4089892a806b27d45188a2f147e063c04b8821046601a2017d36b029500362fd832f06460a0c0db80c70192523ca20839a800b00341b7800527a64e7c1b782710059001619a8005001a0dbc1b880211dda42a415f887a801b0cd40068005005e3bb40209071006a42a4847833700ca179434182bf02361ddc126902a8083001419a802f211e01040068eed21521a0c15f811b08ae0cd40028cfb065e417c19b8065214a1d643938a7102962d12020c335000a00bc0068eed1eea044c3418066805f00bc0068337066a01040168105029601cc4068063198633d43728c30808300bc00683370082052c22c936a808300bc1b68357001a0cbc19b833508b2037c020805788aa0832020c66108aa01a41788965005100be552939f00590036163939f058e047c0028337066a16bc0cd9070800b0cdc19a80650bd60034392800b025a001419a8057066e019400683231ec2002c0578f5f0196191c1f987250bd619243da84cd07ba3dbc32888d510ba236c75e841b2a3a0b72005c00b066a015c0178f6f1eca0cdc0328005089213247b8402f866a002c02b8f65066e019400680050e4a192419784490eb23dac20e8ebd02521a0c08d8a7080170014043800b0892107420b812b022604ac1978649066e1d6402b8335041a01940068725025232bc0bc400b810e140c02080050852015c19b833500ca003439285eb0c920c8c81f906f20ce194446688d511ae234c09787d3117e1acc233854f0276418c20d8edd005e045465a800b149a02240eb89cf1a9d04ee2f5865111a622fc35986e30dce233c46188cd111a04bc1368cd719a60f943059609268218b431788bb108e223c26d813d1a361cc429d849f056a14d206ed3ab121a11044c14087866a021c0c2906f066a0cdc00680650e4a021c0c2906b008204ec06e4185858e0baa043c335010e3b74095c335001a00147718117089201b477440878082015c19b833500ca003439285eb0c920c8c043906b20ce0454095813b0d66501c28a851100160f7444581ea8017045401787c50faa0214005934682f341e434a90a2810f001402b8337066a019400687250c920cbc224820d0eb204a4043802902262852043c115147d01062dd8337066a01942f5800d0e4a0c8c02b868f1ec2194c46a87d3000a010481f84492092411426481df208e32d420e8ed8808316ec19b833500ca17ac00687250646015c3478f611d46194a002c057066e0cd4032800d0e4a17ac1918087000a16ec34786531ec23a8c81f4005866a015c19b8065001a1c942f58041000a3da4096d3c70272216a002c0410c92015c04395ab066e0cd4032800d0e4a18c402c8057010e06fc6d0800500763dca020c335066e0194006872500ae021c2f583231eca40fc83290670c4209b41f38631263a11ac9a088d520c618143e98d691dba106c02091430c1a41ba095d03f015e40c2043c057066e0cd4032800d0e4a04ac347812d010e))) (q (ReplayFast.packedGroup 6 0x17c8e58449236e02c406887cb024a46c420b84d1238d017e08a8005006e00242f2800d026a05740c7805f010211249648417033249d2040d293082e066492f405f831a062c09a826d006e17941f380b10022034446587cb025e1eaca818e6700be016c04083c90702087441d834b2a861b2c312407d80121794143800d000a01f405aced31fda00c40cc8fdd082e13447fc407d8d560a1c19180b508923eb47f4807d1d9d02d6004802f0e4a17941438005064602d47648ec107ce18c4136868f0c962334401860b09a23b1c20b8ecc816b002401787250d5617940028323016a3ea47ef826d0d1e0f9c31884d11fce105c4fc8fd6816b002401787250bca0014191807d01673e9c318864b119a1eb44598fa5082e13447d5407d800a00bc004807d00621c942f2868f026a194446688d511ae234c09787e1111220ac42288bf2a06399c0ad849109260ebc3598381031a03ba017c009050e0034002832f005e3b0c7e18fc11f7e11247dc8fb726f2023646687ad116613447da84171f7900be0048287001a0014197802f24223c9422491ff23ea045406a80b100db13443e581252416105c8f5402f80120a1c19785eb005e1124790920f23f604b465a86af0f9a1f5446188d717e500be0028037050e0cbc191802f23fa467c79191f3022a04d4058815d01a2063c3e59209024a105c8f4402f801217ac0028037050e0034197802300531a0c25981290c4e289415f8f1880470a1c006832f066e00a434184b31475005e00b800506460cbc8cd81351f6647741438f150082002421191d7022a293489a82c100ee186415383451a9e20cc3e98cb4802f00141438041001a0024191833504de00bc7d18fcf1d8a3f446428fcd098a3f242688fcb08c214f42118fc709d601f427b853f2b6e293400b8023003e05240a685cd0ba617147c78be705820a9c0be847906b6083c2cf8228805f00141438009001a00bc9298461084e108c03184c5248e14f4275871f095213dc2e98023029a111c23d84790842068437a85a1131500be1438009005e3cc409d923a807f18c40589309295a0a32017c00d066e04c400282870082002439280e7098a018c1918461084e108c233808d1e5a3c0c1ee853d09d611ec23c84210e3e12a427b81af0b421bd44cf4009850e0034002832f066e00fc018802f0262002403691e124b23f4c0ec8423247e045465a87770f9a4534413877d05c601e615f830480db0cdc1978005001a00fc017813100122ef442f806d00f20cdc1978005001a00fc017813100122ef442f806d0166076409f8571257102ce09f900480db1f5490b900303b232d495b4009801a0cdc017803f000a0cbc036800901660b0426a854f0eb2478439492590d060afc5a240b38012003419b802f0262001401f803109aa496405b923e801301b40068337005e04c401f800910ae233446d925924aa11449bc9232801301b401782870846109c00683370262001401f80310166496491f925508a248cc1f386310012492427580b5016f04ac8a640b58582131a004c12f06460cdc004826d0d261cc440183450c1a453416092ee816702cc05a812f0f5a4c3c036802f050e109c19b803f000a0c8c0048135065e0cd490b92b725aa114494d80eb232e10b406482ab129d02d6097806d066e00fc02f80b5027e45b205ac02f050e108c2138323066e002416092ef068a1cc405992d525861144489881e816700fc09f806d805e0a1c2118427066e17540068131007e00141918009065e4b6492d84d525ae1144036805f22de0b04489881f09864b12036c13509aa4b5c228929d177a217c3f18857025e0f8c018826d0f5602d405b80b3233201b40ea8389020a0afc86d406da5ae3ad41fd8503006204d40ad84c30316063496287ef09d62264272806901e615d45c68b870d220092017c005007e00c40068337005e4b640369005089a115c94e92d72572046c15f812724fa105c26592d080db003419b802f25720014197800d066e00bc90c81d925b200fc1918009026a04540ae818f25a2105c93e806d1a8e45ba036c061022a0adcb3c87c10f9e2fd2017c005007e00c419b802f00da076408390030bc63fbc6a38f990257046c3bb4107800a00bc03681dd007e00c419b812a80db001401f8031065e0cdc90b85e32402046c3bb8d47227900be19b806d065e00bc7e292170bc6001401f80310646002409a82872402257c0ae818f241a105c0cc91ec805f0cbc19b806d242e001401f8031066a115c900811b093647b420b802e80db001401f8031066e01b4083812b88ae4b54959811b0bc61ddc6a3916a820f0034341803f066e0a1c1978335020e050409581191fdd04ae51d811505ad041e01f8337050e04a4508811b05ad01b6197800d066e153c3ac8729020d00fe19b82871e8e0cdc1438f59001a3d6c2f1832f1e4e31b40028323001204d403684271e6a140c01f8bbd10ae216442d812f1186206c095406d866e0a1c7ac800d1eb6178c1978f27000a04f476a8037022e01b43138f5508923cea09ec337050e00347ad832f1e4e115c0bb86831eaa1ca45cf4119823628ea03fc0cf0e4a00c42f281350d1e135c03e810d02b6063403f81f5119a235446b88d3025e222441588bf2a06399c24984910d660e04077c793057e03bc182410d8e4a1f6c3ef812f1036) (q (ReplayFast.packedGroup 6 0x1834007905f056a17b4a3f878516aa23044628f6300024be440d8da72b3a0b8c3158d0c8017003c82f80a31db6002c80581290bea24d48278631089a414a005c0a31db6002c8278023801e417c09f905c8017003c82f83f30015003e82a800f08b6113c22a8f6320a6413c01d81170162034c3ea885f2b2a417200bc46b20a1003e00780170146384200bc00f20b6415400b8edb08324144047845908963d8c8298481022e15f200bc11b08b2112c10680690ab2157c2b18a3714721c5451f400f805a028c76d800f20a20184082904f00060a4c805400f801e000c805400fa09e00b40518edb00e640bc08281f1178a407c42b885f10c21f541358f6308b6114c82d9053167235dc82b8469103e109a006c0a3083200b2004c5210849001602384e68007001400484d90012001426b8009050e0034002832f001e005c2f28003004600a478a91db0062114421191d723aa18c415f811b2b3a1ddc46b91351056058a014c0090bca0a1c002832f08ae3c848fd811b00621ddc6a3913a8047477c22b92108007002400b85e5001e0a1c00680050006115c01192b11ea600c408d87771a8e45a2011c32f066e05dc00686832b3e0022001c0031be20034929832323520a1c797832f066e1d640048017001e01340678005066a109c211845d2472030403f81d50112451c19682c10c3254e4977817f09d60d641aa80a100ad000e0028287001a000c7998031247a002400b85e50d060afc08d8777049a452a001c00f0eba0a1c211845100c6005c004800d000a0c8c19b86830052000c9138f29057e046c12c8a3a80071c94318868f07ce09b41308e6700460e0c1c0837d079217940c881350172043446688d711a62184401882b117e18243068607098a1acc373861d11761d9c423883d104614e4aa1967b0862000c173815b07460c0a014c5e5234a3c2401882bf02361ec43bb82e30efa44c2011c63104c2540a00bc00f001200341978323066e005c011813124a2495c8d584510e4a48bc0c89183001a48ec1438423084e3cc40318337066a1a0c08d808f147603840c184fb165a207c2164023801a0cbc19b845702ee1a0c0338b9e802f477422b920e801f0024143800d000a0cbc19a800f002e4f9c0328031004647747e09215089217ac8fe91f3022a189c90a4023800a0cbc143833527ce00c40328009001a0c8c19b81d91f9e3ebc8008ca725ee112434785eb0e4a3fac7f183e70c62025c30281290d0607d408d88d514e2055c26887c3111215b405480850926298c3c3805d00b621da00bc00f00120a1c002832f06460cd42f28017004607643928029005e112401a8fa901663b0201ac0090e4a00140ec85e5050e0cbc347803d1d920f9c318809709a2182c01a84171d8d00f60028009050e00f420b82bf03ea23540ab84d10f8636c4045403d800a00c4004868f0e4a07642f2803d1fae3f5498e863111ae0984415950302360afc1d18306807b0f9430580970c6206647ef402f83b217949f28fe9006213440c3841703323f62014c00503b20a1c76283350246018c00b8009001a0cdc2308087084e108c7c782c125de0d641ad87a1131614f42cf803d0ce9008e007801700120a1c002832f0646008c0208f1523363ecc09a842323ae045416c913505821df497782e3068a353c418882900f1008e00485e5050e001419780231d863efc7dc84491f6e023499e402380120a1c0068005065e0c8c19a8023005e00a479084491e3100a601b85e5007e1124014403f807e105c063403f89a2061a017c0370bca00bc20b84d1007d00be31883e70bca00bc7838f1704da1a3c9a1402f816218c41f380370bca00bc8ce91e304da04d434789ac807f47e478f802f822a189a00bc009050e0034002832f066a026c00b91df1f863c94224803700ea47d408a80b100da034a00bc009000a00342f28287066a080c0ec80b4801f005c0178009050e0034002800f007e3b448008ffb1fd611247f184d10c623fdc20b8fdb08d6046c98495d3092100fe143800d000a0c8c01b803f1eae4ad496991cf022a112409a815d2532063c05892cd01a2105c3e5812524f100fe00280090e4a00fc02f94f10101017e9428449255d003e0178009050e001419185e500fa017c392803f015a04b405b826d026a1a3c0778381070613441e480c9001e02ac07580f30222035407386e3020e1acc9888d4e81ab21a43ea811301a904462f286e70da61942083c7250d1e179436486cb0d661a2c46f40f3831a04440ae40e781ce062c089815c81d7181c316934081cf391c9c58c830b92105c2e740c9800a002439280c8816f46fc22491b4815b00fc3928735016e04d426880ef079202b41c080e7051a55e46a740ad8e4a03bc1e484d1026a02b407580e7075e381c6a740ef875a540a075c3c7015a1c94268813501ce052c6a740e78e4a00dc073815b02721f7a073c16f01ce0914123869f01a9039e0cb87e50f9202ac064d4f1051902de78784491e15017e0028009050e0034191805f1e223d147a984491e7202c404087cb0f5a04bc43095031cce02dc26884171ea102de7a284251e6e140c305846b080606a4219408197ea001202fc00d0cce001401b80090646017c8e092b104da04d4224928707ce02c426892ab082e499403087ab0f960a3202fc005006e00240068323022a) (ReplayFast.packedGroup 6 0x1cc02c87590a9e00dc01d818906b653940e38157047a225c2cb821711561fcc99681e280b325cc4c781d50d721b042ef82d525c100ee01b821306b227d201bc08f007600dc0428059042627d41b48c111462005c4498034807700ec042c085112e05bc5168087813e2d82042ca39013e2e5a02cca39013a2a4201dc36d040a27d201bc099164a536458c4011806e173c008803b082e1d72008c01100b21ac413f873280231cd400885c9006e106c2e74059866e021a01dc5c9002300ec267875d0076004422b84cb0e5d00ee0468058806f00dc3ae87330bce35443d68857178a2ef4042403780221ccc6a88459089a2194333808b0bb1004600880371ada1ac201bc087006e0d0402c40378022026c0088037099e172201bc0970cce1ccc01d85cf010e00dc2eb80110d320fcc27595b708c100ee35580110076022204bc7330022025c04dc4d50e5d025e00885e70d56113c43585d8806f130c008c08d0d561d7402c8011006e1cbc0ed80870bfa16142c085830afe0fe404b8af912a62c14580843b1262294a04bc72f010e17f4b21801b2b7212fc2eb4037889217642a0887510221154333808700b216142bf8037012e2be40ec942308e20cf435840978892021c2fe80972872102c07b848111060fbc34c8154812f112407f840d07f2021c2fe80590b02160c2bf8c03160227540e581570d322ac40aa80fa806f021c2c085830ace00dc06c962715fe175c0ab84b9155e14a42e44037810e16142c08af703b20ccc23840118022021c2fe85850b02160c2bf84490ade15d41fc89dd17e2300cb418192802307543558059006e021c397820d067a0ca41db86b10e02099c09a809b012e112c43a85d907ce02c400884cb0e6a10742e4409b8d56199c23194232756203caf786ee811b0ce4043408b90de54ea043c08b0baa1aac043808d0bae026c3ae84cd09b2172402c81ab27f9026e04586ab08ae021a046c4c108ae1d72043c72f010e199c2ea87230bd6022c35584d30eba113497f85d88117021c2ea866701161cbc269875d0992172420b841d0e66173c34a87348117021c333808d0d62022c6b6875c8117112404585d8811b17540438667013617242c2808d09b21d7422484170bb2173c64087332d1221b2046c5d5010e199c04685d7013617242f5858500b2051419d84710e4a18842ec8a3309ee1c0427580af01ba1bba04dc09b099a1d7204dc4490bb2022c00186b081171614045408d89821d7404685d9097a1124397408d89821d742c28c8110da218c25b85c90e66105c6a885ce8117320471088748113022c9c340878baa0224046875d0be21aac43585d9089e021a046c089011a105c35587330b9e3544432886f012f112c2a085d8811b17542e4845509921cba045d3451aa102262ea845b08b21d74043c4d30e5d0216358833500b1020610692e9279e054203fc0011202090a03ec455005901e6051952080eb036c518406da9ca26140b3406b83022c42032c5ef18ed006e032947907de006c47b8892803750fca3c801b00d6513a00dc06500361d2ca3c94510ae60ee49d583f90eb6118a00dc5730f3201b400d87570e161c3c6bf8980803715cc3cc801b083a168a036d4790ae650fc3cc85a900d7088c033c08f0189019603287990ae616a411185a300ce50fca3c808f275e4c6420e801a80cb1e642b985a90446019c1fb947907de50fc3ac87510e820ee4385806b00ca4eba035c2df0ec6032c2314067915e224a032c6792631018e0348241047e28c2030c28513d9017e14280c280bb0a14070405b850a095202bc2850729015614280bc809b0a141574047850a1bd2020c28508ed00fe8f892110fb243a201ecd7f08c900d61808a3f013e2e7a018c247296500a60348a8f0431008ea8882e106121aa400740178ac206ca002c005002e0aac0e9802900460084001825b09a20ab2014c0032c5d008e1558017004206c4003841f06660aac00b8021013a01241b48327004600a2017c8ff2b8100a615581d080470fbc04783b30d06510407e40058556005c010809d000a023c17981d0800b0a1400182bb056a00bc00b90b70556008404e80231ef2067c0148503000e042c00284592c461a0c08e402f8556005c00381bb00530aac00b80210006096a011c023019e0ad415d802f0052000c140402f8556074c00b40298556005c067802300520ad415d82ab002e008402280470092401c12d84cf179900a601081ad09ea01a2011c2b505760aac00b80210006096c0e9900706661344861401780063bc2007c00306850016a8e890d03dd000682e80052016000476d8801000a0004132800f20be3b6c80588091186581c2d98b3e800300148058001209e003c82f90550046112422b90531ec64ffc46688610832005c64040238046415482d8001209e107482c859108324144007905f000a402c9f896091ec623242268889091a414a011c0050576402a002d05d20aa008c002901f056a003c82f85e30002413c02a947f1182231498792f91036082c9bc902f20a6023c9d5890d10fa106418a80dc8047003c341800b00450016007868300160014011c1191db5001600086ed209d000682e8001195a402a000c0231db6000403583f300160b0c00285b88003003c82f905d203e0ad42f68001205e51fc460930f25f2082a000d05d203e)))) (q (q (ReplayFast.packedGroup 6 0x529ca268081069200e6145827b00e100d60d580350a5e227437d86a7066200460b58010806b06ac023852e80670a2c2b54027844208c49748060801b00940168417003a003419a85f9004e33e4b0888252c0a00cc299800705920e7c1b280770f52016a019c0250066059400b4033804a00b420b844b07de17e40138cf900a600a405380f112624f3c5f48d9f02d9009e012802d082e014c575802706d21e94019827d2b660402019d5b3063d009e32c8025005a105c00e800d00520cd402985f90896001c1648027281e4c6c159402787de0b2430c85df15d6510401380f900661df4b3b833100ee1df409094e51b6201c2019c19d034a0d8c02f85c7284d00a615880258146001c19c805c803b588c00e80250b461e6400b402580fa007613c8444802f00b422a80172aae007200bc007005a115422c8173004a005c014837306ba0dd413d82f0804b00b40b98069000e11641b3808f005a11549d795fd0049005e0168459005a112c98d8069011e1924014827b146228fc00b821b023a1abcafe8a3c8053001c155808f005a112c2fc8003083a0294037800d05e625ac67c943b2bfa539401e92c71fea070c01c8c7e804b11d4afa80250a2200a408b829b083a3fd2014c5371461009623a95f5002e144413d841d254d007601684550bf2590c5a5825d1b3e4ebc67c960501be26f411589a280232e4c256800e800f004400387b9164d004600380110762001c1b4801d00522e7c003836b173a00945b09391172e22e4549402980220074003836b155602549c6832701be07fa012c355000d0046003801100d2529c003801100d2038c51d802506d62e741b483552b662a4c5b087a701061b240b78bc1172d009600f8b9f06d61abc5ce4011802200763dc8006802300445498369000d00460088a3b047e2dac0dc800706d6307c04194f5170203b400e8b97023a0d5401a401d96d60f249be8503004a00cc7324011813a0084094809f003a2e5c067800727220e843d3809f013a2a4c11e8b6b03720f2412f8275285a03a42a78011004b05bc1aa8b60803b027c5b581b9013a2a4c003836b173a145c13880cf2a562e7c1d386ac800f001c04f809d00860724039897300420ba40128503009e00740148b9716f2015c5b58d7b281201a202bc0571de601a202bc09f2b2e2e7c1dc8948803b001c04e8021013e25cc779806900522e5c0278249004a140c021828916f22c9c5ce8791003a2d84aea9525139e22b40ee940a803b001c04f8029172e02740128503004225cc779806916f2565c5cf8b9d009e09c4067892d008607241748275037a0a7c02b801d26c256442e186470a9e1a045c84057813e087c12982112abe4b82027c213000d00d65938b610f6e2e72014c007013a008404f8610804b001c04f8973013a00849bf8007013a0084001809f004a02ec5934025800e027c04e950b000e02740108129000e072404e8021006a35fc02b86452756027c4b980731de624b49bf802508ae592c2a583c5005204cc3678b26806b001c04e80210086027c4b9808f1c4a072416a8025089a013c2128077098e05fc1f6822e804b001c04e8194803b02740108271125a557c6bf400798221a0c6088a2b113e00740038b4b1821001e51582ed00da001c03a8085049e00d450b8a3f147a001414f87c714590076324806d000e304451581bd011e00740f08147005a112ca208251263601d41fc8455010a25d4127828b006a28fc51e8a370d5e14443818024806b0c0433d401d805a28ac608808f003a18f4b3582df00da06d400381bd0bf20944575889f0bbe01d41fc834900d200d428180f902cd00d604295971656022401a406d95363042003cc111456023ca2082512bfa227c003802100060dec7a18b1d16522a040848b2529361f5c7bd400798221a0c515889f011e57f45758251288206f4001802d08b20fe422a844b011622d40d681d312ea24440998007023e01b4953408b9e86285c5958b250aba09ea039c07303910226acb80848023530c00840799826155c6024065836a0a8201ec485007a447202cd1ff21ca3ee406b91ee807b154c15e8a670aaa29b201dc43d08dd007e03c803b007a007c03c82b0807b016400f874b0e92022a008c0110ff900ce00887c8803f022421c835700b202341e1857900f20f040328339110a025c1e1857900b20ce444283c100ca00cc046808900f20fbc00f8067017e563c14b8576803f007c1e180590672221403c83c1013200f403340998786016419c88850b960aa4a609318812f2eec9d7406580b20c9c14e40338006016435e808d00f215e41e183c106da5144a72844d01120aac38e832706720a744429315023a29dc297841d082e137401980671afe18ac0328f45221e4ad44e0926480cb01948868ef522025674a3d8b5e811b15e41e1805901170ce4106408987861fd202cc5792ce601e40448059078607da044c797051e3a5a042ca3906022c9202cc07900770f04608889f145500de4fa88b9147e51cc51d4017811e00dc01d80591472225c0b88a350dba0d545189409002e28bc51f832b06ae304202cc03706aa027c01d8157047a062401b81d506b653945cb88970abe165c10b88ab0fe60794108803b013e00dc1ab8b97112e085c11e855f02ae06241ad94e50b2e22ac3f981e5074225cc021829f0392) (q (ReplayFast.packedGroup 5 0x1abc4b7854d11d201ec41b86548017001c630800b0abe157401080688017002c012858f0032542a012c00706f2002c2c780112a15002e2c7940b115a1fa4475800707ae002c1b68357275e2a4c5b0803100f6017435482e118e1008600f8b9e80330db400340158daa03e2009c63d1e1a0b6a007c45500110006047800110fa050c0814005800a4eba000c00706de004c00c801502d20cc401281ab0a0609a4007808f00a20114025815305920a24010868700021e5c3d180e48043001c1b7835704d22e740108b608003018c034800706de0d5c04786870f2e1e8c1d4820100020244acb8b64804b011400380510592014c4d44021801e006400a801302a6057c0b48a9300c614544e7400f86ce001a006c22b1a16019a005c00706ce00160038c71000a2e5c003836d06ae000c549851716c200dc00583a10fce2de2005c005001a03d414494f902390016047800714d20274037805d000a007c0348299286a027c18c952b06720ccc36086b90bbe0b54109815725c2002a002c00728da0084008800f000e023c5348289013e028c02e86a9044e3bcc5ce86c92a86001441b88e90dd6145c5bb82012a49008605185dd0022027409480cf001e2a54364808f14d20a247798a8b152e01a438d81752642213442888390fee0d2c10b856303cd00461b78006801f023c0038295010d00163c88b7880031b2404786870f2e1e8c1b6800115222e6caa1883711d225ba000c08f013e1a1c3cb836d00060d9c01b8683000a003438d84b3000200b2006c8a301e90016341808f013e1a1c3cb802d08aa0012000c8530001001622c800904190006003841d00020074341937d0006106403d83fd05560294162801b000a113422b83f72c4616942d185bf007e087c166868100f22f64151806b0a1e156455c4005936a2d3a000c00d00020294a724001814601241fe81d3004206b4049802f00021a0c3308016800300040e9800f00420da4049800d038e000c20c841d014600443bc800500ca05ec3278160802317f41fe893d148e2614adc86990ed61dcc4d0865b00761d5c24c845708920162006c003083210748f292090c16439c904810f05490006192841d064e012405181c700020294049807f07fa16dc0a780410055000619280010006106420e94e523ca4824873860b100900260068009034e06ac2124009801a009401685f90012581441283310672037c0238853084900260068025005a00a402985f908960fbc32c944115d600d4004841d046a069c167832506620ce401386a709fe0042004c053064a002201ad491002d002621281ab15d651041f7803500120cc401381511726) (ReplayFast.packedGroup 3 0x95c0068206802b004c00d80168027000c016400b87f200545d140038146000c02e80068007028c0ac80030e9225e437d874b07fa1cdc39f85f70cb6027404780550a5d000e2fb809f06660ff4b0880f1009a1b0a000c00106ae001a000c00706de002c5cb801928a201a4010939116f209043cc8b61000e2e743c880030e1e0db4549816f0a2a04dc0ab84b5139e1aa43f287eb05121d4c41b88ef2a22008c184800100260e62001c00b172e0064a28802127222de497080028043001c63083a100072d84003836f06da000c5ce8a930a2a1f9a00cc00718c200645498247173e1e345b0800706de000c5ce86c90a2a))) (q (ReplayFast.packedGroup 2 0x36225801280130024001865905b65464002801f0026003c22a84048013004c002801f000e000c04f844b001a0d9ca20825108b21154004944d05a2083499183b7058a00e2006d67700050016001809f002e1984001c003001a001c1b38004801b000c009801b08aa555c2fc8cf908b2002400e841d002a) (q (ReplayFast.packedGroup 1 0x1a0c003836d000a003400984590012000c32c801f08aa003c16880cd0022375400394412bfe523404f83ef06ce549c01c82c5083210740058ab50065) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38326 : (runProg 6 (evenMask 217) (s38326,get4 s38326 0) p38326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h56 h86 h88 h90 h92 h100 h102 h104 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R Z7034 u116 116),(R u1 Z3 1)⟩,⟨Z716,Z4750,(R Z7717 u104 104),Z716⟩,⟨Z1785,(R Z5836 u56 56),Z1785,Z1785⟩,⟨(R u113 Z2577 113),Z6566,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z149,Z3689,Z7146,Z149⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4921 u22 22) u86 86),(R Z7798 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2024 u104 104),Z6058,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6669,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R Z7258 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1199 24),Z5179,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2241,Z6166,Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z6776 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4292 u22 22) u86 86),Z7449,(R u79 Z555 79)⟩,⟨Z1453,(R (R (R Z5394 u22 22) u56 56) u86 86),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6910 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,Z7058,(R u65 Z27 65)⟩,⟨(R u79 Z743 79),Z4779,Z7737,(R u79 Z743 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5870 u56 56),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2669 u56 56),(R Z6591 u116 116),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u100 Z185 100),Z3737,Z7166,(R u100 Z185 100)⟩,⟨Z964,(R Z5009 u56 56),(R Z7819 u104 104),Z964⟩,⟨Z2121,Z6084,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6696,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,(R Z4037 u56 56),Z7285,Z380⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5202 u22 22) u86 86),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u100 Z2276 100),Z6202,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3192,Z6835,Z3192,Z3192⟩⟩,⟨⟨(R u92 Z601 92),Z4348,Z7587,(R u92 Z601 92)⟩,⟨Z1500,(R (R Z5417 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2493,(R Z6340 u116 116),Z2493,Z2493⟩,⟨(R u127 Z3297 127),(R Z6943 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,Z7098,(R u1 Z45 1)⟩,⟨(R u15 Z761 15),(R Z4810 u56 56),Z7754,(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),Z5991,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),Z6616,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7186,(R u65 Z227 65)⟩,⟨(R u92 Z998 92),Z5053,Z7839,(R u92 Z998 92)⟩,⟨(R u42 Z2144 42),Z6108,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u90 Z3009 90),Z6718,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4124,(R Z7355 u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),Z5308,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2328,(R Z6224 u116 116),Z2328,Z2328⟩,⟨Z3215,(R Z6865 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R Z7616 u104 104),(R u79 Z645 79)⟩,⟨Z1542,(R Z5660 u56 56),Z1542,Z1542⟩,⟨(R u113 Z2525 113),Z6495,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,(R Z6989 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7127,(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4894,Z7775,(R u79 Z793 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6018 u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2793 102),(R (R Z6642 u104 104) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3845,Z7239,(R u102 Z286 102)⟩,⟨Z1075,Z5090,Z1075,Z1075⟩,⟨Z2203,Z6139,Z2203,Z2203⟩,⟨Z3071,Z6740,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z491 90),Z4204,Z7388,(R u90 Z491 90)⟩,⟨(R u92 Z1427 92),(R (R (R Z5349 u22 22) u56 56) u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2364,Z6262,Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z6888,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R Z4700 u56 56),Z7696,Z692⟩,⟨Z1659,(R Z5750 u56 56),Z1659,Z1659⟩,⟨Z2541,(R Z6542 u104 104),Z2541,Z2541⟩,⟨Z3418,Z7010,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z7038,(R u1 Z7 1)⟩,⟨Z720,Z4757,(R Z7724 u116 116),Z720⟩,⟨(R Z1789 u36 36),Z5856,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z6571,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3694,(R Z7152 u104 104),(R Z165 u36 36)⟩,⟨Z917,(R (R Z4940 u22 22) u86 86),(R Z7802 u104 104),Z917⟩,⟨Z2029,Z6066,Z2029,Z2029⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6676,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u24 Z356 24),Z3883,(R Z7273 u104 104),(R u24 Z356 24)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨(R u42 Z2246 42),Z6172,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3151 127),Z6808,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z565,(R (R Z4299 u22 22) u86 86),(R Z7469 u104 104),Z565⟩,⟨Z1467,(R (R (R Z5405 u22 22) u56 56) u86 86),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6310,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6914 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7065 u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),Z4783,Z7742,(R u79 Z747 79)⟩,⟨Z1871,(R Z5943 u116 116),Z1871,Z1871⟩,⟨(R (R Z2673 u36 36) u56 56),Z6596,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z194,Z3758,(R Z7170 u116 116),Z194⟩,⟨Z969,Z5032,(R (R Z7824 u104 104) u116 116),Z969⟩,⟨(R Z2130 u106 106),(R Z6090 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R Z6702 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4056,(R Z7290 u116 116),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1321 90),(R (R Z5206 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u100 Z2286 100),(R Z6207 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3197,Z6840,Z3197,Z3197⟩⟩,⟨⟨Z606,Z4424,Z7593,Z606⟩,⟨Z1516,(R Z5496 u56 56),Z1516,Z1516⟩,⟨(R Z2504 u104 104),Z6410,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3316,(R Z6964 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7103,(R u65 Z65 65)⟩,⟨(R u15 Z765 15),Z4848,Z7758,(R u15 Z765 15)⟩,⟨(R u102 Z1955 102),Z5996,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z7194,(R u65 Z238 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5070 u56 56),Z7844,(R (R Z1019 u88 88) u116 116)⟩,⟨(R u42 Z2148 42),Z6120,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3025 63),Z6723,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R Z7359 u116 116),(R u65 Z447 65)⟩,⟨(R Z1364 u28 28),(R (R Z5315 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,Z6231,Z2344,Z2344⟩,⟨Z3220,Z6870,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),Z4634,Z7626,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5706 u56 56),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6502,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3366,Z6995,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7131,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4898 u56 56),Z7782,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6023,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6647 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3858,Z7244,Z300⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨Z2214,Z6148,Z2214,Z2214⟩,⟨Z3085,Z6744,Z3085,Z3085⟩⟩,⟨⟨(R u90 Z502 90),Z4240,Z7393,(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5359 u22 22) u86 86),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2377,Z6270,Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z6893,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,Z4718,(R Z7702 u116 116),Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5824,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6548,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z7018 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7046 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),(R Z4765 u56 56),Z7728,(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),(R Z5860 u56 56),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),(R Z6576 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3716,(R Z7157 u104 104),(R u100 Z174 100)⟩,⟨Z939,(R (R Z4948 u22 22) u86 86),Z7808,Z939⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6071,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u49 Z2930 49),Z6684,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z364,Z3980,(R Z7277 u104 104),Z364⟩,⟨(R u90 Z1264 90),(R Z5190 u56 56),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2254 42),Z6184,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3162 127),Z6816,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4303 u22 22) u56 56) u86 86),(R Z7480 u116 116),(R Z586 u28 28)⟩,⟨Z1491,(R (R (R Z5409 u22 22) u56 56) u86 86),Z1491,Z1491⟩,⟨Z2465,Z6316,Z2465,Z2465⟩,⟨(R u63 Z3271 63),(R Z6925 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,Z7072,(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R (R Z4788 u22 22) u86 86),Z7746,(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z5958,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6602 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,Z7177,(R u1 Z201 1)⟩,⟨Z974,Z5043,(R Z7828 u104 104),Z974⟩,⟨Z2135,Z6095,Z2135,Z2135⟩,⟨(R u42 Z2979 42),(R Z6707 u116 116),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z406,Z4072,Z7322,Z406⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5244 u56 56),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2295,Z6214,Z2295,Z2295⟩,⟨Z3201,(R Z6845 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u92 Z611 92),Z4456,Z7603,(R u92 Z611 92)⟩,⟨(R u90 Z1527 90),Z5597,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6970,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7119,(R u65 Z69 65)⟩,⟨(R u79 Z785 79),Z4858,(R Z7763 u116 116),(R u79 Z785 79)⟩,⟨(R u102 Z1959 102),(R Z6002 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6627,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z269 u38 38),Z3813,Z7198,(R Z269 u38 38)⟩,⟨(R Z1048 u22 22),(R (R Z5077 u22 22) u86 86),Z7848,(R Z1048 u22 22)⟩,⟨(R u42 Z2152 42),Z6128,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3049 127),(R Z6728 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4172,Z7365,Z455⟩,⟨(R u92 Z1376 92),(R (R Z5323 u22 22) u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u42 Z2349 42),Z6242,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3224,Z6876,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),Z4648,(R Z7631 u116 116),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5729 u56 56),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6518,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,Z6999,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,Z7135,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4902 u56 56),(R Z7788 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z6030,Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6655,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,Z7249,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z5145 u56 56),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2223,Z6155,Z2223,Z2223⟩,⟨(R Z3097 u28 28),Z6748,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4254 u22 22) u86 86),Z7422,(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z5365 u22 22) u86 86),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2384,Z6276,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z6897,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,Z4733,Z7708,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5828,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6555,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7023,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7050 u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z734 15),Z4771,Z7732,(R u15 Z734 15)⟩,⟨(R u100 Z1848 100),Z5865,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3724,Z7162,(R u100 Z180 100)⟩,⟨Z950,(R Z4963 u56 56),(R Z7815 u116 116),Z950⟩,⟨(R u42 Z2089 42),(R Z6076 u104 104),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2946 113),(R Z6691 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z371,Z3992,Z7281,Z371⟩,⟨Z1273,(R (R Z5195 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2267 u36 36),Z6196,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3166 127),Z6831,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4310 u22 22) u86 86),Z7488,(R Z591 u28 28)⟩,⟨Z1495,(R (R Z5413 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2477,Z6331,Z2477,Z2477⟩,⟨(R u127 Z3293 127),Z6931,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7080,(R u1 Z41 1)⟩,⟨(R u79 Z757 79),(R (R Z4795 u22 22) u86 86),(R Z7750 u104 104),(R u79 Z757 79)⟩,⟨Z1897,Z5966,Z1897,Z1897⟩,⟨(R u113 Z2731 113),Z6608,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z218,Z3767,Z7182,Z218⟩,⟨(R u24 Z982 24),(R Z5048 u56 56),(R Z7832 u104 104),(R u24 Z982 24)⟩,⟨(R u42 Z2140 42),Z6100,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u90 Z2998 90),Z6711,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4100,Z7348,(R u1 Z420 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5300 u56 56),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2318,Z6219,Z2318,Z2318⟩,⟨Z3211,Z6861,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4492,Z7611,(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),Z5639,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2517 49),Z6446,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R Z6985 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7123,Z88⟩,⟨(R u79 Z789 79),(R Z4880 u56 56),(R Z7767 u116 116),(R u79 Z789 79)⟩,⟨(R u102 Z1969 102),Z6011,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),(R Z6635 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3823,Z7222,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1070 u86 86),(R (R Z5084 u22 22) u86 86),(R Z7852 u116 116),(R Z1070 u86 86)⟩,⟨(R u42 Z2156 42),Z6132,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4190 u22 22) u86 86),(R Z7381 u104 104),(R u42 Z474 42)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5340 u22 22) u86 86),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u42 Z2355 42),Z6254,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3228,(R Z6882 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z688,(R Z4684 u56 56),Z7692,Z688⟩,⟨(R Z1629 u28 28),(R Z5744 u56 56),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2537 113),Z6536,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7005,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3683,Z7141,Z139⟩,⟨(R (R Z885 u22 22) u26 26),Z4913,(R Z7794 u116 116),(R (R Z885 u22 22) u26 26)⟩,⟨Z2015,Z6036,Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6663 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z7253,(R u79 Z340 79)⟩,⟨Z1181,Z5168,Z1181,Z1181⟩,⟨Z2236,(R Z6160 u116 116),Z2236,Z2236⟩,⟨(R u92 Z3110 92),Z6760,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4264 u22 22) u86 86),Z7443,(R u79 Z543 79)⟩,⟨(R u92 Z1440 92),(R (R (R Z5370 u22 22) u56 56) u86 86),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u102 Z2394 102),(R Z6284 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),Z6901,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,Z4745,(R Z7713 u104 104),Z711⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5832 u56 56),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2573 113),(R Z6560 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7029,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R Z7035 u116 116),(R u1 Z4 1)⟩,⟨Z717,Z4751,Z7718,Z717⟩,⟨(R Z1786 u36 36),Z5853,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2593 u116 116),Z6567,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z158,Z3690,Z7147,Z158⟩,⟨(R u90 Z904 90),(R Z4934 u56 56),(R Z7799 u104 104),(R u90 Z904 90)⟩,⟨(R Z2025 u104 104),Z6062,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6671,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z349,Z3880,(R Z7265 u104 104),Z349⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u56 56),(R Z5180 u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56),(R (R u24 (R Z1204 u22 22) 24) u56 56)⟩,⟨Z2242,Z6167,Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z6783,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4296 u22 22) u86 86),(R Z7450 u116 116),(R u79 Z556 79)⟩,⟨Z1454,(R (R Z5395 u22 22) u86 86),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6300,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z6911,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7060,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z4780,(R Z7738 u116 116),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5871,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6592 u116 116),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u100 Z186 100),Z3739,(R Z7167 u116 116),(R u100 Z186 100)⟩,⟨Z965,Z5011,(R (R Z7820 u104 104) u116 116),Z965⟩,⟨Z2122,Z6087,Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6698,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,(R Z4039 u56 56),Z7286,Z390⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5203 u22 22) u86 86),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u100 Z2277 100),Z6203,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3194,(R Z6836 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z602,Z4356,Z7589,Z602⟩,⟨Z1503,(R Z5440 u56 56),Z1503,Z1503⟩,⟨(R Z2501 u104 104),Z6342,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),Z6961,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,Z7099,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),(R Z4835 u56 56),Z7755,(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z5992,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),(R Z6618 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7187,(R u65 Z232 65)⟩,⟨Z999,(R Z5054 u56 56),(R Z7841 u116 116),Z999⟩,⟨(R u42 Z2145 42),Z6110,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3012 u106 106),Z6720,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4126 u22 22) u86 86),Z7356,(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),(R Z5310 u56 56),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2339,Z6226,Z2339,Z2339⟩,⟨Z3217,(R (R Z6866 u104 104) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R Z4542 u56 56),(R Z7617 u104 104),(R u79 Z646 79)⟩,⟨(R u90 Z1545 90),Z5661,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2526 113),Z6496,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7128,(R u1 Z102 1)⟩,⟨(R u79 Z794 79),(R Z4895 u56 56),(R Z7776 u104 104),(R u79 Z794 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6019 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2796 102),(R (R Z6643 u104 104) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3847,Z7240,(R u102 Z288 102)⟩,⟨Z1129,Z5126,Z1129,Z1129⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨Z3073,(R Z6741 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z496,Z4224,(R Z7389 u116 116),Z496⟩,⟨(R u92 Z1428 92),(R (R Z5350 u22 22) u86 86),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u42 Z2367 42),Z6264,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3239 63),Z6890,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,Z4708,(R Z7698 u104 104),Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5751 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6543 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7013 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7042,(R u1 Z8 1)⟩,⟨Z721,Z4760,Z7725,Z721⟩,⟨(R u100 Z1796 100),(R Z5857 u56 56),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2597 49),Z6572,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3696,(R Z7153 u104 104),(R Z166 u36 36)⟩,⟨Z922,(R (R Z4941 u22 22) u86 86),Z7803,Z922⟩,⟨Z2039,Z6067,Z2039,Z2039⟩,⟨Z2912,(R Z6679 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u24 Z359 24),Z3885,(R Z7274 u104 104),(R u24 Z359 24)⟩,⟨(R Z1259 u26 26),(R Z5187 u56 56),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2248,Z6174,Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z6810,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R (R Z4300 u22 22) u86 86),(R Z7470 u104 104),Z567⟩,⟨Z1471,(R (R Z5406 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6311,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6915,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z7066,(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R (R Z4784 u22 22) u86 86),Z7743,(R u79 Z748 79)⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨Z2700,Z6597,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7171 u116 116),(R u1 Z195 1)⟩,⟨Z970,(R Z5033 u56 56),(R Z7825 u104 104),Z970⟩,⟨(R Z2131 u106 106),(R Z6091 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2968 42),(R Z6703 u116 116),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4058 u22 22) u86 86),(R Z7291 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R (R Z5207 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2287,(R Z6208 u104 104),Z2287,Z2287⟩,⟨Z3198,(R Z6841 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u92 Z607 92),Z4440,(R Z7594 u116 116),(R u92 Z607 92)⟩,⟨(R Z1523 u26 26),Z5499,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R Z2505 u104 104),Z6412,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,Z6966,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7104 u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),Z4853,Z7759,(R u15 Z766 15)⟩,⟨(R u102 Z1956 102),Z5998,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6623,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7195 u104 104),(R u65 Z239 65)⟩,⟨Z1023,(R (R Z5073 u22 22) u86 86),Z7845,Z1023⟩,⟨(R u42 Z2149 42),Z6125,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3036 63),(R Z6724 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4144,Z7360,(R u65 Z449 65)⟩,⟨(R Z1366 u28 28),(R (R Z5316 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2345,Z6232,Z2345,Z2345⟩,⟨Z3221,Z6873,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),Z4636,Z7628,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5707,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6507 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,Z6996,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,Z7132,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4899,Z7783,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z6024,Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R Z6648 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R Z7245 u116 116),(R u15 Z308 15)⟩,⟨Z1168,Z5137,Z1168,Z1168⟩,⟨Z2217,Z6151,Z2217,Z2217⟩,⟨(R Z3094 u28 28),(R Z6745 u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4242 u56 56),Z7394,(R Z507 u106 106)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R (R Z5360 u22 22) u56 56) u86 86),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z6894 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4720,Z7703,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5825 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6551,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R (R Z7019 u104 104) u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7047,(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4766,Z7729,(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),(R Z5861 u56 56),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3718,Z7158,(R u100 Z176 100)⟩,⟨Z940,(R (R (R Z4949 u22 22) u56 56) u86 86),Z7810,Z940⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6072,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u49 Z2932 49),Z6687,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3984,Z7278,(R u24 Z365 24)⟩,⟨(R u90 Z1265 90),(R Z5191 u56 56),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2255 42),Z6190,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3163 127),Z6817,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z588 u28 28),(R (R (R Z4304 u22 22) u56 56) u86 86),Z7481,(R Z588 u28 28)⟩,⟨Z1492,(R (R Z5410 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2469,Z6320,Z2469,Z2469⟩,⟨(R u63 Z3274 63),Z6927,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,Z7074,(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R (R Z4791 u22 22) u86 86),Z7747,(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z5960,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6603 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,Z7178,(R u1 Z207 1)⟩,⟨(R u24 Z976 24),(R Z5044 u56 56),(R Z7829 u104 104),(R u24 Z976 24)⟩,⟨(R u42 Z2137 42),Z6096,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2987 u26 26),(R Z6708 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4076,Z7331,(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5265 u56 56),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2300,Z6215,Z2300,Z2300⟩,⟨Z3202,Z6846,Z3202,Z3202⟩⟩,⟨⟨Z613,(R Z4460 u56 56),Z7604,Z613⟩,⟨Z1529,(R Z5605 u56 56),Z1529,Z1529⟩,⟨(R u49 Z2514 49),Z6434,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z6982,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7120,(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4877,Z7764,(R u79 Z786 79)⟩,⟨(R u102 Z1960 102),(R Z6003 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6628,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3814,(R Z7199 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1063,(R (R Z5080 u22 22) u86 86),(R Z7849 u116 116),Z1063⟩,⟨(R u42 Z2153 42),Z6129,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3050 127),Z6729,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4174,Z7376,Z459⟩,⟨Z1393,(R (R (R Z5324 u22 22) u56 56) u86 86),Z1393,Z1393⟩,⟨Z2351,Z6244,Z2351,Z2351⟩,⟨Z3225,Z6879,Z3225,Z3225⟩⟩,⟨⟨Z669,Z4676,Z7632,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5738,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6524 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7000,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,Z7136,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u22 22) u86 86),Z7790,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6656,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R Z7250 u104 104),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),Z5146,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨(R u92 Z3101 92),Z6753,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4255 u22 22) u86 86),Z7434,(R u15 Z525 15)⟩,⟨(R u92 Z1437 92),(R (R Z5367 u22 22) u86 86),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u102 Z2388 102),Z6278,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),(R Z6898 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z707,Z4734,(R Z7709 u116 116),Z707⟩,⟨Z1712,(R Z5829 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z6556,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z7026,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,Z7051,(R u65 Z23 65)⟩,⟨(R u15 Z737 15),Z4772,(R Z7734 u104 104),(R u15 Z737 15)⟩,⟨(R u100 Z1853 100),(R Z5866 u56 56),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2645 u116 116),Z6587,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u100 Z182 100),Z3729,Z7163,(R u100 Z182 100)⟩,⟨Z952,Z4991,(R Z7816 u116 116),Z952⟩,⟨(R u42 Z2093 42),Z6079,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u113 Z2947 113),(R Z6692 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4000,Z7282,(R u24 Z372 24)⟩,⟨Z1274,(R (R Z5196 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u100 Z2273 100),Z6198,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3175,(R Z6832 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z593,(R (R Z4312 u22 22) u86 86),Z7578,Z593⟩,⟨Z1496,(R (R Z5414 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2478,Z6334,Z2478,Z2478⟩,⟨(R u127 Z3294 127),Z6936,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7081,(R u1 Z42 1)⟩,⟨Z758,(R (R (R Z4796 u22 22) u56 56) u86 86),(R (R Z7751 u104 104) u116 116),Z758⟩,⟨(R u102 Z1899 102),Z5968,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),Z6611,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,Z7183,(R u65 Z221 65)⟩,⟨(R u24 Z983 24),Z5050,Z7833,(R u24 Z983 24)⟩,⟨(R u42 Z2141 42),Z6102,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3002,Z6712,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z4104,Z7349,(R u1 Z423 1)⟩,⟨(R u90 Z1331 90),Z5301,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2319,Z6220,Z2319,Z2319⟩,⟨Z3212,Z6862,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R Z7612 u104 104),(R u15 Z622 15)⟩,⟨Z1536,(R Z5640 u56 56),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6447,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z6986,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7124,(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4890,Z7768,(R u79 Z790 79)⟩,⟨(R u102 Z1970 102),Z6012,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),(R Z6636 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z275,Z3830,Z7225,Z275⟩,⟨(R Z1071 u86 86),(R (R (R Z5085 u22 22) u56 56) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2158 42),Z6135,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3062 127),Z6737,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4192 u22 22) u86 86),(R Z7382 u104 104),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5341 u22 22) u86 86),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨Z3229,Z6883,Z3229,Z3229⟩⟩,⟨⟨Z689,Z4692,Z7693,Z689⟩,⟨(R u92 Z1644 92),Z5746,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2538 113),Z6538,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R Z7006 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R Z7142 u116 116),Z141⟩,⟨(R (R Z886 u22 22) u26 26),Z4916,(R Z7795 u116 116),(R (R Z886 u22 22) u26 26)⟩,⟨Z2016,Z6038,Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z6664 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7254 u116 116),(R u79 Z341 79)⟩,⟨(R u24 Z1187 24),(R Z5169 u56 56),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2237,Z6162,Z2237,Z2237⟩,⟨(R u92 Z3113 92),(R Z6761 u116 116),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4268 u22 22) u86 86),Z7445,(R u79 Z545 79)⟩,⟨(R u92 Z1445 92),(R (R Z5371 u22 22) u86 86),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2397 u106 106),Z6286,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z713,Z4746,(R Z7714 u104 104),Z713⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6562,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3460,(R Z7031 u116 116),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7036,(R u1 Z5 1)⟩,⟨Z718,(R (R Z4752 u22 22) u86 86),Z7722,Z718⟩,⟨(R Z1787 u36 36),(R Z5854 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6568,Z2594,Z2594⟩⟩,⟨⟨(R Z163 u36 36),Z3691,(R Z7149 u116 116),(R Z163 u36 36)⟩,⟨(R u90 Z905 90),(R (R Z4937 u22 22) u86 86),(R (R Z7800 u104 104) u116 116),(R u90 Z905 90)⟩,⟨(R Z2027 u104 104),Z6063,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6672,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z3881,Z7267,Z353⟩,⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),Z5183,(R (R u24 (R Z1205 u22 22) 24) u56 56),(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩,⟨(R u42 Z2243 42),Z6168,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3128 63),(R Z6786 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4297 u22 22) u86 86),Z7451,(R u79 Z557 79)⟩,⟨Z1457,(R (R Z5396 u22 22) u86 86),Z1457,Z1457⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6306,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z6912,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7062,(R u65 Z30 65)⟩,⟨(R u79 Z745 79),(R Z4781 u56 56),Z7740,(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5872 u56 56),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R Z2671 u36 36),Z6594,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3746,Z7168,(R u100 Z187 100)⟩,⟨Z966,Z5030,(R Z7822 u104 104),Z966⟩,⟨Z2125,Z6088,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6699,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4048,(R Z7287 u116 116),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5204 u22 22) u86 86),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2278,Z6204,Z2278,Z2278⟩,⟨Z3195,Z6837,Z3195,Z3195⟩⟩,⟨⟨(R u92 Z603 92),(R Z4360 u56 56),(R Z7590 u104 104),(R u92 Z603 92)⟩,⟨Z1504,(R Z5461 u56 56),Z1504,Z1504⟩,⟨(R Z2502 u104 104),Z6344,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),Z6962,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3604,(R Z7100 u104 104),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4837,(R Z7756 u116 116),(R u15 Z763 15)⟩,⟨Z1917,Z5994,Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R Z6619 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,Z7191,(R u65 Z233 65)⟩,⟨(R u92 Z1004 92),(R Z5055 u56 56),Z7842,(R u92 Z1004 92)⟩,⟨(R u42 Z2146 42),Z6112,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3018,Z6721,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4128 u22 22) u86 86),Z7357,(R u65 Z441 65)⟩,⟨Z1341,(R Z5311 u56 56),Z1341,Z1341⟩,⟨Z2342,Z6228,Z2342,Z2342⟩,⟨Z3218,(R Z6867 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),Z4628,Z7622,(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),Z5701,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),Z6499,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z6991,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7129,(R u1 Z104 1)⟩,⟨Z810,Z4896,(R Z7780 u104 104),Z810⟩,⟨(R u102 Z1975 102),(R Z6020 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u86 86),(R (R Z6644 u104 104) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z291 102),Z3848,(R Z7241 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z1130 24),Z5134,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2211,(R Z6143 u104 104),Z2211,Z2211⟩,⟨Z3074,Z6742,Z3074,Z3074⟩⟩,⟨⟨(R u90 Z497 90),Z4232,Z7390,(R u90 Z497 90)⟩,⟨(R u92 Z1429 92),(R (R Z5351 u22 22) u86 86),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2372 u38 38),(R Z6266 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3242 63),Z6891,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,(R Z4712 u56 56),Z7700,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5752,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6544 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z7016 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7043,(R u1 Z12 1)⟩,⟨Z722,Z4763,Z7726,Z722⟩,⟨(R u100 Z1797 100),Z5858,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2598 49),(R Z6574 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3697,(R Z7154 u104 104),(R Z167 u36 36)⟩,⟨Z926,(R (R Z4944 u22 22) u86 86),Z7804,Z926⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6068,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u49 Z2920 49),(R Z6680 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z360,Z3886,(R (R Z7275 u104 104) u116 116),Z360⟩,⟨(R Z1260 u26 26),Z5188,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2249,Z6176,Z2249,Z2249⟩,⟨(R u127 Z3153 127),(R Z6811 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z576,(R (R (R Z4301 u22 22) u56 56) u86 86),(R (R Z7471 u104 104) u116 116),Z576⟩,⟨Z1481,(R (R Z5407 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6312,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6916,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3553,Z7067,Z35⟩,⟨(R u79 Z749 79),(R (R Z4786 u22 22) u86 86),Z7744,(R u79 Z749 79)⟩,⟨Z1886,Z5955,Z1886,Z1886⟩,⟨(R u49 Z2701 49),Z6599,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3760,Z7172,(R u1 Z199 1)⟩,⟨(R u24 Z971 24),Z5035,(R Z7826 u104 104),(R u24 Z971 24)⟩,⟨(R Z2133 u106 106),(R Z6092 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2976,(R Z6704 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4060 u22 22) u86 86),Z7292,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5210,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u100 Z2288 100),Z6210,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3199,Z6842,Z3199,Z3199⟩⟩,⟨⟨(R u92 Z608 92),Z4448,Z7595,(R u92 Z608 92)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5503 u56 56),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z6967,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z7106,(R u65 Z67 65)⟩,⟨(R u15 Z767 15),Z4854,(R Z7760 u116 116),(R u15 Z767 15)⟩,⟨(R u102 Z1957 102),Z5999,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6624,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z244,Z3810,Z7196,Z244⟩,⟨(R Z1045 u22 22),(R (R Z5075 u22 22) u86 86),(R Z7846 u116 116),(R Z1045 u22 22)⟩,⟨(R u42 Z2150 42),Z6126,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3037 63),Z6726,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4160,Z7361,(R u65 Z450 65)⟩,⟨(R u92 Z1369 92),(R (R Z5319 u22 22) u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2347,Z6234,Z2347,Z2347⟩,⟨Z3222,Z6874,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R Z4637 u56 56),Z7629,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5726,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6508 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,Z6997,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,Z7133,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4900,Z7786,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1980,Z6027,Z1980,Z1980⟩,⟨(R u127 Z2837 127),(R Z6651 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,Z7246,(R u15 Z309 15)⟩,⟨Z1171,Z5143,Z1171,Z1171⟩,⟨Z2218,Z6152,Z2218,Z2218⟩,⟨(R Z3095 u28 28),Z6746,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z512,(R Z4244 u56 56),(R Z7396 u116 116),Z512⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5361 u22 22) u86 86),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u102 Z2382 102),Z6274,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z6895,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,(R Z4724 u56 56),Z7704,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5826,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6552,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3443,(R Z7020 u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7048,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z4767,(R Z7730 u116 116),(R u15 Z730 15)⟩,⟨Z1817,(R Z5863 u56 56),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3719,Z7159,(R u100 Z177 100)⟩,⟨Z948,(R (R Z4950 u22 22) u86 86),Z7811,Z948⟩,⟨Z2083,(R Z6074 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6688,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,(R (R Z3986 u22 22) u86 86),Z7279,Z366⟩,⟨(R u90 Z1267 90),Z5192,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2258 42),Z6194,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3164 127),Z6829,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4306 u22 22) u86 86),Z7485,(R Z589 u28 28)⟩,⟨Z1493,(R (R Z5411 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2475,(R Z6322 u104 104),Z2475,Z2475⟩,⟨(R u127 Z3291 127),(R Z6929 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z7077,(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R (R Z4793 u22 22) u86 86),(R Z7748 u104 104),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z5962,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6604 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3764,Z7180,(R u1 Z212 1)⟩,⟨(R u24 Z977 24),Z5045,(R (R Z7830 u104 104) u116 116),(R u24 Z977 24)⟩,⟨(R u42 Z2138 42),Z6098,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2992,Z6709,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4092,Z7343,(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5289 u56 56),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2312,Z6216,Z2312,Z2312⟩,⟨Z3203,Z6847,Z3203,Z3203⟩⟩,⟨⟨Z618,Z4468,(R Z7605 u104 104),Z618⟩,⟨Z1530,Z5607,Z1530,Z1530⟩,⟨(R u49 Z2515 49),Z6436,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,Z6983,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7121 u104 104),(R u65 Z71 65)⟩,⟨(R u79 Z787 79),Z4878,Z7765,(R u79 Z787 79)⟩,⟨(R u102 Z1967 102),(R Z6004 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6631 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3816,Z7200,(R (R Z271 u22 22) u38 38)⟩,⟨Z1064,(R (R Z5082 u22 22) u86 86),(R Z7850 u116 116),Z1064⟩,⟨(R u42 Z2154 42),Z6130,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3056 127),Z6730,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4176,(R Z7378 u104 104),(R u42 Z463 42)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5325 u22 22) u86 86),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2352,Z6250,Z2352,Z2352⟩,⟨Z3226,Z6880,Z3226,Z3226⟩⟩,⟨⟨Z671,Z4678,Z7689,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5739,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6534,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7001,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,Z7137,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4909,Z7792,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,Z6032,Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,Z7251,(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z5166,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R Z6158 u116 116),Z2229,Z2229⟩,⟨(R u92 Z3107 92),(R Z6757 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4256 u22 22) u86 86),(R Z7437 u104 104),(R u15 Z531 15)⟩,⟨(R u92 Z1438 92),(R (R Z5368 u22 22) u86 86),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u102 Z2389 102),Z6280,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),Z6899,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,(R (R Z4735 u22 22) u86 86),Z7710,Z708⟩,⟨(R (R Z1735 u36 36) u38 38),Z5830,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2551 49),(R Z6558 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,Z7027,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,Z7052,(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4773,Z7735,(R u15 Z741 15)⟩,⟨(R u100 Z1859 100),Z5868,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2656,Z6588,Z2656,Z2656⟩⟩,⟨⟨(R u100 Z183 100),Z3733,(R Z7164 u116 116),(R u100 Z183 100)⟩,⟨Z960,Z5001,Z7817,Z960⟩,⟨Z2102,Z6080,Z2102,Z2102⟩,⟨(R u113 Z2952 113),Z6694,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z373 24),Z4020,Z7283,(R u24 Z373 24)⟩,⟨Z1280,(R (R Z5197 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2274,Z6199,Z2274,Z2274⟩,⟨Z3177,Z6833,Z3177,Z3177⟩⟩,⟨⟨(R u92 Z594 92),Z4320,(R Z7581 u104 104),(R u92 Z594 92)⟩,⟨Z1497,(R (R (R Z5415 u22 22) u56 56) u86 86),Z1497,Z1497⟩,⟨Z2479,Z6336,Z2479,Z2479⟩,⟨(R u127 Z3295 127),(R Z6939 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7096,(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R (R Z4797 u22 22) u86 86),(R Z7752 u104 104),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z5970,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),Z6612,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,Z7184,(R u65 Z225 65)⟩,⟨Z986,(R Z5051 u56 56),Z7836,Z986⟩,⟨(R u42 Z2142 42),Z6104,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u90 Z3004 90),Z6713,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4112 u56 56),Z7352,(R u1 Z426 1)⟩,⟨(R u90 Z1332 90),Z5303,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2326,(R Z6222 u116 116),Z2326,Z2326⟩,⟨Z3213,(R Z6863 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),Z4500,(R Z7613 u104 104),(R u15 Z634 15)⟩,⟨(R u90 Z1538 90),Z5643,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2519 49),Z6448,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3351,Z6987,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z7125 u116 116),(R u1 Z90 1)⟩,⟨(R u79 Z791 79),(R Z4891 u56 56),Z7770,(R u79 Z791 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6015,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2790,(R Z6639 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z277 102),Z3842,Z7226,(R u102 Z277 102)⟩,⟨(R Z1072 u86 86),(R (R Z5086 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6738,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,Z4194,Z7386,Z486⟩,⟨(R u92 Z1425 92),(R (R Z5346 u22 22) u86 86),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u42 Z2360 42),Z6258,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3232 63),Z6884,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,Z4694,(R Z7694 u116 116),Z690⟩,⟨(R u92 Z1645 92),(R Z5747 u56 56),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2539 113),Z6539,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3413,Z7007,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z7144,Z146⟩,⟨(R Z887 u22 22),Z4917,Z7796,(R Z887 u22 22)⟩,⟨Z2019,Z6040,Z2019,Z2019⟩,⟨Z2855,Z6667,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3876,Z7255,(R u79 Z343 79)⟩,⟨(R u24 Z1188 24),Z5170,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2238,Z6163,Z2238,Z2238⟩,⟨(R u92 Z3116 92),Z6762,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4270 u22 22) u86 86),(R Z7446 u104 104),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5372 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2401,Z6288,Z2401,Z2401⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,(R Z4748 u56 56),(R (R Z7715 u104 104) u116 116),Z714⟩,⟨Z1782,Z5834,Z1782,Z1782⟩,⟨(R u113 Z2575 113),Z6563,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,Z7032,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,Z7037,(R u1 Z6 1)⟩,⟨Z719,Z4756,Z7723,Z719⟩,⟨(R Z1788 u36 36),Z5855,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z6570,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3692,Z7151,(R Z164 u36 36)⟩,⟨(R Z913 u86 86),(R (R Z4939 u22 22) u86 86),(R Z7801 u104 104),(R Z913 u86 86)⟩,⟨(R Z2028 u104 104),Z6064,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6675,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z354,Z3882,(R Z7272 u104 104),Z354⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u56 56),(R Z5184 u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56),(R (R u24 (R Z1208 u22 22) 24) u56 56)⟩,⟨(R u42 Z2245 42),Z6170,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3140 63),Z6807,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z562,(R (R Z4298 u22 22) u86 86),(R Z7461 u104 104),Z562⟩,⟨Z1466,(R (R Z5404 u22 22) u86 86),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6308,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z6913,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7063,(R u65 Z31 65)⟩,⟨(R u79 Z746 79),Z4782,(R Z7741 u104 104),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5942 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6595,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨Z188,Z3756,Z7169,Z188⟩,⟨Z967,Z5031,(R Z7823 u104 104),Z967⟩,⟨Z2128,(R Z6089 u116 116),Z2128,Z2128⟩,⟨Z2961,Z6700,Z2961,Z2961⟩⟩,⟨⟨(R Z401 u104 104),Z4052,Z7289,(R Z401 u104 104)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R (R Z5205 u22 22) u56 56) u86 86),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u100 Z2285 100),(R Z6206 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3196,Z6838,Z3196,Z3196⟩⟩,⟨⟨(R u92 Z605 92),Z4368,Z7592,(R u92 Z605 92)⟩,⟨Z1510,(R Z5485 u56 56),Z1510,Z1510⟩,⟨Z2503,Z6346,Z2503,Z2503⟩,⟨(R u127 Z3300 127),Z6963,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7102,(R u65 Z64 65)⟩,⟨(R u15 Z764 15),Z4838,Z7757,(R u15 Z764 15)⟩,⟨Z1923,Z5995,Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6620 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3797,Z7192,(R u65 Z237 65)⟩,⟨(R u92 Z1010 92),(R (R Z5057 u22 22) u86 86),(R Z7843 u116 116),(R u92 Z1010 92)⟩,⟨(R u42 Z2147 42),Z6118,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3024 63),Z6722,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,Z7358,(R u65 Z446 65)⟩,⟨(R Z1362 u28 28),(R (R Z5314 u22 22) u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2343,Z6230,Z2343,Z2343⟩,⟨Z3219,(R Z6868 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),Z4632,Z7625,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5704,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6500,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3363,(R Z6994 u104 104),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7130 u104 104),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4897,(R Z7781 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6022,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2806,(R Z6646 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3854,Z7243,(R Z294 u86 86)⟩,⟨Z1155,(R Z5135 u56 56),Z1155,Z1155⟩,⟨Z2212,(R Z6144 u104 104),Z2212,Z2212⟩,⟨Z3082,Z6743,Z3082,Z3082⟩⟩,⟨⟨(R u90 Z499 90),Z4236,Z7391,(R u90 Z499 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5352 u22 22) u86 86),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u102 Z2376 102),(R Z6268 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),Z6892,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4714,Z7701,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5823,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6547,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z7017 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7045,(R u1 Z14 1)⟩,⟨Z723,Z4764,(R Z7727 u116 116),Z723⟩,⟨(R u100 Z1798 100),Z5859,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),(R Z6575 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z173,Z3713,(R Z7156 u104 104),Z173⟩,⟨Z935,(R (R Z4946 u22 22) u86 86),Z7807,Z935⟩,⟨(R (R Z2052 u36 36) u38 38),Z6070,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6683,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3976,(R Z7276 u104 104),(R u24 Z363 24)⟩,⟨(R u90 Z1262 90),Z5189,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2252,Z6182,Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z6814,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z580,(R (R (R Z4302 u22 22) u56 56) u86 86),Z7479,Z580⟩,⟨Z1482,(R (R Z5408 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2454,Z6314,Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z6922,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,Z7071,(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R (R Z4787 u22 22) u86 86),(R Z7745 u116 116),(R u79 Z750 79)⟩,⟨Z1887,Z5956,Z1887,Z1887⟩,⟨(R u49 Z2705 49),Z6600,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z7173,(R u1 Z200 1)⟩,⟨Z973,Z5042,(R (R Z7827 u104 104) u116 116),Z973⟩,⟨(R Z2134 u106 106),Z6094,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2977 42),(R Z6706 u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4064,Z7297,(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5219 u56 56),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z2291 u106 106),Z6212,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3200,Z6844,Z3200,Z3200⟩⟩,⟨⟨(R u92 Z610 92),Z4452,Z7596,(R u92 Z610 92)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5506 u56 56),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2510 49),(R Z6423 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R Z6968 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7118,(R u65 Z68 65)⟩,⟨(R u15 Z768 15),(R Z4856 u56 56),Z7762,(R u15 Z768 15)⟩,⟨(R u102 Z1958 102),Z6000,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6625,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3811,Z7197,Z247⟩,⟨(R Z1046 u22 22),(R (R Z5076 u22 22) u86 86),(R Z7847 u116 116),(R Z1046 u22 22)⟩,⟨(R u42 Z2151 42),Z6127,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3045 127),Z6727,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7363 u104 104),(R u65 Z452 65)⟩,⟨(R u92 Z1375 92),(R (R Z5321 u22 22) u86 86),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2348,Z6236,Z2348,Z2348⟩,⟨Z3223,(R Z6875 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),(R Z4640 u56 56),(R Z7630 u116 116),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5727,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6512,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z6998 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R Z7134 u116 116),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4901 u56 56),Z7787,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1983,Z6028,Z1983,Z1983⟩,⟨(R u127 Z2840 127),(R Z6652 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,Z7247,(R u15 Z320 15)⟩,⟨Z1174,Z5144,Z1174,Z1174⟩,⟨Z2219,Z6154,Z2219,Z2219⟩,⟨(R Z3096 u28 28),Z6747,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z518 15),Z4252,Z7397,(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5362 u22 22) u86 86),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u102 Z2383 102),Z6275,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),Z6896,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,(R Z4728 u56 56),(R Z7705 u104 104),Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5827,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),Z6554,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3445,(R Z7021 u104 104),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7049,(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R (R Z4768 u22 22) u86 86),(R Z7731 u116 116),(R u15 Z731 15)⟩,⟨(R u100 Z1846 100),Z5864,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2635 113),Z6583,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z179,Z3722,(R Z7160 u116 116),Z179⟩,⟨Z949,(R (R Z4951 u22 22) u86 86),Z7814,Z949⟩,⟨(R u42 Z2084 42),(R Z6075 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2943 113),(R Z6690 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z3988 u22 22) u86 86),(R Z7280 u116 116),(R u24 Z369 24)⟩,⟨(R u90 Z1268 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2261,Z6195,Z2261,Z2261⟩,⟨(R u127 Z3165 127),Z6830,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4308 u22 22) u86 86),(R Z7487 u116 116),(R Z590 u28 28)⟩,⟨Z1494,(R (R (R Z5412 u22 22) u56 56) u86 86),Z1494,Z1494⟩,⟨Z2476,(R Z6323 u104 104),Z2476,Z2476⟩,⟨(R u127 Z3292 127),Z6930,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7079 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),(R (R Z4794 u22 22) u86 86),(R Z7749 u104 104),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z5964,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2727 113),Z6607,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R Z7181 u104 104),(R u1 Z213 1)⟩,⟨Z980,Z5047,(R (R Z7831 u104 104) u116 116),Z980⟩,⟨(R u42 Z2139 42),Z6099,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u90 Z2995 90),Z6710,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,(R Z7346 u104 104),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5299,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2315,Z6218,Z2315,Z2315⟩,⟨Z3208,Z6854,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z619 15),Z4484,Z7610,(R u15 Z619 15)⟩,⟨(R u90 Z1532 90),Z5638,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2516 49),(R Z6440 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7122,Z87⟩,⟨(R u79 Z788 79),Z4879,(R Z7766 u116 116),(R u79 Z788 79)⟩,⟨(R u102 Z1968 102),Z6008,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,(R Z6632 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3817,(R Z7220 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1065,(R (R Z5083 u22 22) u86 86),Z7851,Z1065⟩,⟨(R u42 Z2155 42),Z6131,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3057 127),Z6731,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4188,(R (R Z7380 u104 104) u116 116),(R u42 Z472 42)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5326 u22 22) u86 86),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u42 Z2354 42),Z6252,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3227,(R Z6881 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z685,Z4680,(R Z7690 u104 104),Z685⟩,⟨Z1606,(R Z5740 u56 56),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6535,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z7002 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7139,(R u65 Z130 65)⟩,⟨Z864,Z4910,Z7793,Z864⟩,⟨Z2003,Z6034,Z2003,Z2003⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,Z7252,(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z5167,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,(R Z6159 u116 116),Z2230,Z2230⟩,⟨Z3109,Z6759,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4262 u22 22) u86 86),(R Z7441 u116 116),(R u79 Z539 79)⟩,⟨(R u92 Z1439 92),(R (R Z5369 u22 22) u86 86),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2390,(R Z6282 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z6900,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4740,(R Z7712 u104 104),Z710⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5831,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2572 113),(R Z6559 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R Z7028 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,Z7057,(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4778,Z7736,(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5869 u56 56),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6590 u116 116),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z184,Z3735,Z7165,Z184⟩,⟨Z961,Z5008,(R Z7818 u104 104),Z961⟩,⟨Z2109,Z6083,Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6695,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z4028,(R Z7284 u116 116),Z375⟩,⟨Z1287,(R (R Z5200 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2275,Z6200,Z2275,Z2275⟩,⟨Z3183,Z6834,Z3183,Z3183⟩⟩,⟨⟨(R u92 Z599 92),Z4340,(R Z7585 u116 116),(R u92 Z599 92)⟩,⟨Z1499,(R (R (R Z5416 u22 22) u56 56) u86 86),Z1499,Z1499⟩,⟨Z2492,(R Z6338 u116 116),Z2492,Z2492⟩,⟨(R u127 Z3296 127),Z6941,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,Z7097,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R (R Z4798 u22 22) u86 86),(R Z7753 u104 104),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z5990,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),Z6615,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z7185 u116 116),(R u65 Z226 65)⟩,⟨(R u24 Z989 24),Z5052,(R Z7837 u116 116),(R u24 Z989 24)⟩,⟨(R u42 Z2143 42),Z6106,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u90 Z3006 90),Z6714,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,Z7354,(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),(R Z5307 u56 56),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2327,(R Z6223 u116 116),Z2327,Z2327⟩,⟨Z3214,(R Z6864 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z643,(R Z4504 u56 56),(R Z7614 u104 104),Z643⟩,⟨(R u90 Z1539 90),Z5659,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2524 49),Z6494,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7126,(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4892,Z7774,(R u79 Z792 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6016,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2791 102),(R Z6640 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3843,Z7238,(R u102 Z282 102)⟩,⟨(R Z1074 u86 86),(R (R Z5087 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2191,Z6138,Z2191,Z2191⟩,⟨Z3068,Z6739,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z488 90),Z4196,Z7387,(R u90 Z488 90)⟩,⟨(R u92 Z1426 92),(R (R Z5348 u22 22) u86 86),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u42 Z2361 42),Z6260,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3235 63),Z6886,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4696,Z7695,Z691⟩,⟨(R Z1656 u88 88),Z5749,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3415,(R Z7009 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z147,Z3688,(R Z7145 u104 104),Z147⟩,⟨(R Z888 u26 26),Z4920,(R Z7797 u104 104),(R Z888 u26 26)⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R (R Z2906 u104 104) u116 116),Z6668,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,Z7256,(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),Z5178,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2240,Z6164,Z2240,Z2240⟩,⟨(R Z3118 u116 116),Z6768,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4272 u22 22) u86 86),Z7448,(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5393 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6290,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z6909,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,Z4749,(R Z7716 u104 104),Z715⟩,⟨Z1783,(R Z5835 u56 56),Z1783,Z1783⟩,⟨(R u113 Z2576 113),Z6564,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3463,Z7033,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38326 ok38326)
