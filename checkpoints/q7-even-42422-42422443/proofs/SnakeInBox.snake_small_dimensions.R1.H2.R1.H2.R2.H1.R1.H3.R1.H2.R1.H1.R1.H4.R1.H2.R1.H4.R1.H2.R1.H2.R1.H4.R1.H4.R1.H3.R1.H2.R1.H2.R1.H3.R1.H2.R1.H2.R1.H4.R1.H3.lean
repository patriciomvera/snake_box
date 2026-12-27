import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s32476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1062947375842476068) (lf 57349)) (node (lf 8486322021408760414342) (lf 837765192095219728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1777801) (lf 666607518017028104) (lf 1777801) (lf 1777801)) (node (lf 16577896691) (lf 1062972121162809418) (lf 16577896691) (lf 16577896691))) (node (node (lf 1384585) (lf 94568939094032) (lf 8707755008982864412714) (lf 1384585)) (node (lf 129754989961356) (lf 819740901605031964) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241853461) (lf 105013292859412) (lf 6241853461) (lf 6241853461)) (node (lf 16712114393) (lf 747672307484622856) (lf 16712114393) (lf 16712114393))) (node (node (lf 5838659591) (lf 1135014319756378152) (lf 9002956971651933814852) (lf 5838659591)) (node (lf 1387172460931350548) (lf 9150548923247225389096) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1826911) (lf 134153237332004) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 747674506507878412) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 117660831105102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 963870382258569270) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870068535266164902) (lf 1004411581171810364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 6936777493816350752788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3228003) (lf 972886377069330468) (lf 1597579)) (node (lf 15637749897) (lf 102262098051088) (lf 15637749897) (lf 15637749897)) (node (lf 1941707) (lf 1004418174752014344) (lf 1941707) (lf 1941707)) (node (lf 8121131109) (lf 990910671653404760) (lf 8121131109) (lf 8121131109))) (node (node (lf 80999653353768227677749252) (lf 10939531280) (lf 8707746006181656166450) (lf 80999653353768227677749252)) (node (lf 7583686701) (lf 981870487116922908) (lf 7583686701) (lf 7583686701)) (node (lf 135804250415315) (lf 1004413777510744084) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 8560036922513145774088) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319061) (lf 1135014320024813612) (lf 9002956974950468698186) (lf 1319061)) (node (lf 1499305) (lf 7084369473998944649260) (lf 1499305) (lf 1499305)) (node (lf 106994141370981130044981282) (lf 990896932522786854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 7231925394598193938444) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 119857707090010) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 981886979791339578) (lf 1581247) (lf 1581247)) (node (lf 1117020816129425576) (lf 909834883244310596) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391797) (lf 7748515297854340235284) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 1098997064119549988) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1117010363385823248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970471896088716) (lf 1004384090159480844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986896951) (lf 1099000919389798492) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154239499) (lf 864780749122306076) (lf 7748515319844572790844) (lf 3154239499)) (node (lf 7583834129) (lf 774711502401011752) (lf 7583834129) (lf 7583834129)) (node (lf 2040025) (lf 1098983322371915796) (lf 2040025) (lf 2040025)) (node (lf 114852675792889672121417788) (lf 7231970428395444469768) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 107214598160438) (lf 9003074078436385194076) (lf 14698127515)) (node (lf 103916399648923) (lf 963864885774172204) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 990896932791222314) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 774704900767711248) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 9150566950839874437184) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1098986069003329604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 8117540251321749930004) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 7969876236634862157862) (lf 13355901063)) (node (lf 4094009357) (lf 7084306414808068325404) (lf 4094009357) (lf 4094009357)) (node (lf 981902380672499858) (lf 945832893937762316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621024345) (lf 8707493781512778776584) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14161191059) (lf 878297596123529256) (lf 9003002003250161090620) (lf 14161191059)) (node (lf 1089971177395601554) (lf 7896044225443127574568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 111063492804644) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 9002956938666584981512) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 102265521045562) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 864786792409727022) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611204) (lf 945860937054306354) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 909808493555646484) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 981877083783626768) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630405) (lf 9298140915524447191126) (lf 1630405) (lf 1630405)) (node (lf 16980484269) (lf 1098987173548294214) (lf 16980484269) (lf 16980484269)) (node (lf 3195211) (lf 1044926379994693668) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 909830483788398628) (lf 90119)) (node (lf 22542605918217) (lf 95665028186128) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 860278797419986952) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 972892974609006674) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 100066497314832) (lf 9003001993354556440618) (lf 9597722763)) (node (lf 96218744414351) (lf 837755300114546716) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852499013) (lf 860280997248581652) (lf 7852499013) (lf 7852499013)) (node (lf 2056315) (lf 882780298319003656) (lf 2056315) (lf 2056315))) (node (node (lf 1499287) (lf 878304193461829676) (lf 9002983993249698086980) (lf 1499287)) (node (lf 11437512784544503578662) (lf 9298140890235679752232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 882782497342259212) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 10939662414) (lf 270359) (lf 270359)) (node (lf 139101174472877) (lf 1116992771199860790) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642281) (lf 990896933999181884) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 7969795161945964691476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3211625) (lf 1098987168514752548) (lf 872488965)) (node (lf 58827831877675) (lf 963875879145439248) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713357) (lf 990866691188293640) (lf 13624713357) (lf 13624713357)) (node (lf 139104933028069) (lf 1062968272133914712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887652997286160605188) (lf 136350381572112) (lf 8707773027779420438578) (lf 9887652997286160605188)) (node (lf 4362461201) (lf 1116978477548699676) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571222) (lf 972882532805312532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7453250292487068925960) (lf 2072701) (lf 2072701))) (node (node (lf 1319049) (lf 878307492130979886) (lf 8117540285406610391122) (lf 1319049)) (node (lf 2040001) (lf 9150422824656682041388) (lf 2040001) (lf 2040001)) (node (lf 1876163) (lf 1044957720237375526) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8707664920497642422284) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 13087146080) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 1135009369001033786) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1004418178778546244) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 8707745989688981749780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1062977062656868388) (lf 1105927)) (node (lf 3020251173) (lf 1117012562409111568) (lf 3020251173) (lf 3020251173)) (node (lf 12322920488879339913230) (lf 1004393985764278284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130791) (lf 1099005865245966440) (lf 16712130791) (lf 16712130791))) (node (node (lf 95667109314694) (lf 107212853477404) (lf 8707746011679214305340) (lf 95667109314694)) (node (lf 3959873587) (lf 6862972514117985091624) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 105014769303588) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 8560136001704948105224) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 100066497790006) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 9298140892434703007788) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852630117) (lf 1062954526829281322) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 9002956940865608237068) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 864776894657298448) (lf 303139) (lf 303139)) (node (lf 1876165) (lf 1135012667535917120) (lf 1876165) (lf 1876165)) (node (lf 68727060930605) (lf 1004413780866187334) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 8560280123490093989908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 8560262118987189125158) (lf 9740061023700435124228)) (node (lf 59927477723173) (lf 756690506821730332) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241853523) (lf 1004421473555382284) (lf 6241853523) (lf 6241853523)) (node (lf 13872496543863466164312) (lf 6272559592575707807752) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161240211) (lf 878304193193394216) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 4094058517) (lf 9150422822457658785832) (lf 4094058517) (lf 4094058517)) (node (lf 8389369947) (lf 122609640030244) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 8707908112678497615880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730843) (lf 1135014320964337722) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 963865985285799982) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 990896933328093234) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 1044916484390027284) (lf 3375389) (lf 3375389))) (node (node (lf 88858040197222780681601030) (lf 1134999473395925008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777863) (lf 1117010363386036310) (lf 1777863) (lf 1777863)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 846770192460890148) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1062952873400696868) (lf 1204357)) (node (lf 57727112241161) (lf 963870381587218448) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328513094792527882) (lf 1004400582565707784) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 1044950575089516626) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 105557411520528) (lf 7969840214434912895026) (lf 11476787339)) (node (lf 855780147877691534) (lf 864776896805077020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262711205956) (lf 846758100181942292) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8255332443) (lf 1044909887320260616) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159239) (lf 94568939520044) (lf 8707908145663846449220) (lf 12282159239)) (node (lf 16577388723) (lf 1116985074618597416) (lf 16577388723) (lf 16577388723)) (node (lf 12987084341976450695256) (lf 882810541465698342) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056383) (lf 1044912086343516172) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 981902379597906006) (lf 778267) (lf 778267)) (node (lf 1135012671898730668) (lf 7896071256936496496698) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13282196222757368004648) (lf 1044957721713770556) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 7231970434992514236436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1062960569982205988) (lf 1409392645)) (node (lf 102816082665643) (lf 1116998268757737488) (lf 102816082665643) (lf 102816082665643)) (node (lf 1941701) (lf 1044957718224109576) (lf 1941701) (lf 1941701)) (node (lf 136355885498596) (lf 1099000919121363032) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 95118293049477) (lf 756694358065217564) (lf 8707836078174203740210) (lf 95118293049477)) (node (lf 3020234769) (lf 6420241649148895789096) (lf 3020234769) (lf 3020234769)) (node (lf 6510288983) (lf 990873288258060308) (lf 6510288983) (lf 6510288983)) (node (lf 70926889492573) (lf 7231925392399170682888) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269787) (lf 95668451278894) (lf 9003002015344788996178) (lf 1269787)) (node (lf 33539064487979) (lf 864785692898099244) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 1099000915765919782) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 7969840193544191967244) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 138551552344160) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151776) (lf 105559559356480) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 1004423676336767044) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 7969903248337021779988) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 7231925408891845099558) (lf 4765048839)) (node (lf 33538124898341) (lf 138546787385360) (lf 33538124898341) (lf 33538124898341)) (node (lf 7718264915) (lf 860290892316508172) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 1099008059235991647) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 1116982328255512604) (lf 8560199080687033729084) (lf 10035172900632860393480)) (node (lf 7718002739) (lf 9150368779262130241576) (lf 7718002739) (lf 7718002739)) (node (lf 121510733439179) (lf 105015977410596) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 7969876220142187741192) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 1116987273641852972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 1004406082942500914) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 8707908114877520871436) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 1116978477548142608) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 981902372551442510) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 1004421477447696454) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 9003056024455457079316) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292932182022) (lf 95668450910254) (lf 7231925411090868355114) (lf 1188972292932182022)) (node (lf 130304812884139) (lf 774704904257503260) (lf 130304812884139) (lf 130304812884139)) (node (lf 6241804357) (lf 1044940126306500620) (lf 6241804357) (lf 6241804357)) (node (lf 136905775554777) (lf 7305577260705321746440) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1946329107) (lf 981877088682983464) (lf 8117477227315245695044) (lf 1946329107)) (node (lf 7852154901) (lf 8043645199630836695080) (lf 7852154901) (lf 7852154901)) (node (lf 6510321693) (lf 120952655151140) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 6567707499954620760076) (lf 1056887) (lf 1056887))) (node (node (lf 121508719763613) (lf 981891934036115520) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 1135002771931398190) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 1044957721042681906) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 864785690750451728) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637995657) (lf 136347495825504) (lf 15637995657) (lf 15637995657)) (node (lf 131407344877742) (lf 990902981514461258) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539279) (lf 1062942977795899428) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 990899676335603748) (lf 1204359)) (node (lf 7046766601) (lf 1135007169977434128) (lf 7046766601) (lf 7046766601)) (node (lf 14698504331) (lf 882780300131205128) (lf 14698504331) (lf 14698504331)) (node (lf 8389566579) (lf 1062972121699680338) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624500363) (lf 13086867472) (lf 9002857882564526833714) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 85768350056476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1004410478975811604) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 6936723444023752441864) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237141) (lf 94565516730412) (lf 9002956972751445442630) (lf 1237141)) (node (lf 9076653868811560468630) (lf 6862972516317008347180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 1004413778718703654) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958111) (lf 8707610877302113878028) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 117660831318102) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 15638257833) (lf 891820491177246788) (lf 15638257833) (lf 15638257833)) (node (lf 3244337) (lf 8560136008302017871892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 1098993765584617508) (lf 4630683653)) (node (lf 129205167038635) (lf 7516831760) (lf 129205167038635) (lf 129205167038635)) (node (lf 1941645) (lf 1098983321566609416) (lf 1941645) (lf 1941645)) (node (lf 8121147507) (lf 1062970471157170268) (lf 8121147507) (lf 8121147507))) (node (node (lf 774704907278172292) (lf 783715955829489692) (lf 9003001997752602951730) (lf 774704907278172292)) (node (lf 7583670289) (lf 774711500119310376) (lf 7583670289) (lf 7583670289)) (node (lf 1549304248956297302) (lf 1044957719029415956) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68726792364093) (lf 8117369107938839773192) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 9003002018643323879512) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 94564443078700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 9002857861673805905932) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346525) (lf 138551552344176) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 963875880890449984) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 8117513229723985657876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 8560136018197622521894) (lf 13355786375)) (node (lf 59926403964941) (lf 6346436651858344083484) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 1004410478438940684) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 6567671468958578475016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 8707836083671761879100) (lf 5570453523)) (node (lf 133602945163411) (lf 819747497601056808) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 107758515421220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 9002893888271801679880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85835946946058649289785356) (lf 963877535123947578) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 819750797209681966) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 891817741525762098) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 801722100888141844) (lf 3326217) (lf 3326217))) (node (node (lf 2751766533) (lf 819747494782369808) (lf 2751766533) (lf 2751766533)) (node (lf 98531217821735768159698950) (lf 138546787385422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127639725) (lf 1044943972181205062) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260743) (lf 882796790993436708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11342520455) (lf 89620666875920) (lf 7453367404769078444074) (lf 11342520455)) (node (lf 129754989961386) (lf 7084333436405832597532) (lf 129754989961386) (lf 129754989961386)) (node (lf 5570600981) (lf 1062926485121916940) (lf 5570600981) (lf 5570600981)) (node (lf 141303956283609) (lf 8117233999950018412552) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312403) (lf 92369916395560) (lf 7969939303522319876164) (lf 10537312403)) (node (lf 7852040213) (lf 9298023796645367906344) (lf 7852040213) (lf 7852040213)) (node (lf 14832853149) (lf 127558314950692) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 7969660049559096819724) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730829) (lf 107215269527616) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 7896071254737473241142) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 9002758786880050085908) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 94565516541968) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143173) (lf 127558314950719) (lf 15638143173) (lf 15638143173)) (node (lf 13577380161132323242088) (lf 1044946171204460618) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391829) (lf 891810587452260388) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 1098976173398310948) (lf 90117)) (node (lf 8486322024707295297670) (lf 864786790262095888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908873) (lf 1004384089891045384) (lf 1908873) (lf 1908873)) (node (lf 16846332147) (lf 1098989372571549770) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 107213926793232) (lf 8117513241818613563434) (lf 2885787659)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 7852466245) (lf 122605478903828) (lf 7852466245) (lf 7852466245)) (node (lf 17249018089) (lf 765686706262540296) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 8117540277710028996676) (lf 5838921751)) (node (lf 1499191) (lf 9298122875837170237480) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 134148203995172) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 765688905285795852) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 119859854393422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 963870383332311094) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 1004418178241675324) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7231925398996240449556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3309923) (lf 990900775847247908) (lf 1335443)) (node (lf 127554691580040) (lf 1116994970222805008) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663117) (lf 972882532000006152) (lf 1663117) (lf 1663117)) (node (lf 991349) (lf 1004423677678944344) (lf 991349) (lf 991349))) (node (node (lf 9887652990688889487364) (lf 13087014928) (lf 9002893911361545863218) (lf 9887652990688889487364)) (node (lf 4362461225) (lf 981870488190664732) (lf 4362461225) (lf 4362461225)) (node (lf 135804116164807) (lf 945860935041040404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 8707610875103090622472) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220745) (lf 819750800632234030) (lf 9002983996548232970314) (lf 1220745)) (node (lf 2039991) (lf 819749697698054188) (lf 2039991) (lf 2039991)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 7305712370893166362636) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 119859854573658) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1004413780731969604) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 7969876226739257507860) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 1044956066809085988) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1135024762163740688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 105012755988492) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798647) (lf 1062977068226936936) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301723147) (lf 878307490923020316) (lf 7969876248729490063420) (lf 5301723147)) (node (lf 11216124835161132335144) (lf 9150359772062875484200) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1794139) (lf 1099000914557960212) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 7453331357280361742344) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 9003074085033454960744) (lf 12550627475)) (node (lf 138001394393267) (lf 9150548925446248644652) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1004423674591936554) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 9002893890470824935436) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 783712100156669968) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 9298140903429819285568) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 8560262109091584475156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 7315365933) (lf 7895963154052764991516) (lf 7315365933) (lf 7315365933)) (node (lf 1089988771729391762) (lf 1004418175020449804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 9002641686692668473352) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 8707908141265799938108) (lf 12013723795)) (node (lf 1089973376418857106) (lf 8043618178033072422952) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321755) (lf 111057050353700) (lf 6510321755) (lf 6510321755)) (node (lf 9445872513900345131228) (lf 8560262102494514708488) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 107214866874426) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 864786793483468846) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 1004418177570586674) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 945837291111481364) (lf 3326221) (lf 3326221))) (node (node (lf 30239321546759) (lf 92365419511824) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564253893) (lf 117655261151318) (lf 14564253893) (lf 14564253893)) (node (lf 1135037413930598572) (lf 1098987168514957382) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244363) (lf 1062940778772611108) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 972880879511109668) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1116988373152940048) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081278475) (lf 1004393985495842824) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 1004421478253002834) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 107214597963792) (lf 8707908131370195288106) (lf 10403029131)) (node (lf 131403384971431) (lf 9150422815860589019164) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241689621) (lf 860285395295158292) (lf 6241689621) (lf 6241689621)) (node (lf 8389615731) (lf 891787497707962376) (lf 8389615731) (lf 8389615731))) (node (node (lf 1761431) (lf 864785697394393132) (lf 8560280149878373056580) (lf 1761431)) (node (lf 11437512784544503578646) (lf 92366493712424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827035) (lf 1004400584578973734) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 891789696731217932) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 13087146062) (lf 270351) (lf 270351)) (node (lf 139101174472861) (lf 1116992771199991862) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044900) (lf 990895278490615868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 8560090972305744085012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 972888576092618788) (lf 1409359877)) (node (lf 90068884532267570048622626) (lf 981890277923356688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15906611403) (lf 1004423672310235144) (lf 15906611403) (lf 15906611403)) (node (lf 1135043461982863588) (lf 1062968266563772504) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95118293049483) (lf 136352529055760) (lf 9002920932959310135346) (lf 95118293049483)) (node (lf 7583834159) (lf 1134992876326617116) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061472918) (lf 972858889748545556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 8560054936911655288840) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1777825) (lf 107214061289518) (lf 8707836095766389784658) (lf 1777825)) (node (lf 2039977) (lf 864785691690139692) (lf 2039977) (lf 2039977)) (node (lf 1876131) (lf 1062954526560845862) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 9002812825677532119052) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 136350381572192) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 1116994970223247418) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 972885278027612228) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 9002893894868871446548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1099005860212703268) (lf 1543577607)) (node (lf 4094009387) (lf 1135026961187029008) (lf 4094009387) (lf 4094009387)) (node (lf 1728595) (lf 860280996711710732) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1099005860212703327) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 89620667564060) (lf 9002893916859104002108) (lf 1140973577)) (node (lf 3691405331) (lf 7084333443002902364200) (lf 3691405331) (lf 3691405331)) (node (lf 67626072629275) (lf 105015306240036) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 8707709954294892953608) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 107214598438966) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 94565516967980) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 1062972119015325738) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 8707836057283482812428) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 981870486713761808) (lf 319523) (lf 319523)) (node (lf 1613957) (lf 1116998268758130752) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 1004418178912763974) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 8707854076080038838292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 9002983976757023670310) (lf 1188959098322862084)) (node (lf 59926403915789) (lf 9150341751067296202780) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973368901) (lf 990896930777956364) (lf 5973368901) (lf 5973368901)) (node (lf 13872528070710259417176) (lf 6567707497755597504520) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14161436819) (lf 864783498371137576) (lf 8117459212916736180292) (lf 14161436819)) (node (lf 7852236851) (lf 9297996775047603634216) (lf 7852236851) (lf 7852236851)) (node (lf 6241869853) (lf 118760074313764) (lf 6241869853) (lf 6241869853)) (node (lf 9335178535360133824700) (lf 9003056017858387312648) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521223348365) (lf 107215269249088) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575917) (lf 95665028595758) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 990889780932476978) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1062930883167944724) (lf 3391773) (lf 3391773))) (node (node (lf 88859811084653856798556166) (lf 783720896249823248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1908935) (lf 1135024762163953750) (lf 1908935) (lf 1908935)) (node (lf 7449731119) (lf 972888583004946506) (lf 7449731119) (lf 7449731119)) (node (lf 3440975) (lf 972870983906312228) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1098981670956531748) (lf 1335429)) (node (lf 2751766537) (lf 100062001020944) (lf 2751766537) (lf 2751766537)) (node (lf 12175328519691862294538) (lf 860290892048072712) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 1044950569250971730) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 105564055535632) (lf 8117414167024857743410) (lf 13624270987)) (node (lf 1071961176664260774) (lf 864776897878818844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711205908) (lf 1004406080929234964) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8255135803) (lf 1062924286098178056) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 107213927219244) (lf 9003056050843736145988) (lf 14429642887)) (node (lf 12282290327) (lf 1134999473396514856) (lf 12282290327) (lf 12282290327)) (node (lf 12986944728738600517664) (lf 1004410480183771174) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023663) (lf 1062926485121433612) (lf 2023663) (lf 2023663))) (node (node (lf 516111) (lf 117660831187030) (lf 516111) (lf 516111)) (node (lf 1135012671898730652) (lf 864793389479493690) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044840) (lf 1062954528037240892) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309867) (lf 7453331363877431509012) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1098989367538040868) (lf 2483134469)) (node (lf 96218878664843) (lf 1135012667535654928) (lf 96218878664843) (lf 96218878664843)) (node (lf 1613965) (lf 1062954524547579912) (lf 1613965) (lf 1613965)) (node (lf 138554908754148) (lf 1044956072647655516) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246853) (lf 878294296783290396) (lf 9002983983354093436978) (lf 10537246853)) (node (lf 7583670313) (lf 6715389554328785485864) (lf 7583670313) (lf 7583670313)) (node (lf 8120901719) (lf 1004423673115541524) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 7305712368694143107080) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 107214061568046) (lf 9003056058540317540434) (lf 3959660571)) (node (lf 67623924949035) (lf 864785693971841068) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 860285396771553322) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 8117414146134136815628) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 136350381572208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1597507) (lf 105560633098304) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 1044942878508122180) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 8560199058696801173524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 8560090982201348735014) (lf 9597689991)) (node (lf 24741897609229) (lf 136347495825424) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 1004406080392364044) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1116978477548462108) (lf 7969939299124273365052) (lf 1204243)) (node (lf 92487031319406406267060242) (lf 9297942731852075089960) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510733439131) (lf 103360468844580) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 8117450172732132589576) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 1135001672419770412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 882810542271004722) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 9003074034455920082956) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 1134992876326060048) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 117654187327566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 990900776048754758) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 9003074038853966594068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188972292932182020) (lf 107214866432035) (lf 8707664936990316838954) (lf 1188972292932182020)) (node (lf 130303739125901) (lf 774704905331245084) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852499027) (lf 1044912086343999500) (lf 7852499027) (lf 7852499027)) (node (lf 16712130805) (lf 7453151213295266594824) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946329107) (lf 981891932425502760) (lf 8560199085085080240196) (lf 1946329107)) (node (lf 4093943829) (lf 864783493874843688) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057693) (lf 122610311200804) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 6936642381429482881036) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 105564055797824) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 7084387493895012302902) (lf 4094009373) (lf 4094009373)) (node (lf 15638257863) (lf 1062954527366152242) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 7748380189865518874644) (lf 3440927) (lf 3440927))) (node (node (lf 127005338443943) (lf 94563234840592) (lf 127005338443943) (lf 127005338443943)) (node (lf 1777861) (lf 138546787516512) (lf 1777861) (lf 1777861)) (node (lf 62129856946281) (lf 990902975072010314) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 1098971775351734308) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1044942872669356068) (lf 1597575)) (node (lf 11342766217) (lf 864793387331960848) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173196812426) (lf 1004410478170505224) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389599349) (lf 1098993770618060882) (lf 8389599349) (lf 8389599349))) (node (node (lf 7453250302387237781643) (lf 117660831105040) (lf 7305793456577180106802) (lf 7453250302387237781643)) (node (lf 3154485289) (lf 963856088607408156) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215151174) (lf 891794096455729172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 7231871349203642138632) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237129) (lf 107213927350316) (lf 9003002008747719229510) (lf 1237129)) (node (lf 12953510057) (lf 7084333445201925619756) (lf 12953510057) (lf 12953510057)) (node (lf 843877) (lf 1004418176765280294) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 6936741460621285212172) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 1117010368419266646) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 102261024473146) (lf 516155) (lf 516155)) (node (lf 16712016101) (lf 891820484734795844) (lf 16712016101) (lf 16712016101)) (node (lf 3326257) (lf 8707709960891962720276) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 990910671452045348) (lf 4630814725)) (node (lf 102816082649227) (lf 981902372551442448) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906611397) (lf 1098953083654496264) (lf 15906611397) (lf 15906611397)) (node (lf 8121147495) (lf 1062970465587028060) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 878301993364799516) (lf 8707908135768241799218) (lf 1171471)) (node (lf 4362412049) (lf 7895981175048344272936) (lf 4362412049) (lf 4362412049)) (node (lf 16711885015) (lf 1062954525352886292) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 8560090965708674318344) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 878304194132918326) (lf 9003056061838852423768) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 94565516820524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 891817740988891178) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 7748515293456293724172) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830173) (lf 1135043456478969976) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 9150548936441364922432) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 8560235087493820203028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 8707709970787567370278) (lf 11208351879)) (node (lf 4094009381) (lf 6420223628153316507676) (lf 4094009381) (lf 4094009381)) (node (lf 133605092909203) (lf 891789698409218060) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 6936606350433440595976) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 774711505823563816) (lf 9002983988851651575868) (lf 10134659219)) (node (lf 133603213598867) (lf 819747498674798632) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 122608700391460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 9002902895471056437256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362575931) (lf 7084387489496965791790) (lf 4362575931) (lf 4362575931)) (node (lf 16443613413) (lf 891810589130145842) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 846758097832935444) (lf 3178765) (lf 3178765))) (node (node (lf 6778331173) (lf 837761893560287248) (lf 6778331173) (lf 6778331173)) (node (lf 15503909063) (lf 981902372954128470) (lf 15503909063) (lf 15503909063)) (node (lf 15906726061) (lf 1044957722384859206) (lf 15906726061) (lf 15906726061)) (node (lf 3293511) (lf 909818389160312868) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342520453) (lf 107212852920336) (lf 8560172049193664806954) (lf 11342520453)) (node (lf 129753983303820) (lf 783712103512260636) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852417045) (lf 1098983321835044876) (lf 7852417045) (lf 7852417045)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312389) (lf 107213658914856) (lf 8117513256112264724548) (lf 10537312389)) (node (lf 1387141673934684180) (lf 92366493564968) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 139103053766813) (lf 129755190755364) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007679) (lf 8559955859918876213260) (lf 1007679) (lf 1007679))) (node (node (lf 6936696433977169445004) (lf 1116998271643877440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187757) (lf 864791190456238134) (lf 106115557187757) (lf 106115557187757)) (node (lf 16577781959) (lf 882810542942093372) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 7231889370199221420052) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 1116987273641295888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564237449) (lf 860264503768612872) (lf 14564237449) (lf 14564237449)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251)) (node (lf 3424597) (lf 972875381952888868) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 882808885621522468) (lf 286725)) (node (lf 1384489) (lf 963865983540641808) (lf 1384489) (lf 1384489)) (node (lf 15638143113) (lf 105012487553032) (lf 15638143113) (lf 15638143113)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 95668450738192) (lf 8707836073776157229098) (lf 5033271307)) (node (lf 3154468903) (lf 7084387479601361141788) (lf 3154468903) (lf 3154468903)) (node (lf 5973254165) (lf 860278798225293332) (lf 5973254165) (lf 5973254165)) (node (lf 16712016089) (lf 801715503818375176) (lf 16712016089) (lf 16712016089))) (node (node (lf 1237139) (lf 878301994438541356) (lf 8560262135479863541828) (lf 1237139)) (node (lf 65424633258007) (lf 981877084186689576) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 134155384815652) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 801717702841630732) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 10939531342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 981884780768084022) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243881) (lf 972882535489667132) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211559) (lf 7305712375291212873748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3342691) (lf 1044943972181000228) (lf 1597587)) (node (lf 1400875) (lf 1135009369000722448) (lf 1400875) (lf 1400875)) (node (lf 14832722117) (lf 972852292678778888) (lf 14832722117) (lf 14832722117)) (node (lf 1024117) (lf 1044953873624399960) (lf 1024117) (lf 1024117))) (node (node (lf 9887652997286160605194) (lf 10939662352) (lf 9002902918560800620594) (lf 9887652997286160605194)) (node (lf 3154452497) (lf 9298140883638609985564) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571270) (lf 945837291984273428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 9002758780282980319240) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563844233) (lf 837765199141748782) (lf 9003002010946742485066) (lf 14563844233)) (node (lf 1581225) (lf 7084387488397454164012) (lf 1581225) (lf 1581225)) (node (lf 1925349) (lf 1044940128051331110) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7969795157547918180364) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 1135026965952036954) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 102262098362426) (lf 1564855) (lf 1564855)) (node (lf 7449976939) (lf 945863686705791044) (lf 7449976939) (lf 7449976939)) (node (lf 3522869) (lf 8117450179329202356244) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1062970465587003428) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 119853210615824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339946054) (lf 122604942032908) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986667575) (lf 1062977062656868447) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 8117450201319434911804) (lf 11745222795)) (node (lf 11216124835161132302352) (lf 9297933724652820332584) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51133398278219) (lf 105014500835364) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 7748479262460251439112) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 100066497658934) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 981879283209945132) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258181) (lf 1044940128319766570) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 819740897712504848) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 105560633245760) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 909835989198389318) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 8707836061681529323540) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 9002893904764476096550) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 8043537106642709839900) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 972882532268441612) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515496) (lf 666607514057605128) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161207443) (lf 878301994170105896) (lf 9003056046445689634876) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 837761896110571560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 122609103093796) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 9002983960264349253640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186389) (lf 1116999922454822970) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 9150449847353957941294) (lf 8389107771) (lf 8389107771)) (node (lf 7449944167) (lf 972882534818578482) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 972858889278357524) (lf 3457297) (lf 3457297))) (node (node (lf 56628540153895) (lf 92366493253648) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637995717) (lf 1117010363385905238) (lf 15637995717) (lf 15637995717)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 1098969576328445988) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 990895278289027108) (lf 1106053)) (node (lf 2751782921) (lf 1135002771930857488) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519692063694914) (lf 860280996443275272) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 102265520603152) (lf 9003074050948594499626) (lf 11476770955)) (node (lf 131403384971407) (lf 9297996768450533867548) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852498965) (lf 1004400583371014164) (lf 7852498965) (lf 7852498965)) (node (lf 8389615707) (lf 972852292208590856) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 878307491996762156) (lf 8707854102468317904964) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 1116985074618466344) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827031) (lf 860290894061338662) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 972854491231846412) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 136352529055822) (lf 778273) (lf 778273)) (node (lf 139100905906333) (lf 1135007169977909302) (lf 139100905906333) (lf 139100905906333)) (node (lf 108807751488355205487820840) (lf 1004423675799896124) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 8707664924895688933396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 990902974870536228) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 105559559241744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832722061) (lf 1044940126038065160) (lf 14832722061) (lf 14832722061)) (node (lf 1135043461982863588) (lf 1062972122102333528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246859) (lf 138549404860432) (lf 9002956961756329164850) (lf 10537246859)) (node (lf 7583686673) (lf 1116978477548830748) (lf 7583686673) (lf 7583686673)) (node (lf 9076798001593970114710) (lf 1004421474092253204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 8707628889501600137224) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1777801) (lf 963877534318641198) (lf 9002984000946279481426) (lf 1777801)) (node (lf 136352328237224) (lf 7896071249239915102252) (lf 136352328237224) (lf 136352328237224)) (node (lf 1925351) (lf 1062972118746890278) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 7231970430594467725324) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 136352529055840) (lf 1826967) (lf 1826967)) (node (lf 12953559201) (lf 1135009369001164858) (lf 12953559201) (lf 12953559201)) (node (lf 8255266891) (lf 1004421477313478724) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 8707754996888236507156) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 1099008059235991588) (lf 2617319431)) (node (lf 3020251149) (lf 7516979216) (lf 3020251149) (lf 3020251149)) (node (lf 6107619411) (lf 860285394758287372) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 1099005867393450088) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 107212853608476) (lf 8707755018878469062716) (lf 1140957193)) (node (lf 7717969971) (lf 783718700582027304) (lf 7717969971) (lf 7717969971)) (node (lf 104575551798932480008470554) (lf 122607492284452) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180221) (lf 9002857859474782650376) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 1116992774085738550) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 1116987273641721900) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 1098983323848310826) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 9002983962463372509196) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 85768349646864) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 1135012667536048192) (lf 15369543813) (lf 15369543813)) (node (lf 110016824881924623630630956) (lf 972886383981690950) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227973) (lf 9003001981259928535060) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9003056034351061729318) (lf 9740061023700435124228)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852466259) (lf 990868890211549196) (lf 7852466259) (lf 7852466259)) (node (lf 13872528070710125199448) (lf 6936642379230459625480) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 7748434236364146507923) (lf 878307491728326696) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 864783492666884136) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605853) (lf 122610042732580) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 9003074032256896827400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638229) (lf 963875884313002048) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575901) (lf 1116988373153349678) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 1004423675128807474) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 1098959680723779604) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 819749693805658128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630345) (lf 1117012562409160794) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 972888576562495562) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 990885382684229668) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 945863679390810148) (lf 1597573)) (node (lf 7046766629) (lf 100063074762768) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385788735498) (lf 1004406080123928584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 1044957723190165586) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 105557613084688) (lf 8560136024794692288562) (lf 11476885643)) (node (lf 1071961176664260750) (lf 9150449837458353291292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 1098953083654012936) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 94565516541987) (lf 9003074065242245660740) (lf 14429905047)) (node (lf 16577388711) (lf 9298275998224501112872) (lf 16577388711) (lf 16577388711)) (node (lf 106390194929471084095537184) (lf 891817740720455718) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 1098955282677268492) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 117655261069347) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135011022429847708) (lf 864793390553235514) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13282196226605860028456) (lf 1062972120223285308) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326251) (lf 7969840197942238478356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 972892974139195428) (lf 4630618117)) (node (lf 129204361732267) (lf 117653516173328) (lf 129204361732267) (lf 129204361732267)) (node (lf 1941725) (lf 1062924286098661384) (lf 1941725) (lf 1941725)) (node (lf 138555110105316) (lf 1044956066809110620) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11610988677) (lf 774708756574732316) (lf 8560280139982768406578) (lf 11610988677)) (node (lf 4362444817) (lf 6862963506918730334248) (lf 4362444817) (lf 4362444817)) (node (lf 66526963769431) (lf 1044940126843371540) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366077) (lf 7748434226463977652232) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 8560280160873489334360) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 9150449846254446313516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 8560136003903971360780) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 136352529055856) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 8043744292016778559552) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 1044942872669577284) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 9002920916466635718676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 7231970444888118886438) (lf 10134560903)) (node (lf 59926403964965) (lf 138546787516432) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 882810539720867852) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 630578717038575624) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 9002956967253887303740) (lf 3422724115)) (node (lf 102816619585683) (lf 6863008542915004121128) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 122608163455012) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 8560172030501967134728) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 878307492936286266) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 9298276000423524368428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906709733) (lf 882803389875388466) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 747678904554389524) (lf 3227913) (lf 3227913))) (node (node (lf 1466531) (lf 774711497837576208) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 119853210615886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358828) (lf 1004423676470984774) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211591) (lf 801731996492808228) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342520455) (lf 107215269134371) (lf 8707709972986590625834) (lf 11342520455)) (node (lf 130304812884109) (lf 9150359765465805717532) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241804309) (lf 1044957718492545036) (lf 6241804309) (lf 6241804309)) (node (lf 16712130793) (lf 7748299118475156291592) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946329093) (lf 92369916264488) (lf 8707773037675025088580) (lf 1946329093)) (node (lf 7852236837) (lf 864783494948585512) (lf 7852236837) (lf 7852236837)) (node (lf 8389369885) (lf 127556167467044) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 107215269396544) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 15638257831) (lf 1062972119552196658) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 7969741118750436147220) (lf 3490079) (lf 3490079))) (node (node (lf 100616656707719) (lf 963864884028997648) (lf 100616656707719) (lf 100616656707719)) (node (lf 1908933) (lf 1135043453861691488) (lf 1908933) (lf 1908933)) (node (lf 7584211053) (lf 1004423676739420234) (lf 7584211053) (lf 7584211053)) (node (lf 3227987) (lf 846774590507466788) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1062957271447273508) (lf 1204363)) (node (lf 15637749927) (lf 963872580610506768) (lf 15637749927) (lf 15637749927)) (node (lf 1663173) (lf 1004411577682149384) (lf 1663173) (lf 1663173)) (node (lf 8389599349) (lf 1099000918718709842) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155085) (lf 119857706909712) (lf 8117450195821876772914) (lf 1155085)) (node (lf 4362461229) (lf 963856089681149980) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151126) (lf 1004411578487455764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 7969741112153366380552) (lf 16846315739) (lf 16846315739))) (node (node (lf 1777815) (lf 1116999921515298860) (lf 9003074066341757288518) (lf 1777815)) (node (lf 1581239) (lf 783720900679024684) (lf 1581239) (lf 1581239)) (node (lf 876645) (lf 972882534013272102) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 8560054939110678544396) (lf 1827007) (lf 1827007))) (node (node (lf 1564833) (lf 1135024766928781398) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 963872581281824826) (lf 516151) (lf 516151)) (node (lf 15638241449) (lf 1004411581708681284) (lf 15638241449) (lf 15638241449)) (node (lf 3162419) (lf 9002857866071852417044) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 1044953867785797668) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 117654187327504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832672909) (lf 860268902083624972) (lf 14832672909) (lf 14832672909)) (node (lf 8121147479) (lf 1062972122370768988) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 9003056040948131495986) (lf 3154255887)) (node (lf 7583834153) (lf 8043555127638289121320) (lf 7583834153) (lf 7583834153)) (node (lf 1777879) (lf 1062930883168428052) (lf 1777879) (lf 1777879)) (node (lf 114852675792889672658419772) (lf 8707664918298619166728) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 864791194952532022) (lf 9003074076237361938520) (lf 10537361547)) (node (lf 94905178124557991190806554) (lf 8043744281021662281772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8929278100447367282850) (lf 1004411579963850794) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634752) (lf 7969876222341210996748) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 4362346513) (lf 1135043458626453624) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 981890278326222912) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 1062972120760156228) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 8707809040083765051412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 9002857875967457067046) (lf 13355835527)) (node (lf 3020201997) (lf 6715371533333206204444) (lf 3020201997) (lf 3020201997)) (node (lf 133605361344659) (lf 1004411577950584844) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440295513) (lf 7231754255613330292744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 878296496611885096) (lf 8560280145480326545468) (lf 10403094675)) (node (lf 837769598262853778) (lf 9297978760649094119464) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 108864469516324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 9002920909869565952008) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 102265520914490) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 837765195719196718) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676933) (lf 1004411580500721714) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 882786895388770324) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 864783491727163408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036103) (lf 981902374027870294) (lf 14430036103) (lf 14430036103)) (node (lf 16980484325) (lf 1062958370959122502) (lf 16980484325) (lf 16980484325)) (node (lf 3342663) (lf 972868784883023908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 92369915805712) (lf 8707746001783609655338) (lf 1122437)) (node (lf 1062952877763674252) (lf 783712104586002460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6241853509) (lf 1098955282677751820) (lf 6241853509) (lf 6241853509)) (node (lf 136905641238745) (lf 8707529810309797806088) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85771907383428) (lf 1116985077504344104) (lf 8560235113882099269700) (lf 85771907383428)) (node (lf 1387172460931465252) (lf 963862685677174824) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 16980353181) (lf 129749620613156) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 8707529812508821061644) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 1135012670153392192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 864791191529979958) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781927) (lf 882808887433527356) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 8707628896098669903892) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707362447522) (lf 1135001672419213328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15637979273) (lf 630578720997998600) (lf 15637979273) (lf 15637979273)) (node (lf 7852679219) (lf 1062960575552520266) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 990889780730806308) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 891816085010481188) (lf 548869)) (node (lf 2751782949) (lf 95663954444304) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874094915720) (lf 122604673597448) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16443662515) (lf 972892981051457618) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 107214061027344) (lf 9002983978956046925866) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 837755299040804892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852466197) (lf 1004393986301149204) (lf 7852466197) (lf 7852466197)) (node (lf 9445854497302812360920) (lf 846751500763168776) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237127) (lf 837764099630121004) (lf 8707836088069808390212) (lf 1237127)) (node (lf 11437260579116744491030) (lf 981877085260431400) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778327) (lf 1004396186532397094) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 846753699786424332) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 13087014990) (lf 270363) (lf 270363)) (node (lf 106115557073053) (lf 100063075106870) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500754985) (lf 1004421476776607804) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 7748434233061047418900) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 1062958370958917668) (lf 7158066364012550996100)) (node (lf 32438613270539) (lf 105558351282192) (lf 32438613270539) (lf 32438613270539)) (node (lf 15906463941) (lf 1004421473286946824) (lf 15906463941) (lf 15906463941)) (node (lf 139104933028083) (lf 1044957723592818776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997285959254020) (lf 13087146000) (lf 8560199075189475590194) (lf 9887652997285959254020)) (node (lf 7583686697) (lf 85769423945756) (lf 7583686697) (lf 7583686697)) (node (lf 8191327264458147414166) (lf 1004418175557320724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 7231889363602151653384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1777813) (lf 864786796906020910) (lf 9003074068540780544074) (lf 1777813)) (node (lf 16711688361) (lf 837764096207568940) (lf 16711688361) (lf 16711688361)) (node (lf 1990885) (lf 1044926379995160614) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 8560090967907697573900) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 10939662432) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 1116994970223116346) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 945863680263340100) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 8560172037099036901396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 882786900221427845) (lf 3408249) (lf 1098999263142838308) (lf 882786900221427845)) (node (lf 1417261) (lf 119854284357648) (lf 1417261) (lf 1417261)) (node (lf 12322920488879339945998) (lf 860278797688422412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 1062977070374420584) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 8560172059089269456956) (lf 11745222791)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 122606686879780) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 8117414143935113560072) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 107214598307894) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 981879284283686956) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 1044957720505810986) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 7969939272735994298380) (lf 3252619) (lf 3252619))) (node (node (lf 1581217) (lf 837755296490422288) (lf 1581217) (lf 1581217)) (node (lf 1459221259480481796) (lf 1116998268757999680) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 909835982755938374) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 9002983966861419020308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3441023) (lf 9002956955159259398182) (lf 1122313)) (node (lf 33538124849165) (lf 756690505747988508) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 972854491702034444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515480) (lf 6124985639985762959368) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 4094058533) (lf 837761897184313384) (lf 4094058533) (lf 4094058533)) (node (lf 53332555816989) (lf 115461539381284) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 9003001974662858768392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 9298023799943902789678) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 1004421476105519154) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 990873288056274964) (lf 3490065) (lf 3490065))) (node (node (lf 56628003266567) (lf 1116985074618007568) (lf 56628003266567) (lf 56628003266567)) (node (lf 13356277897) (lf 1135024762163822678) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 945866978798223434) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 801734195516096548) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1044938474622779428) (lf 1138821)) (node (lf 7046766631) (lf 864791188308672528) (lf 7046766631) (lf 7046766631)) (node (lf 12175256455500754599946) (lf 860285394489851912) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 107214866432016) (lf 7231970451485188653106) (lf 13624254603)) (node (lf 131403384938639) (lf 8043645193033766928412) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852302357) (lf 860290892853379092) (lf 7852302357) (lf 7852302357)) (node (lf 8389615675) (lf 990866690986508296) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 9003002007648207601732) (lf 14429642899)) (node (lf 12282388647) (lf 1134999473396383784) (lf 12282388647) (lf 12282388647)) (node (lf 53332555800609) (lf 1004406082137194534) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056415) (lf 990868890009763852) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 138551552344142) (lf 221207) (lf 221207)) (node (lf 864795044787617948) (lf 864793388271534138) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13282160193960349040680) (lf 1044940129527726140) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 9002812830075578630164) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 1044946171204288548) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 105560632983568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810629) (lf 1044909887320743944) (lf 1810629) (lf 1810629)) (node (lf 138555110105330) (lf 1098997069152944216) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11610988683) (lf 138551552344080) (lf 8560262125584258891826) (lf 11610988683)) (node (lf 4362444841) (lf 1134992876326748188) (lf 4362444841) (lf 4362444841)) (node (lf 1777753) (lf 990896931314827284) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 6936777487219280986120) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 972865490509791368) (lf 107214061436974) (lf 8560280157574954451026) (lf 972865490509791368)) (node (lf 1531963) (lf 8043645201829859950636) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1098983323579875366) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 7305757406889440149516) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 138549404860512) (lf 1564815) (lf 1564815)) (node (lf 17248559293) (lf 963875879145553984) (lf 17248559293) (lf 17248559293)) (node (lf 7181262891) (lf 990899676537126980) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 9002902902068126203924) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 6936777503711955402790) (lf 4764803079)) (node (lf 7315234859) (lf 136347495694352) (lf 7315234859) (lf 7315234859)) (node (lf 7718232147) (lf 1004400582834143244) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 1099008064269221996) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731785) (lf 1116978477548199964) (lf 9002902924058358759484) (lf 2214731785)) (node (lf 3959840787) (lf 783718701655769128) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357961242) (lf 103358321360932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 7748515291257270468616) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 1116999922186387510) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1135001672419639340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 860290894866645042) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9003001976861882023948) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 85769423388688) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 972886377539240006) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 8707908119275567382548) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292462395396) (lf 107212852977692) (lf 6936777505910978658346) (lf 1188972292462395396)) (node (lf 103915460059277) (lf 7084324429206577840156) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973368853) (lf 1004423672578670604) (lf 5973368853) (lf 5973368853)) (node (lf 136905775554793) (lf 7231790284410349322248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 963877533915988008) (lf 7969903274725300846660) (lf 1220629)) (node (lf 7852154917) (lf 7896071247040891846696) (lf 7852154917) (lf 7852154917)) (node (lf 8389402717) (lf 120959097602084) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 666609713080860684) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638221) (lf 963877535526600768) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389140541) (lf 1116988373153480750) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 1044940128856637490) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 6936723450620822208532) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 837764092583575568) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143175) (lf 1135026961187078234) (lf 15638143175) (lf 15638143175)) (node (lf 16040911023) (lf 1004421477716131914) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 1044928579017981988) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 972885277557686308) (lf 1138823)) (node (lf 57727112224777) (lf 1116992771199516688) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772377291) (lf 882810539452432392) (lf 15772377291) (lf 15772377291)) (node (lf 8121131123) (lf 1062964968028889170) (lf 8121131123) (lf 8121131123))) (node (node (lf 13624369291) (lf 107215269134352) (lf 8707709977384637136946) (lf 13624369291)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 882786897200971796) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 6567788562548890320904) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 94568939651116) (lf 8117513257211776352326) (lf 10134659209)) (node (lf 135801968418983) (lf 6715398563727063498796) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 6936723446222775697420) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 117658683834454) (lf 1319067) (lf 1319067)) (node (lf 1135012671898615964) (lf 9150449853951027707962) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16712016103) (lf 1099000917242314812) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 8117414150532183326740) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 990907372917112868) (lf 2483200005)) (node (lf 102815948431499) (lf 6443089936) (lf 102815948431499) (lf 102815948431499)) (node (lf 1810573) (lf 1062972116733624328) (lf 1810573) (lf 1810573)) (node (lf 2023543) (lf 1044957723861254236) (lf 2023543) (lf 2023543))) (node (node (lf 11611119757) (lf 878296495806578716) (lf 8707854092572713254962) (lf 11611119757)) (node (lf 7583834157) (lf 7084324435803647606824) (lf 7583834157) (lf 7583834157)) (node (lf 8120967257) (lf 1044916484390510612) (lf 8120967257) (lf 8120967257)) (node (lf 68727329235005) (lf 7969795155348894924808) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644171) (lf 1116999921649516590) (lf 8707854113463434182744) (lf 3959644171)) (node (lf 94905178124558541550665770) (lf 9298023798844391161900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 882798991828877354) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 8707709956493916209164) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 138549404860528) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 963875879816708160) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 1044957722250641476) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 7969939277134040809492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 7969840207837843128358) (lf 11208302727)) (node (lf 59927477723179) (lf 1135043453861691408) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 882782499154460684) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 6272523563778688778248) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 8117540273311982485564) (lf 5570207763)) (node (lf 133603213631667) (lf 7084369471799921393704) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 107764957872164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 8707745983091911983112) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569869) (lf 107214866595898) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 7084369475098456277038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 1004410480989077554) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 765693303332306964) (lf 3293449) (lf 3293449))) (node (node (lf 3020234789) (lf 783718697226534928) (lf 3020234789) (lf 3020234789)) (node (lf 12027736550504384708614) (lf 7516979278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 1044943978019749958) (lf 16980484331) (lf 16980484331)) (node (lf 3227975) (lf 846767993437601828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 13087014947) (lf 9002857878166480322602) (lf 1122439)) (node (lf 103365704237196) (lf 9297933718055750565916) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852417093) (lf 1062954524816015372) (lf 7852417093) (lf 7852417093)) (node (lf 141303956283625) (lf 7969660047360073564168) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 237589) (lf 107213658783784) (lf 9002920942854914785348) (lf 237589)) (node (lf 7852236821) (lf 9150449844055423057960) (lf 7852236821) (lf 7852236821)) (node (lf 16980353243) (lf 127550328922148) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 7748299120674179547148) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 105564055928896) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107741) (lf 837769593765707830) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 8560036929110215540756) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 94564442800144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613961) (lf 1135043453861691504) (lf 1613961) (lf 1613961)) (node (lf 7584194665) (lf 1044946177043005514) (lf 7584194665) (lf 7584194665)) (node (lf 3277139) (lf 882803388063301668) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1098986069003108388) (lf 1335435)) (node (lf 128104447402121) (lf 102261024309264) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810635) (lf 909801897895477256) (lf 1810635) (lf 1810635)) (node (lf 8121131109) (lf 990910678095855704) (lf 8121131109) (lf 8121131109))) (node (node (lf 24740957921293) (lf 119859854393360) (lf 8560172053591711318066) (lf 24740957921293)) (node (lf 3154485265) (lf 9150548916650155622428) (lf 3154485265) (lf 3154485265)) (node (lf 119311441748167) (lf 909808494965243924) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 8117315064743311228936) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805747849) (lf 1135001675037114412) (lf 8117513259410799607882) (lf 10805747849)) (node (lf 16711688375) (lf 9150368781461153497132) (lf 16711688375) (lf 16711688375)) (node (lf 876647) (lf 1004421475300212774) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 8707628891700623392780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 119859854442586) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 963872582355566650) (lf 516143) (lf 516143)) (node (lf 16712016041) (lf 909834889686761540) (lf 16712016041) (lf 16712016041)) (node (lf 3375413) (lf 7305793440084505690132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1062968266563715108) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 117655261069328) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15906414733) (lf 666609717040283660) (lf 15906414733) (lf 15906414733)) (node (lf 8121147447) (lf 1098999268176199772) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 878304192388087836) (lf 9003074055346641010738) (lf 5301739535)) (node (lf 7583637521) (lf 774711501327269928) (lf 7583637521) (lf 7583637521)) (node (lf 16711885015) (lf 1062972117538930708) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 9002812823478508863496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 878307492667850806) (lf 9003056064037875679324) (lf 12550643867)) (node (lf 103916399648939) (lf 963864884700430380) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 972882534281707562) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 756690501989793808) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 981890279399964736) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1098986074036666436) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 9002956945263654748180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 7748515307749944885286) (lf 11208417415)) (node (lf 7315234853) (lf 6862945485923151052828) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970954113218) (lf 909804096918732812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 8117197971152999383048) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 783718705078321192) (lf 8707854098070271393852) (lf 12013707411)) (node (lf 1089973376620322978) (lf 7084387486198430908456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 122608834625572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 7969939270536971042824) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280076) (lf 107214866743354) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 7896071250339426730030) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 909832140035276850) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 891794094777729044) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 963862685005709328) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9150566962934502342742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 1062972120894373958) (lf 15906676909) (lf 15906676909)) (node (lf 3162443) (lf 990883183660941348) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11342520453) (lf 107213658325008) (lf 9002893906963499352106) (lf 11342520453)) (node (lf 1062952877763674252) (lf 9150368772665060474908) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7852499033) (lf 1099000914021089292) (lf 7852499033) (lf 7852499033)) (node (lf 16712114409) (lf 9002677715489687502856) (lf 16712114409) (lf 16712114409))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 8707809066472044118084) (lf 1237015)) (node (lf 1387172460931465236) (lf 963862686750916648) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 138553297944732) (lf 129757338239012) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 1135014321366990912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 100062001217590) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 1004410481660166204) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 9002776801278559600660) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 819750793317302288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1908953) (lf 1004379691844468744) (lf 1908953) (lf 1908953)) (node (lf 7718199347) (lf 1062960569982378058) (lf 7718199347) (lf 7718199347)) (node (lf 3424599) (lf 1044932977064558628) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p32476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143425544a98a1a12a28b4c3a322d10b960ea82e485bf075416f42e383aa0b8a122c1d304890f7e1df83de88cb0f0c23244a58a1a1292253c50d094d137e28584de89b7142c26d44d98a16136226ec50b09b9498e1df9262a0cf12f4833522587864892906c1d3241947960e291e4a31714348c551b383aa46ca2eac1d10ba90a560fd82010af20a52939d16b040215d4203527181c2036c8fc91c6a4df155c2d0926d8a5e18b2935c7ad1003206440047ab90961eaa7bcc13f02f53dce7b98f78a4d307141d85267838e0ec28d6c0572359499638f828f0365498e031857f07bd498606380c5004d497e298801b03fd497628187350a29496e15882b3145d417e82f846d090e120c7d0505fa0be11ec23b8fa2a0bf3edc24790f888c70f0c2314f75a0be41842478f74a0bf121c2418f709ee7496c7b9848f20bd496e23d84771ee1419e0859066a4b306e41af813302b9495e23d90faa4ab123c23d90fca4a71cb4283924b089a201c404886310b2203c3fe91e903121272928c72d096e13c472f924f8376206c0ae876f8f8e1dba926d24d13aa0adc4f2524d856a0b04560524b82721a4c22684cea4931a6c1a85037a06e40547ae8475203114662818518a48f12dc2598afca48b06ec27892418a061cb48f486631cf3204c424c84b1091397e28181bb09e21452729d2411cbe05540ab8e529cbf39e40a88e5ea48715d42d052419cda396c0a98ec6a47f3eac884846f220148f67e6910f08f244c291dc7030e161b8a231c61108c548e609e80ab02f5419e286865307b612aa7bccf7920ce11e483252379986387423c8dc2a46b3e7486a84792195118e0758462a46704d422684cc86a70e8c1a9523188ca117c08784bd09551e562d580830a4208b441287bb0f2948be0708464a45b488c913522ba45611c42349016a45740d423e9014a45333cc674846919d9489e02b8200a44b142c286845ea44715f42bc871ea44308c41a8521f94622f2c90ec2ad16c9486e1e180e108c5486634d8352a06f40dc7b184711ecd40de2458479206d485e1e18462a42b15a4027859100de20b64168757901a1d5a909c1d10aea07f21aac3a306a948461d1869b06a9483e09f8180a41b16fc04c8242a4171c8c30e86be852f0e9c14b52098a8a1642903c9d713ba0aac4f252058526480e2f785ed0a7908be0e68083045d48061ef8406a3ff45e43ad51fd9d46083c77451fb8e4a1afa8fcc10b095147de0cb81a1025d47d60e68087045d1f3e40687cea3e7156c36e862ca3e31b7c317516b8afe45aa8f7c0f702b947b62aa8575237947ae388870d0e1607e418c81a9053147a625b8514a3cf1ce437451e587161ce41d851e38e520eaa8f0c5030e62145a8efc3b50a960f1a8eed1790ef1476e2aa901ca3b346f439b871ea3af0efc28683dea3ab19d4341871ea3a7021c116479d90a21e728e8c2a7057a280a2a8d1d10aa2153488a51d1a03a152480f51cf842608347ec446781d6119a185c39d0615473601783c700d6472e3a987caa39300bc1e351c7877e01741ef51c5861e45aa8e1c027027606ca8e0c811237f21643b551bd8d2e1a5429e41ff83a207fa8b5c1d122d546ee2ab867f0b4146e63e188179032205a8dbc04101b6009a8dac69302720ce28d9c61101d60b820c2c6010a7a192431841838306065c0c251a38a42468c2e951b18ada01441eb51afa2b201b4429c77b0ea7214c3a951ad80c6101a8d5d1950ef946a610b9158906b1acc2e947478e8e20d42e751a78e821f228d2c215049245628d1c83110a220728d0c5f70b9d467e2d485cea33b02e40b1816b0365466e1a281b2a3330f1c2e991978f9a46564218834a327059c0d9518f8bee163a3c6d18f0f19464610a91588fbf1f7c8c7c8510f9146363ef88510ef1077601a81cd04a6154c0ee518b8cae04542545189814e19de3ef88510eb519be33786770e3d461e0a980a8a30b1e9c4318844a3071a6426d5181a302097c12e8e60a30339541328e92a2ff023405c45d58aea0874189805f040117462ea851d0ba145f608c81b2a2f716a42e9515f8a3e163a06dc0dd01b606ca3c1d17b0f051bb61d382948dd71bac38086ec8f1707548af474f8e9e1e2a3edc80d0fb545de8bb878c8fa721443ef47418e821f4a8bdc851104d45e6428878ca0f3001400185ab045920a608581b28fef16ac2d490788e931d243fb47458e8a20a23eac7450fa91fd63f188430fe945de42888308f0b214c3c247e78aae156480f4291874e0a423a6c74d0fcd1e3e3c288530f1d45d642887828f23210c3c851738ad616428b8c0e101f91d9640a88410ec945be0878113004d0446088810d004d45b60838105004d0ec61d083b0a2d7018c100516986fa07141d851678f62218c42a463581be0b82317c6350a4e18ba8b2c25f04ba092478f5163a07e09947865161a09a099478a515f81be181c170515d833206840c0515b8336068c0c051598392077216bc1d10a5e0b5c10151578e121c0409f8352a2a7454c4bc8897055a24a28a9d15312660aa4453515585560b04500515385560b0444351518e121c1c8a7c05b00be06ca8a6c2ab0582282a5efcbdf096e12cc5ed4bdf97da12c45ef514b808203f28a4c46b08fa3ee28a3d147229200a40168eeea293451c73280331ca5451e0158031006e39528a2c1c10755) (ReplayFast.packedGroup 6 0x1454972c7750d7d4aa63d78864a50b1c9c9424a8ba4c20a5a53ac3c307821362467c645061504de09b8aa9026e293c09b88cf178e06dc27a8a8b14e92e8e347868d17454a36945815e95170ab415c8b6d25c62d32541c76d0f6d29d65d3862501ee04cc347815d251647ea469c1330d1e4a340af48cf826e2fc23c8c04101711dae279876a8c3308cc37645c5826a133a09bd2a9152a2ab44e882ad057229fc53a8a8b13a22ab4277868f07360afc53581bf05720ab446988cf0e4e140c28b92e9248a203c40888210b8e17143d8883b0c320c6c54182c90c860cdc2908791026e0ce2954c727037613cc958876b102220ec9738a531462288c95489fb0b924b92954c37b2552282c153832513cd4b9e0dd92b1102246fc39384f30ed64b9c5e58bab25d62d4404f80f702c14bae1bd92a916de0a941928b10a5cf06ec27992b1102246fc41d87270ed60ab415c92e7172e2cd45b282310c4a03dc36281610b86027413d52e785720afc97392eb064a2b0a975c2ad057e0dec954832515a14ba637b85f524894b9e15f872709e61dac1928ae8a5cb18943624137826e08b2545ca8b25c70dec95446198c321a2c8fd52e1878e028c3b187d0a5bf1f441e352dd8e8a1f2a95fc3a3257d014e01f8053004d4b6e86d8f95091e430a96cc7750a294b5e2ab8630a5ab1494969c5350c614b464048810a59f036492052ab8eda1f0a954d2ab04620ec40cb819b25514b360cd83b0a54b04cc95252cb827604f401352a586d24a92964c13f242104460bf81b302221e2a963c55f0c614b16381870b0dd14b0e3b18838a583193c38f52bf8d3e0d4c305c60b0e3d4af60e2920ea5771d143bd52b98f86205c28c52b78d460d5295ac6010c614ace118929303464842958c4f3255f1c9c28b52ad8e72499a955c2310e021c141aa81a325254aa694992a78e1a0d52952c68f06754a8e2da823e9053143441452a190761efa94fc0fb01f2009a922c731248a49d294ec74510654a6e0ef8222a5330a4414b85ed04854a5e11a85c0a52b1a9426f52658bce499216dc69f02860b6c1ab529384621bb2948c8070ed14a3e0a584dca51b1b04945c76f10bd4a260cd81a9025d4a1e02b81fea50b491428b528382821372940c5e7088d49fe8d585d2a4ef06ec93b527d82961a9426e527b8e2612aa93cc7670f8549de93a91c102bd49ce084832ca4e346e428b5265817e111a92dc1350d1a113426752538d1a133a925c83b10c1491636087759076204202ac3c70f9e1dd2029c05300aa06ca920c00b0ee948fe2aa85a0a467065441252318aaa490a916c72709e614523dcc7b910354886075861105c54816006801901f947b635f85490d8147a61d39270a3c70e9c932519d808246723cac1cd0f29474e1e19230a3330ed48cc429583a20a528e8c1d124e5473631e9252a39312dc92051a5874e48128c3c1d1245945161da91cc90db12dc922486ba0be48fa434c5052465219e39691e890c700c48c348358a9220d242cc2af24b5215e282924a90a30e9c910484b857e4742421c1d123d921061cc91e290330ed48e4480d8b5e474a405c547234908ae0e6822a845b073411644158772105228bc5030a2d0f461db83d087af0edc1eb430d873a0c320f6c1cb03d907ae0e581ea83d3072c0f4441187721042184c39d06110c1e1ce8306866f0e6c19b4287873e0a1a169c1cf05a51f1e1cc914487570e641d543c7876a0f1a1e9c3b707a50f561db83d487b30edc1ec445587761152266c5050999111e28484468ee71f1c3b947c58f8e1f123dcc7c70f711ebe3e387ae8f4b1f1c3d247978f8e1e5a0cac81903291db640c876c8fdf20643f747bb9032202a3b3c8190ecd1e6e3dd879a8f031eec3c047638f761d8a3acc7bb0eb1002e406800a8ec320343b0483f908220fa3f6c8410fd91fee42587fa8f47212c3d147ff90961ffa41dc85910ad202642c88088ff321643fc47b390b21eca3d0c8590f41208643188208e97218c3a5480790c6201a3f4c8630fd11ec643187b08f4f218c3d34805907620123f1c8430fc51e6642187988ebf210c3af481d90a2207239fc8510e7d1bfe43486fe90cb21b437f486190ca1bfa412c86b0dfd208e43386fe9043218437f45219042148240fc81f0a41207640e85208eef20942904775904614820cac77503291dce3bb81948ee31dcc0ca474b8ee20652005c74b00151d0e3a1800a8e7f1cfc005476b8376140c28b881110b21dac099815d10ae1a3c35f880f10c61ec41788338867b0e6c19e433587360cd219cc39b06710cee1cd833a899f1414267449b8a0e126a24ec50709391116284844488931424224440f8772103a209c3b9082510361dc840c8a2b140c28a45118a061442289c5030a2545262429148a4bb070492e5249874649228c1c50b2305489e0e89226a3f314348fc521987464862917c3c3245d476e2ac91daa38b15fc8e25275837e47828fac5af23e9119e3088466a36b0e6c8da51b1876e46c2149c3a705250a661d38298847b074c11e424183a6090211fc1d3047d135e28584d688370f0420d463583aa18d218cc3a50631117e1e1845e86af0e8c1ab435187460d421a7c3a3069d08060e8820083fb07440fe420383a2080a121c1d304850b760ea82dc85c307541704461878611820fdc1d103f512b628684ac8957)) (q (ReplayFast.packedGroup 6 0x1b6c6478d89024e11f46c24d2184364d5261ccd6100764dcc6f08cc11a42086c61c804f1b1f4e041e34d61874a0e9c10281fd26aa148c2978d331c92085c61c4d33842a363c36e863284a34e649b98d77272235bc1288205042e4d54607425184a200ec6b0915884a30e8c1d08247198a34cc128935d1a9d35862ad877b0e8a4d5c32d86310c5e181436d8d6108e235a26acc03b27324dcc30a82ef05f235646b78c8b1a4208149cf877b0e8a188c9ab539fa2b2202c1238cc51a6534861d283a11a414e6e9cc9373074a0e9c177803b1ab235cc9cd81fb040a4e7c9d2c25f22b14e8e66b93a185de354a9bdc3a3074a0e9c0fd81fd00324dea9bbc04f00dd4dd69b983a3074a0e9c9c893932732332c6b9803b26ee14b49cd81fb040a4e7c8ac824704aa4dd29cfc2050ad24e763bd8745231d4e6e9bb852d00760e8c1d3801700ae09146078d33042e4e2412a9158a6ef00ec1d183a5074e07f41018205002e015c607938922b2091c12a9376a7330e8c1d283a7272f0b7c16e852f272b0064101539387460e946df8d091aa54e461d183a51ab234246f0538f811a09129c6c17904f14e2e04180a2a7131dfc3e78818a70f00b46c9c04f270107761d183a122b2077417682e7048e31dc65d8d111b254e161d183a7270716fc04c8244a7031f449bfc75900dd4df6101937b8a5e0b929bcc85322b14dde11e8d32a6eb08fc6995373874a0e9c9b8c57f00c6080a9b7c52d26db005c10152a3810a4a8a9b5c56907a14d6e04280a6a5471dfc3b080a69a5f0e8c1d28d2b81d618441724d1da32a173268ac3a3074e4d6a662c3a3074e4a8a56bcad7198934460b9838e9a1b15048d04d098c0e0b7a642c083014d302619885ab045d2b5e56b832b1811311e3af877c9813311c68e8d0905de34bc1738d0d05da321456b8205024630240168d110efe45642a6936b1a55311e68e8d0905de34bc1738d0d05da32141d183a1048e0e3c1c881730dba311a688cd1d1a120bb46428123181200b43ab87cf1a2a34442a983c69a2b347468482ed190a048c604802d15ae081468a536b8dba18ba9b4c77f26cf1f3c1e3536582ea452a9b1c6db0c5d3456037804f07c234529afc6e107254d6e046823ca6b31dec3a2877d232a151c12f85f70b9e147c2c653578ad2482268ec3a3074a0b7c97b8607190a0be46974ad795ae4d5c6844ad7998a4d7c68e83a5074e0e841768c85065a048c604802d26b62b5c5639359053a4562623cd2b04d6311a9b0c3a30742174c05386a9029e0e4a690cd2106594d7e66285530a9a34442188d2aa6bb1b741c853598efe1d5c15480729a4b18149174d218e121c5c09386869a3b4d649ab8d09074a0e8466282ed05de0b9c6428d2f1a1a0cb434081230cb619fc6048d2526b600b42a392151a2a34749ae86df1a4211f41f08d10a6bb0e8c1d08aeb072605dc69084ef15c94d5e1d183a526ad4d6e10b82ef1a4a19fc697535987460e941648d0926af0b7c97b8607190a34bc17c8cc4a6ab0e941d3935380ae07ea9a8c36f10814d3e1cd868f10414bce0cd81a325e54d3601d80371ef54d2e0e981d105254d2622d84ac8c17183c30553478c7e0b2418453458d1e1b0230cc02724c218629a1c6ed052e08d40f9853ca683042c097533f89ca1a3439381bb25620ddc97252fb837e02fc97d8518a67b052c35284daa5cf1c9c973533b82661a3c19c52118706484299cc72709ca145a99bc387076145463829151052d4cd6322810306194cce14b92990e0a45a2998c37906d22c9a997c4f302bd4cb680882131d9521863d9886091a713cc469532b8eea1b12469c36911a51bf64098815109220fc33586fd0bf11ebe3d7881aa36f02340e991b6a61306ec98453298c7e0c32993c26504be3c42992d04904ba3d428b1c63d263a213440b88010a32062424e4f4ba2c6097c12e8f4aa64717243625321822a12b298fc68d25094c7631e8666827704ec0bd40e581d203940d9531b8302483c09e8242a6330e8c09f81b2a62f070c0bf531597960ad452953139462453452948cf8206233a988c7b30f7d4b261c292c8a61f0e342f080b705014c363038630a61704d427591eea61304cc34984e706762a0c0af5307820619140ca87ad06154c1601e80b8a5fb4bf40a282dca607156c31641ed809a07b2980c29125ff06a418c52fda3664bf416f52ef8b7a090a5cbc68d0d81061e541815c826f04dc0c38a31179618945cb92ef1e720ae459a52ef89f24bbc3468bc0972f18945188b970d1e4bc45e352fd8c1e136a978c4ef25e14bbe27091fb25de2f1a97dc44725f31fb440a4f39816e0e0490741878d5218bc79c8a530e4a18940c3837d027e45a48ab82c7149e13bc87084f914921a3435f885b064a1e8c4f382ff056603bc4fd92f3816e05ea0c3ca4f14461a3c312872509de1afc42a87b1030e0e1c870831d09f2285c52492ed859246d20c3ca230d1e27ec2e482b313ce0c6c9428a17030e0b2419c4f398d5218bc976832525e64ba41be813f016e05ec0918f38a5e72c4415882a516a24b8c5b74f398c4a3ce40668ecca5db0c949768625057e2c349798ae8a5db2fc439392eca5ef037c16e52f5822a12aa979c4ef0d1e4bc68fd92ef8eea49d2976cbf1175606fc347862509de1afc42e88170a2d4bae08584aaa5d30afc15c8ac2a5cf) (ReplayFast.packedGroup 6 0x173a607c3a3074a342256bc01d05b9207e1d183a525ed113e026806e885b0e8c1d292f7085a34bc1d183a5089e328c23b8d091981113e2168d2f07460e9417c82df0c0e11e470d442d858e0e8c1d292f7272607f617c8c9483bb1fdc2e740a195ae4e64050881f03ba10b4227854715ae31346a9843927364dd2050c81f085a07f40168c4b03ba113c2a380a1182635cc6a99389181b09ac8ac40a18142207e21681fd005a312c0ee844f0a8e10c4219841d085e304c6b98c4d1abe35a413585a9010a45643bc877f0efa1f4c3b09195181907f656b939903f91d1e04284c5082507f66078c4b03ba10b4227854718e207f46a983c70fa21e048ac880b273e097c40f41fd98e20774625842d089e151c0fe8431083a45646b98d5f0efa17dc2d4874698e30774216803b0066354c2198c4c814310b422785472762028456b4c0f83ba2b5c1d183a5074e14b429a82030032015c1728c0e98274e6456b481f83ba2b5c1d183a5074e35cc6a48c33048a015c00e937c8db746ac2e741dd83ba10cc36d8c71085a113c2a38ad726e6207c625915918261df48ca93b70b5616a469d93851b89312e22782150859304e2278569103e1b6c638842d0a8e4e748ac4c0d88262fee05384ed22f5207e40f8c770db60774638842d089e151c10a91590efe1d8420e8dfd010a028c06683f71865207e21881dc8db707740fec3c519ba10b20eec42d15ae07740fe82471ab21b6c1248c4a8db7097421641fd98e210b4227854715ae4dcc0fe821722b21dfc3ab87cf103e4ddc6cc41fd83ba31c4216844f0a8e2b5c1d183a5074e1b6c8ac8d33040a0b9c0fd81fd26aa2fec60980170a5a305c12283c7181a1f443e685ab01061d8c8ca93608db731c4216844f0a8e1dfc3e783c715ae348460b41dd98e210b4227854715ae07746a28dd7182e4d5410291590efa465421c86da9baf113c56b93731b3210b42a3821722b21dfc3ab93769a8b0774638842d089e151c8c8842d089e151c9b44d33885a113c2a393b115ae456410280a126aa30ca0eecad71a4231c46998ad7048e3564216844f0a8e0f1c0ee8c0d04aa10e461941dd8fa21e0456b82471ab231c4216844f0a8e4ec49b98217270e34ec050825503b934ce56b93910859337612f93ae98e310b4016803300762b5c5fd8c710866305a638cd2115ad2fee6908bfa8db710b422785471b7246842d585a926dd113e56b8d212762113c36d84391c851b6e21693b115ae1b6c12382551a891b6e9d88c2d089e1b6c6388db3103e1f443c0842d005a3322638c433089d1b6e21693b10db6153421f8e42889f4ec42278e431a664ec46388cdd085a4ec456b824704a635166ac8d449a674ec421886da99bb4ec42278e43085a30b40168ad7074a0e9c66e9159040a02840fe937b0aba14bc6b782ef05ce34cc7244cdda7621dfc3e7881f086236ca40fc42d005a0f1a227d3b118e210b4616802d0a9a09ac227881f1bee021466e87790efe1df43e987610f9e465420980a70ba613b4719842f078e36ca66ed3b1089e10b4135854d15ae4dcc6eb804f005a0edc0e481ab074a1c5c1d39159040a07f49bd852f0ac635bc1768cb5024e12ac90d8e110bfe4b3a40fd3b1085a31c4135854d185a00b49c28d45103e33261099158903f020c3bf8761092b0334051444f8b5616a46a293851bed10b62278cc9085a310c01a83f719ad113e2168cc9180a00a4621442d885a33249d493ba885b4eec56b9355240e4ec467a85f70a820e941d380570406158c297937319ba081466480070002001401c8c810b1e209c3a2874107ae125490d8ce7089e11c440f8cef0b5210b4670520799f610e46648cfb188600d490353b3a76600bc0148c54a767305c01a8bfa999333249d993bb8866335a9dcc29f056a2d8a3aec75d0ea601b29dbc54115ae17dc2e78247049e09946ac8c4aa53b17dc13285ce9bc315a42c74cc9a76e4ec41d383a119ea310c67d85411bc233242d5825904f617dc58e8b330b9e0aa49dc88369bc34ec467a85f71bc208149d88cf515ae4dcc66e8d59048e4e1467085a90a8215a42c7929d0b9d4ee63b0938aa76f4ecc903c43119ad378656b93b32762335c9aa8433180a33d46f09206a76b30243c987611909481e1d383a10432481a9d9cad71a420f149d88ad726e61b6c67a8cdd180a15a4027821910321f443e587590e8a01b42c78de10bee10e467d53b195ae0e941d3821d24254ebe56b82471ab209741249391189610fc6a453ad8c0a485a9d5c2051b1d4ea601d802f18094e9e302853ca74714d41225391848e09246ac8d34a703020c042936f9a6a4e146cf4de1819a310a6c4c28104ee16d41224d61a6d245623c6c78d078d35661d183a5074e08fc9b7823c8db71b6c2a3854519ad1b6e6d9855319e916363d5877084a31d142c641cf8a6a18b2050d3990142335c6a993a305ce36fc6bd855b0dba3622050d39904a2332c0508d0105e20bac6408cd10db61b840e746db87460e841c98177039f122467740a1a6e6094466e939919963484602804f005e073c1da83a307421b6c64080d505d2334436e83930722053c123827104ea33246218083019a1cfc3ad80a08db7156c0938ceb1b121b6c23e8cee9873181490d42519ab2094417382ed1872156c6b08d89874a0e9c319862f0a5e0cac0fe4d618dba))) (q (q (ReplayFast.packedGroup 6 0x36dc21b8c750eee1b7c726848f08ee2e7465c47778d5214046db827f1bf6021441a854b0b52170c19d870f0e0e3644372826d26d2174c70a88310fa611342094501885e1ddc70a85011c9a11cc71b47778a1614342808e4d26c232e41de8a1c8a0314043bb83f31c4d1dde2af833b035a14340cf84af092e376c9318d2907ce30c4097804d008a1ddc8eb801901fa28ec57e802d19f12bf641a806f0ea61dec67c854d22b209ac1348c7502e636423bbc04d039609fc6fd88350b520ee429785630c620c8c3c58cf91ae2153401682090bfe4dfc3bb48359c8e20d421a8e37086236dc9b48a7788e2385241ace47106a10d471b4a1d88ce2e7a41ace471c9a10c42448db684ff1434285827f1c2a20d420d801d08c120d613f8e150a6a489213fc27f084631d2212c54b233109fe2df8d4725da32e42108e470b56027438781a719f215341358033106a09fc1aa8a77143a1aa421291991b6d2876723826b14ee3644019850b09fe053c07c93b5143a4d9c6b84a779b22391c04e870f0e0e067c0d38e370dd2060435c815714ed28766c882f51c9920d601992ed19721084723826b0a9a16fc6a380830b560cec2868afd029e05dc0538e370ec61d8441c877f0ba620d48ac86a91c9a18bc34081231c4e30c424b8a1c8b7f142c04cc0990b7e106a57ecafd0a1611c423b8bf91c6d4dbe06f93678c0e0b8a976c47915f92fe67268beb8dbe13fa5f2c6a909fd2f7600b80b8975f48942869361197218147268463173f0bc46b84b9da6c238525c8c50d0a164d7257ec41d1b6d2b8601a9366953b143428584e317c128ee1048cf8943b376c10492631a511ece24784791c9a14069b48e148677143457e8501143a2ee451f850d0a162f7438c81b105520aec5b48aff0dda0a5c94981ef065608940ef8b9f17062fa49a381390d260d6c3d487b3067528762868be30e0e067c19483b106f64cdc5f4835907122e7c54e872d0ed62faa280cbf90e0e067c5ce8501064a0ec41bd933706b20e2451d82bf17f22e742808325033e1c1c1d8837b266e0d641c48a3b054e0ca418e8731143928ee398850d15c2298c3b58b028a032fe4286850114762e4415e89de972314345fc8501145228ee15f8a3585822bba280cb9d0e621c640d8850d0a02142c1958321146a0ab41608b5f175e2ed45dd8b79052e4a4c2f3863f03be2f945c84a358a1a28741558a28943b1c640d8850d0a02142c51a8a3b140a284452085e7052e4a4c31f81df143a2f969a3869325512e762868b9d176e0b0451e4b9d8a1a2f4c2f3850b17b61c1c0cf8501063a0ca41d8837b17022f941ac8b9d0c7e1cac430c69310c24bb257ec50d26de2cfc5f182b3056e2bf41928bb6a6df1434285936f16822f749ba843709c638da9bacc7504ba33e29b7c50d26de4dd415982b726f60c944ef537b8a1a28a29bac50d26de27d29b9c8170f4e0c340c48518a6df0afc15c82c115760c9459652a183821cd434684e506de4d4495086bea64300a4066825d259f4de40395173a2e631a4967846b26c2318a967cc4122e646ae2428c68a2e745cc9b78c40a2e731d49b991ab26c2318c99092cf0eb220bc8b984710cb64d8c6375373a6c2318c23b8c7ea6c314342859360a6df123c23c8c7f18c64da63029224a6c30384230535d8786119a990c2151889481e370817709fd34be2c78d2f00d931769038c5ca59f14340928bff26ee01bc62e804d240f498c62451ab807631128b9c5450a1a4d5c62e926322e631228c7c7270d893976352814b06a9390e28184ef0c36219c719ce790ccd386e96e858e9c23039490b4dfd8432463a16bc30f05ae0b826fbc05103d5375e2ba8ce69b8b371417782f11cc9371673582f91d0935de19f830f05b935ce34c84d69ab314bc1004d4d810a028a6a4c12b023a06ca680c14109bd1046042841087ab15a402783d4882316a4208422f8b5609641174ce7861e0802660c69b0dc907b62b581ec997715a42c847858f0a1d0a651c30f05c1323e32b932098d700cc0168e5c985b02841d283a1040a082c104832d024619fc6164c51989a0b9c6288c3d024e31ac23e8c649913081c8ac4c3d87460e840bb8ce689a313449174229844204ba113c3a307424d720f2cc71085a07946a982ed1929078e114822703c507966478c71085a322462682ed1879078e0e581e303ca4902645c68123e132266448c8b0916123c6b48d491aed32266518c88995f155c302867d0c61328e1768ca3195e0bbc6a48cc099471224238847d1982328c65486050aa600ec340862f23e61aa465d82551a0132266a78c890916123c6a08d491a99353e1378d149a930e8c1d0817919cf1b7c1c94c8f98e210b46738d4f05da323a6a2c55b0c65339e638842d19cd34ee21682e71aa534ce3bf87cf1a4134be15681ea9a43154c01d83c699cf0b9c1798c8a99a316ac2e94ccb8d0218ba640c7c5109d31c62168ccb19ce31c46688c809a0316ac8cc4cd185d23342638ccd71886049c675804108d611f46384ce799ae310c6978ce707460e846908cef02f20e4c36f8d01091e3204070914a9a5f11e42358c81024e33aa690c48b190231de0208c7698e3339c67780e118e1337629281ce98ef05cc8b84c7182ea03f23a7c74f0fa110b62168cd707460e9497b82df1902181c2478d00989745d40f54c138b56) (ReplayFast.packedGroup 6 0x14345fd43e39ba23074229858307c6287463a880b05f2099a63ac02d0a8e37f412f882f0f02337a405c50d19710f8e40583e298bb10cc203480b90160bb463a480b8c0e3174340850d05e636dc68392631015341e30391f30a8e374460e84531a5a37f495d8d0698bb37440778b9f835a067c097480b9b6e374460e802d042e151c68b8b9f061e4c8429682df18ba34e4197833f1b9234f4405824923ba47d251dc0df01f90f8e2c1800518ba310428693611a360f8c9318a3b1b3a11c421b8dd49477160c002843318b90f8e2c18c4126c2346c0028c5d07c6344c23884371a450f8e68b843d1a460f8c2348a3a9a0f345c6e88c1d005a085c2a38cdf181a091c12a8c5d1a0e023419f824305c614b400c91d69b6f14346db4dd187da100451d83f71b3a160c6e88c4126c211ac68d4dd187da0fdc6ce8401090a28ea14ac2df067e0a526c0c1730f21342e0918c40990f00641704b9f8e3206c468b8d81061e0b8416f8019067e1bb4101445388a615a42b585831476372c2b4856b173e376c50e4c758a1a342a5cfc5690ad628ec0938c75190e2e7c9b484791a35321e6e883e30ad215ac6ed8a1d0d02157c31886071aba0bb46434ddb85f2321a6e8c5831b97049c6204db79b02498c68744538ad215ac6db8a1d26d2114c68d846b173d36de2b4856b0b0611b42438db71a35114e2b4856b0b064da468d846f08d20014229843d18b936de9b08c409a1735749318d0a9a37143468d92631b9530762868c1d24c6302a62ec50d18b9364610d92269b1b07ac6b8d1750ea1321e2868c869a97073412582851019099e0028267087232fa133c005087e099a68cc7590fb932fe8b98c58988300146208d19087232fa6a3c30f05bd34e6285808f083534666418005188209b467f8433193133fe2a3803b078e1f443c082152749339670084c51c31099e8b9843118b100161338c8304ce001420f8cf319ca107466d4ce5a6c211c46744c37a5ba48225fcc035076a16ac12c81cd0a42468c3af84f51909114600e80fc84cf001421080050b7e027413d826d000e1df48ca877f0ec209740198547083e114471e8d4b2716033461b841d0802099c23e8e2c88a3142c2fb91a10ba22d2c5a385ab09ca350a133cdbd1a7216ac8d0400584da099c0028547006610d4003877f0f9e114421783c71b79168e0a780a688a309b42a3803304ba001c3bd8745042a17dc2288bf90b1d11462d480851a310ee62859206800f00cc2a3825d2321001613385a3077210d4136803526c23394002842f1b5100162178541006a001c00180051b462e7c2d48265234220c43e9881d08a2104a672c42f1b792f965ca82ad16b50ee613383b9086a33fa4cac545019a4b821dcc5a304ce09b41dc936119d217dc2e1809d0a1a142c682826517d60a045a0844d168d0ee613385a304ca3394136854126c22f9421785a9010a0ee413685410a1a0f1c6d48b9f0bf617dc8d088310fa62074209844d13292f962d480850a161f443e6876317c93466285877f0efa1d845f2d195014e174c0a78be499f315ac026821103d5337e2a391a8998f151c8ac4cb99bbe498c6964beb82ee142c5f54ca18b6a090a643c56b0ad22fee663926319bd168e1338ca1085e326401a826d0a8a0f1c3e69195086a32fc2d4929c84cf099c2d18cb317f6330c6598489193130c66188c8c98eb14342b58569190e498c64e4c3185de320a5fdccc307e62ebe23f8cac8b47099c2d18baf07e64d845fd846908fe38725fdce3108e6382a5fcc50d0ad615a468c92631b912ebe2d18267175e4d845fc84891c392fe62d1826708e22ebe9b08dc308e636a25cfc50d0ad615a468992631b39132626484c724652e7612e8cec9477143468f92631ba128762868d3124c637923b8c2710bc5168e1338e4126c2383c04e85a308820fcc2368e228b47168c2188db08b474d8423b8e0e88a714342b5856907af348c9318dd484cf0274136936907ae1dc41dc8085143a383c6d88545006a110451d846b1c46100461583c70f921f443e9878104ce104c2288453103a1cfc2b48b9d1ba9099e2ad85a319e6085c8ac824704ce178c36e8d8c973b14349318d2307da01346154a3b839233ca50ec771010a02742208b9f147611c42348dad175e100450e8c1b005211c45d78085173a029a5d7c25d19b52e7623884691b5a1d6c3b087d30efe1d1c28e8cdb173a09748ac4b9d842e04b460d4a3ba6d236a451d8545006a28745ce4b9f810a4da426284eb1b5228ec2a28035173b029c57ec76325bd29de2da85e2947709746744771a6d237a46fa84711b450f5e9b4826d08620fcc1fb83e107ae37a46f784691be90f5e9b483d7147611a47168c271ba2150401485690ee220ac6fe4a3b9c3230846e585410052013c51d8a770ee31f8c3b84a778eaa01ba3b8c75f0ee128ee10b8ce887af4da47118e0f1c7a30ac6ea8541009e15a424b83d70e82209c6fe4a1d8a1613c427a8b450bc22fba41ac47108d232641f98cac8ee346543b847b381be0b8a3b8c0850b521d1c20987710eef09ac6744771810a2fea280c78b1ae90cee73c866a84ff1ffc3b8426d8a0236dc1368e37175e29da02cc05923ad09b641a827f1bf614046db85a90676142c21b8c75010a00d43bb84ff029e1ecc65c936102ee38546c8844d04da462420947778a02)) (q (ReplayFast.packedGroup 6 0xfb4141900700a24e1e0f593758e9e0f1a947c21b1d0e03344fc4833840a14fc2198423202217dc80290090b52343441b88330f9e1d149768e8704363f5c594c56b0b1d2b865708b29249b493413182611e2549367838265202145de292852326e92ca6292870d0e0a10dc21186e91652098c1258ff1011a09041458fe3041e4cec7ed8b1306f229a27edc2b913d20de44df4b298e1a1c14374900d202217dc1278fe9011a3854120828b1fae083c99d8b1314d213b49478b0695c31c343829387165245dc926820f1e023f8c57086a90dca1ba42af841f1fb23f6c01a93498b521092570c5f70a7e2d4c35a86b91fca3f7c2af841f1fb23f6c2d48d0d15c220da926d387158217dc78993991d261c140918f131ed649340a88a58a49b49a49268ab6a2ef4e24594d3870e1a1c148bb93490dca1ba4314855f083e13f49c88219165217dc943ca7306da339e9338b32965314942918e9300ae4a1c673828b26b240047f88331164e16245945391958217dc7899393203a40c4749808513294d2629385250a461c149cd8219269217dc9c89330a693149429187051d26015c9438ce705164d648008ff126624d2419882bd16494e6e9c38ac10bee3c4c9c98e93273303344ea53938a4a148c02b928719ce0a2c9ac90011fe20cc455a5177a70e148c8088f070bee2b0410c8e87250e0a0c1458fe90b564ac48bb8d0ca70f1c3438284370dd24e1c9c493930bee2b045a9820f0d723f7a9c9cfe3208a083c99d8ac514b213cc55f5389a0223f5c2fb820f15814e1e3868705086e1ba429385250a464e1c9c49391a6b2321e1878c8719cd4e26998938926920afc15e89f0a7134cec5628ab506d229629c3c70d0e0a1c6480885f715820864743918713f20c7415d8b32a70b1c149bfcb5326620dbc1bb8b3322d229ca998cb53164e4cc41b0937da4d22cca697c04d0f921f443e591750eb21d14697537b855a163a9bac28b03fe005c12053598e1a0d441a9828b012a09029aac28b047d4d269349331057e4d0e4e089ef06d227f2998ca7326622d4a99dd24d24d24cbe57a89dd05722ada4cac035132938469b48e108c334d2c30c5307a4064d0a912c507260d458e25a91628f2b09643ca51d3a44a474a96fc64f25bd31462168c508a27138c2894bf98a962fe2990c2132641484639192109bfb15046fe5327842a4d6298fc4e5263d4c969939324a6471c9499152f583764cba8e6c4b523991dae1b2876aa30f4d548c352e1a6ea4bd28d0c56f234139360738e4c9bdf139c6f74c0d8066303254ec4ef153930262a5917a84af095c6045151818e454292dc4eb24b521a6275886890cf140c43352b184b24b8266fc02d19bd07b610881ec98d700ec6354d298c9e4d22624c369267520360dd92b0839b073440647c78e6a1f1a4b3cc491a5122f69bd88bd12ce0d7c46b48bd86c20dc445e537b92a625f41b488c0a6eb0a9414f88daa66f4cdc14e82a311b54cde475829b12154bd643e829b11014bb62a28818a5c3020c2d5822ca5bf14ec29c916f004e0f7425552dd81b603f294ec65725e949ae2b785710e3d48ce2799244a42b071499b5211896e390a903c63f061547761c082311cb9475e04680890dd946a628b92f90891468e0d0819902f916de2db841aa34316c42aa853c82271c6c389850d022612ac8ccc05d036546468c88f8905ce3d928c8c2f305d23fea852c489091e3f227d7c56b03d53e167c282ef05da3eba7c2cf8505f24292876d0ed217a0be47c550ed85de0bb47e8509ba1da0bbc84d4c5198a231528c4c207014145ce911914f040139360d381a50c160b8a723c1030c8a0b2424e926b119d346e25a8d1a9c6f11342758fb885ff0b2417f4e27817e179c2244e15811a090a700c7050e1a1b8a6fdc7370d0d37262378487090a37246e14def826a36da289c4b110ae4b442894de9837605726efc1bf267136de0dd815e9a470adc16089f69a371cb498e480b85f20bc466644679a46119c9b48db7101631a4705842f0b06001423a8e229017346c6db84670b06202c0778005085e31ba405c467085e160c6208d2308ce346c1e28b9f101633ca68dc4691a3636de21984678b06119c6208d2307c60f3c6db4ddb82e6023413787909ba3359c1768cec9b97181c6514dc9a6d236a26dbc123080d34f6303862c9a374da42c18d1b18c5348e2c18d229a7334e466682f31aa134e617682e919a931262c18c491a3e348e2338dca989334e46898d3d189210dc23e8d229a7b160c68d4d399a7210cc6244d39895e06b40cf8583000a03bc1fb812e9a37119c002480b8e3a06c417c82f305da202c6988d971af2015c10d8295861e339c297829490170bb417983f71a2635fc6ab821b0c0e202a65cc2312421202e38c81b100ae0c3c0fd82df067e1bb2233c3e31016346c233936905e634e46d48cb908de04b46d64d39a6d2121424584791c16383c6458d8299734da401b85471b52306c6bf8475042e48546d8865b23e1119e68d880b08ce0be46e144679a36202c077850d0a16123c91b83c308ce32e268dc80b1a36336c2478d049a37346c696d36919d1346e4058d1788f2336a405c42f07e6202a683cd0519730bb46bc4c1d8fb61dfa405c80b26d22fec72084871c452fee24684811c61202e4058a1d890211d4705480b9c1e11bc71143e387c6) (q (ReplayFast.packedGroup 6 0x3da4311848b239104468248e931fc6044467c804d0f121d5c037802f15c101ae291871b0e1a1c64382917722e608040068049002e4ed49cc85f71d223fbc78880cd00524ac403587570f254e668248e931e261e1c9cc53b582ce02e29d8c5250a4617c2558cab1054e0afc4f5519b80c24a648cd82908f1f1e3c0f553a98f121f6c8d8431386260802558c9d5055a2ac24cac99501494ae608d84aaa51f070495c4995a72602049c9859d10660a0c9c98223051626542fb8e911fde16ac29f83c9203600bc1e384250f921aa48bc8391065e08aa4cac8332726088c14590491d263fc41e4901d251e40c421189951e254e7e0158e88a73b0d1404a9298a5d30d141214b1b87e61a1a55bc71b0e320b8416f834101c606ca4fdd2e913f5246648c82ab057a2ac248ccab7054e2c6a48ac63f0ccd1a2e39783990bee245448c85e5055206f458e83ab03de1f0c3de8b3b16461fbc284863f0d1620829c3c18f02b14dfe3968b4a8d17169c05f85f7089215a46fe8827105620748ca868b0b994d5616f82e106fa40928dcd25d23721f1a95cc73525721f1a416c82d00d94d0e0279388932b020c4ca502d966a339e16089fa96ab0a2c38687190e0a1c4c1c88397027e05bc67391e2826f04dc5aa5025803a02e2673d02d06ad20ce41982ad055627c2419cb1b058227aa3c3c2bf0b1227ea35bcac313aa18747a980cd1dd9044610c91fc814b0444052883284af0cec28c40a58e0a4d0c2ab900f04c6029467385570d6e403a052c787064a1e1c1029343014a155c80782630abe406c29f939d1e2200d49bf825704360fb47f0902500a215b49aa8263270e27c427e836d13814d5659b82ab0582107c0f5902f0f1247fe3b08d4c84af157c2ab901b1e2200d480782630a4e14947488223019a4cc46a393551ffe3fbc9c591ff04ad4e7621b9343014a155c807826326ff1c3438286e901511e1e9a180a50aae403c131855f20361c343828fdb0f0e1ba257ec2bf13811e1e21b8f11006a107c9a4902e814b1aa49bf80a5064e18ba052d37f040a155c80786b92086157c80d853f15fa086c1f68fe1204a10dc788856d00a2098c9c389f105560dc40f580a50ebe1e1a9c3c0350ada0144156938695fb155c80786b92086098c2af901b0a7e3a440178437083e3c4481780cd15fa35329bfc557201e098c382926727254d0e38687050dca4e741319343273e4dfc5a9539f8e1a1c14372939d26860c949cf537f8d6a4dfa9cfc70d0e0a1b949ce939f0d6a4ea29d7c63f0cd54ea6131870d0e0a1b94054d375166d0296054800301494e7e9a1937f8b3a412a9a1c2630e0a4dfc131870d0e0a3f6c35c86b5208e412c9cf83b124d2065c21b84031e2a3a5406689d5268608341aa91771fc94e7e1319392a73b1c3438286e5201e404c9ce924d0b3a4e7a9c4c02f27114e7e1278fe90a4a0234120828b1fae1c149cf93af24d24c14743820d27522c4a9d7d39f27522c4c1578bcca7531acc21b900ca74b0ad41588af4a73f0ae42e482b313d14e762ce86251fb62d4a9cdc2bb13f14e4e9c989f1057a27529c9c2bf05822ada9c4c06d2396206299dce790a313f6e56282bf13f920ce08888330aae4122419c11110661674824483d8bf219ac424883c90671c3438286e520224e24419870505664cec7ed53898e1a1c14372901126fe40449c482bd06de2b129c4c70524ce2adc15f89f08d6f0dbc35b8b52a6fb0aa458e537b857227729bac2c113f94d6614585f0a663149c29285230e1a4d6418782e10032050c101828b06a9409e8138b26a50f18943118b54a05b038c170502786c60d6c9be8a729a9700bc0268cf91ae201b2570c3c920391ade38687050dd213f494341118b0614a4292871b0e1a1c6457082050d6e352c131824f249a3fa421b8433011a38542b0900504820a2c14682231fae00f49829389027e00e41a98f5b02d604426a5c6b715c208142c185250e1a1c149269011086e10cc211824b0dd2158480e90311fe20234120828b1a9520ce1ba837306d62abc9348bcc8d6f2b841028833205a1adc2fb9027266214fc38687050dd22d4c35a86b91e1e411c7ef855f0ad6406401a8e1b9c360f1a813d02726634e1427e8a7306da47d61928b32a04f149c292870d0e0a1ba49988b5326b21ae41878f0f0c6a060c7b3815114e51ade81682050b0614fc78986b7083e10bc818901d010a00d49478fe3044615ac1f6902700a20f1c3e487d10f9645d43b187451f5e4dec05146b7a05a20cc78982050b061c3438286e9208a1adc7f1822307923c4c292853f0a46407401a85f107da0a0c813805126ea3eba35bc15704363a4c066802901521d8c3e892ed203a157c82686b713f940b641982050a4a1c3438284370866108c37493930bee4cc45a9832f0d72406481685a91a1a20c441b917922ea1f3c8fa92ed1fda3a3c046821b04823f7c1418faf07da014481153938e1a1c1421b86e9084610cc41982050b06158480e9031251e352e7f182231a96209c9c983ed204d4e4e9ab93918cb618ba6a5c52522f245d46a58ff1011a09041418faf07da0144813528f8a4a148c10d8e9325da1f248bc85f105060a2c0e68ff0906708142c1870d0e0a20cc80885f71e0e4a3c7eb8223272240142af842f0dca404c80686b316a54e4601a93898ad6149429f85230be2) (ReplayFast.packedGroup 6 0x1c6414d828d27364efe08d81b2a6ab4efc9e04ae185f63a0c052806b279a00f42ab85270a4a4f0c18e812326aa2b841278f571fce0bc47f953cd80d60bec741822110b13fe61788f569ebf40a47af82f11ff13a0e17d80811d054f0e70a837d22fd4dee80e82651e113a0e17d83ed014a01ac29485270e361c3438c87050e2621641d6829b08020fdc2b086151d060c7408d812300fa461c255939b03660a340629261278e4dec99293c3279a083c7f182651e014f365888aff096a2c2a9bdc85926aa4c14076838b08964dec9e682b1147e294c25a8a4ca79b2c4c5888aff16161c8c8b1537b85720acc4f389df13c61cac8b14e838652216214dc29b05720a8415989d690b33a0c42c82b726f54ed638687190e0a0c748c3429d853a0adc15082b3159540060a58356853b400457a829d159d476e03181fea3973a041078e9093c3472c039431380be0c4a17dd1db0b3a029403591db276a278417d8a4ca6131c3438c87050e2617548f142fb814a01ac8ed93b513c20bec2cd8a5313ca4c2425b93cb9d1a08347ee53098e2617548bb930909564f1c25a8a3ea76b16742ab89e105f6166c1588b110e262c2c1f593b5096a4bac57f53b59e9640fc82084371c0240ec3598b12a3b7029403591db276a0c9403580a523b64ed44f08a4d27720cac52953b585f6278474189e5149a0f24203832914a64c2425b8586a6133a0c18e916aa3b7029403591db064a029403591db13c20bec1e48407079e0cac5d951db8562278417d85e51d062bec05f83ad06b22c2c1e48561080e18541e784490fd61e8c424830101de0ca45888d1b26822bfa4f0c2b905664ed42ce82b713ba166c4f382fb07d6155c1ac870d0e0a278c9e591db04ca093c2e489e907160dfc37184f7137e276c98489e0a7971c4c2ea91770956277c25a93c7a07e093c7f553b585f64ed41118325278d4f267b485f71ed54f1e9d282a105720adc50181ef05164f0c9e2c527145a0f242b08b550c5212dc51853b585720acc15b89dd05f64e944f18329096e279a9d2d03d0bee40fa17dc35905f64e949da8325095e28bc9478a4ca76b0ffc9d283f30ac21a0417d8325056a4ed29d2c3ff07e6158434091f10c2a0bec09393a514a60fcc526872d097a28fc8b1844b206d0bee15b82b905420acc1f983ff0ac20bec9e2832514054f1611185610d0247c4293871b051e04ac09384bd1c2240da17dc68106b20bea8edc53f23b63a4c7f1804d27114f0e99285f727833fc41268f128f531e843d447838ad633e43c1858ea77f09941278f02a77b371474a53bb8756320433542fb85f6279a9dcc359145e12dc9474bb3856a17945d98bcb096e2f129dbc63f0c4638cc28c53b5895e2f2c5e281bf0e5a188c28c88131092346c25e8bb8a74b12bc1588b0b162206fc3968519102621243118d1b097a2bfa9cec63f24212ece15a8bc517662f2c0df80bf0e5a112497c8518a737068c9ce8290a733052c0a0839485374e644f2829b14114e6614f82b1159d4ae61a082e2a3374ee4517829d14114006157829b16c53a0e9d2885913c92fe638d871907be471c00b919a97bb0b249034b479f4e42947e842fb8e5612bc25e89e313be188c68d9163109a211c40b87a10a2211d4180406b85f602040354abb8e461874333406b85f6100c0354995896a4ae45a0406b80d60bec4ca8b5102222b0438687190e0a0c7409691870b0e12dc5a54995865204422c3d03d041e3f7217dc06b014a26542c3859d0b0e0eb42cd8b51063a2b044fc82a51676142405f83eb07fe2aec31182fa95772c8c1ce871b0e1a1c64382871303be17548b984ab025e04c45a0816502064cd453987ad036e06522c3c3250b0d2ade16490028b0f0eb4194831d16462d4456085230e361c3438c870513f20a9458e8abb0b0e3a4410680cd1fc23c44100917302ce00345ee45878abe149c291871b0e1a1c643828587041e08647498e891d0245dc100828f22e63a0c0068017156e4ed48f88e851caa3a3c1668bf895772aec10c939896371c143898b1b0ac126564ca859d014a01ac4ca85250a460cac5a885f106422c8c11181df16661c341458b47037a27e25a3c63f16661cbc1ac83ab0f821f0c3d5876d06124d1c1638b2706ae04fc0a58a7326162d1a7f7c59d04452656035811196664e6c560406b814a265403584030221363619f8e1495c33dac82687e785e240022c6c9f7057e2afa17dc5571d2a1f9c1068fe4822301ac2cd859d0aae0eb429389fb0e56044418e83ff07d6163415f89ed13e618fc28482fb041a2aee3118e9485f70c744f683ad05f606a42ea8119156e3f947aa82f11fa90bee1ce83590bca1c4c09784ab01de27d499a87a90f561e84411830105f61aac1648fdb06fe27ba2c6c59d27620a0c1f583ff0b3627ec2ab89d51572142405f86231d2a1f9c067858c8fcf155c3f390291fca00bc02793770ada36322c6cab3073a1c6c38687190e0a1c4c0ef85d522e612ac0988abb266a040c2c641118aae476c82683ff090640fa035c06b07ee100408885f7203640f409184851ed1044620083f7203a40fc09184851ed501ae19283ad27620a0c194831d13f601ac08885f71d223f841068ab913aa2acc067863f15c23fbc2af93998c46412a7f7c72b0ac2101c30a83cf0cca389c3f7884c95c30fcc093901b157e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e120eec53f0792108c75391590efe1df43e791951a420772753c02d00763a9a68ecd1d0ef942ee102853f0b56173c83cc831107245e43c0907922b1414e8bb89f916660aa48294ed58b3a088c102853f10660a2c85d85f71daa3aac01691590efe1f3c83dc3c91a4241ea76ad0bb0bee08142ce8833050614fc1e4842321e64564016803b1da943ce3bc877f22f21f3c0e68d2121e542ee2ce883304460a2c85d9177a1163ab466f877f0f9e43d61e48d2120f942ee10288330506414e29f83c90846414c8ac803b005a3b5a829c7790efe45e43e781cd1a4243d23b2c76501a137de2b68df69f5f2c8416089ec908306e41b888409e8b20243df4f29853a24645604f1980664e2c62391589cfb39f41768ebc9b8b42ec1768fce972f04d49468b9695fb371473f82ed1d7d26567948e7a8fb74e6426e47afa31a104a35bc03722b104de03581370d6e081c3d7825f22ca09748bb8f188f5f1ebc4fc8b3b0d6e081c10a81110fb629cc5a5870524ce06dc05f85e50e260ca418e8b5116461cb41ce863f1e8a2d4c1bf8b2702660b249a392250f5a2d043f7810b097a11241e784aa8fb72cec284820702221c142f2916923ca2c9c5a9839b0d1e0ca418e8b5116461c8c3ed47af8d6e04444ca8a5905660afc1098207042a149c38287af0c2a155c194831d038e27ec4f68afd07621cac31f837f0cca3f6c4268817101a27da3d7c2bf056608541038a590e0a0ca418e81c713f627b41d889f70c7e1cac386870503763d147ed837f0dc627bc27093470f5e145a7a2c61d101a39e433249958d6e0acc15f89f30a12081c08887050bca45a48f289ef1fb61a3c39289949e530bb475d4afd93de1c3438c870513da0b7c1649053230e3aea4cac39b06520c744fd89ed0fb718fc95493468d6f2ac408886b70fb62b048b2899522ee4e6c14685570abe14a4291871b0e320eb40d988290236041c08e92008fb71adc2af855715620a0c57e825f22ca097415c93251e8245dc78c8d4b0ad646041f68f4500a23ebc200878922ea3d2c3ed8827236212cc9044afd9e521adc0888a5915fa0ca455f8ac306b218bc1bf8ab522cf04cc839c0f724a13ca635b855f1562044429385250e0a49a48b490731582097c8b2825d0486483400e82e31e520bb477e8177088141ce38281c524d2157c2ab82830e361c64839825f22ca097415c93251e8245dc146939b1e3206cc6a5811b230141ce8f28fdb0e0a45a455a868f13aa49a41ac93cc8d6f4e4c83986b7158141ce12f916504ba459c19f8f5316370bbc79446b7963629649c9811106b21c3438289d5036e1adc7ed837f0dc62ad4270813301ee05748df881124ea2afa35bc11106522b0c18e8ab30c7e1cac4ea861d01ee41cc09186b70bee19944268817101a2afa58dd39302220df48b38ac102224e4c1be8b1b22cf149c292825f22ca09741218f53003a0bbc1718f28a0e73bfc7e980cd0bee41b673f84031fa1265612d825f04ba3cda09bc06b013a2ac4088939306b20eb49e79073042a081c09b86150aae26540eb906d14e60ca418e8b51164618fc984937f0cc941b61d685270a460df40b3906d1eee0bb4829831d05bd265630a8207042a0d6404e82b3057e459c52c8329063a27ec4f6872b1329459e1c5908d865218ba836c70d0e321c14389831323c504de8398213040e0854558939302220d6404e916703ae04dc539832916a24dfc311831d1646265631f93090cc904de1d6835907521c4c1c58167065204dc311908d025a4ed4835906d07e226545a55167a0e6084c103821527260d6404e811105660afc8b38a59065227ec395831d13da18fc98486230cc94c2642688450eda1e9c184830d05da06249c35167956204441d6838b02ce3f6c19489fb0c3a42349da840320d9423677593091d4941ce9c981110a4e149484691671582097c1248329063a2b6c317837f1c2a2b9c16f82c920e54f4642a86bca2cf423430a8ab1272604441d693cf0a4a4f4412f82490572459c52c83290c5e0dfc70a80f71ef94c8e279880d0eea4c8a8b3c35907160df44f48e1513b61c947be868f05da1af48b38336a7a342342ab8ab1272604441d693cf0a4e4f4452c8329063a2acc317837f156a0b7c16480f71f1a17dc7c553d193aa0d641c5837d1fb62ad434793cd8c2a4bc455f508d95624e4c08883ad279e14949e6908d15814f3e38d871902e64f429e6c11127260eb4558871b0e324f349e793d18f220464062808b03654f3e9c98525279e423612f82491b1b4f4417c82ed211a363485f53d19fa63df41778e15067e3e329e7c111063a04449c993cd065227ec4ea8a5906b2027455993d11fb64f3c55f53d18e1a1c1421b86e2a79f06dc0b084f3101a0bb493b8813031e1eac903416189e620348e08160a79b4e4c088852506fa05cc70a93cd04be09247be82f921194f369c9811106fa2c6e1c585270bca2ae47ed8509163627ec18e861d0e4a2ad416f8ab30c7e0b249a790bf108a17dc3324b1b8b362c6a9c9c11115fb1c149334a5994b20acc57e4a59937e0ae452c4ab185362ac456089f9054a2c72088c859272604423b5c7270ed54f0693191c70521466e00083c69d070adc15c8a3095c3279c15c8b1085f7466c15b82b90542280a052c05f040101ae03580a505f63a0c9e68ae104424d548bb83ad0e36) (ReplayFast.packedGroup 6 0x1c3438987ff0f561e1a8c3c2f7208145961788ffaa0d31a4c09c84ce9eef3ddc1038f689fb71bc4436c21320791bc638687190e0a45948c385878b0e08543784787893a233c22582c70c251bc610390688cdb1814318458d8b1a0c7419489fb0e5a12dc37889f90cda2c8a378c9fb0de212dc39682bf0f0e27b49d786230c7e2134436881714b23a9c8f284ef1fb51bc625b872d13aa2acc336c1bf276d19a633686f10cd14c2644188810a7916362c68b4a93f727ec5a852d9828205f2967c0c90365493e30e872d249d4aa60dd89c8a4e313dc26e42fd859218fc17e92a90f3e063c93852a985fa1e7c3d087b1108e0ce43778664a51b1894945c0f7092549c63d39206a49f1444925c8131022212441d86670dea482a756c4ab1d5a1292912c0910481421684293c6a4131afc8c9d28b02b946363478336a2ef4b649a250858492097c84251659d1a08547714ea1842a081c7504e338c7e38cc2884fe1843208341098fe0a11745949aa44fb89f64a0a76bc72d0a312ade08a83188abb084c7b4416186ee0582199d2d9231d01ae2ae8333064a422c0358ed70ab6170c2938ab70bba43ca845d07b16152ade3828325038e0ca47c2861d07620d6418e85e50a0643d483e916905be422c15881d714422adc50a508b8e462b6c573863f211543d630e87230fb53b5e1948b51063a27e45a581bf0bba2c8c31f921116a52186081849c8abb0ccc192855c8fb713cc406837726551576199806b0b861c142f28ed714b249a48b491e506b2157415982b920f2276c4f485030e620ca418e839b0d1e414c4ec861d0c7e492c35e455d86661c1476b8a5900d64794934835922d215542ad85270e1a17947ed855d06520c7439280ef20a60b7c7bf858920f22acc55a8421086a140c31f88610fb62af276bc33300d63b5c15982b920f20dcc19490530bba27a430e93229daf01ac2ee80f70abb0ccc38281c7063a0ec41949053156201ac2ae85550ab614fc7ed8ed70c3a3f447b68fab0b123b5276bc55d0aaa149c291870d0e26048c093840722d6108421a939b17f2137476b507da0fa29a2879cb1305622952876cf6d04ba3bfa85dceff05de3bc2845c68f269e4f42430c39d10c142069278516a0fb29cc15889cea0f729341588b4aa0f3278c15c8abea0a727ec1598ae0a04f1cb45884e618432084c7304f7fa1da39867308f7f20953fbe57e93bc9f0b2c441588a529eff0bc417c8ffe9ebf4ea46fb4ebb9d220bbc75d4f518e4e13bc28a4f3f84b609847864f2989e60dc48dc43338666044278ec2fb106520f6395883c9d5b043c232433381020ccc088475383420c623a1c7530e8528e626e84d7028a485a199c32b17663ab41998f1d056a28e428493150e5e01ac2aa822303de3c7c31f85e5149a0dac2ee93b90f8e295499887bd269e288278ecead06662ecc0358a2f0aaa088c0f78f1f178a06fc2ee8f1c9e3f285415a8b7c9e3b2f2c5e2939d17993ba639a92710f8d3ab6195806b176615541118333056e0ae40f78a0f1d5a3a0a76bd22f23f13ab631f872b05720adc2e18a2d0bba28cc1ba861d096e13bc333918f1076211a755c7310a313a9e39885109cc343b47b44e579f0a3d7a63acf7f04923db2199cbb300d631d419589f9166606f459d80bf0aaa088c0f78b2303be17943898b510e5e18fc19983ab0f821f0c3d587ef266a0c342248b4101fe0f3c25e84aa98eb0cac5d9806b0aaa088c0f78faf205a395c160863f13ee070463a4e57976601ac2aa822303de27c47d7902d0c7e2cc40df8c758bba48440544bb385f620cc48cc9f926fa2cca14ecf29053a246459982a316392cae9cd81b28f3320b46f0406b8a5601aa345c667109a4dcc42243d9805a4b3a1e4c0e703650cce1ac87052662409a161c36d237107762b683d8826f052c0a1846480d704dc03581dd058616748b280810a4a148c111828b05f6090418d936c858704dc040853f00d604dc10281dd079216744fc822303be149429185f116760a2c0f78b2305860a0c1998c0d019a1de43be877b22f246543a292b11d56163c2e6c51f0b9d0cce035813703ba0f2429f859d0446077c29285230be20a0c0f78325166608144fc8b3b05162c8c16190bb1cae3c7466f8c750efa1dec28f91950e8a17342ca86a91d4e1a2a161c0bf0506179459591590ef21df43bd91790f321d141618333019a3ba45d9858f0106147c1164333873a142478f8f51039a163c2ca84470a3e159c39787eb0fda08ac3d586ff06660c221e4c32501020f22625cc4b0ef10f261e4916505f60a2c7f743c9840a20cc141859d04460a2c1e44b2b805a00cc73043c98a7e0f2476a8c6b22b21de43bf91790f9e2cac2fb907b25623cfa595d07d1e823b5c0668f1893e72cac16089f283bb04dc19281dc9d471c6c38c8705001a005c02d805f017249a40e2919297673ab41458ea296ab41e42e941dd83ba020409b41dda0a6077417d806b04be092409b859d04460a2c756802d04b641d484581ef040a149c29f83c921ea15843e887cb0eb21d145aa8de10c522ecc039505383ba01ac09b808105720bec15b824904be096c2ce820504460a2c0f790751d5a00b414590f5278a364c84283e92101077609b808103b93b5601d8d6083bb04dc2ce820500d6088c76a8b3313f20aa458e828b20a642ec0ee4ea786b2)) (q (ReplayFast.packedGroup 6 0x2de6595921f096e2da65c182c116f12d7e5af82c116d1487e25b921da55629328a6ca29055628fa5c1cbc505522daa595d31316562f2c1548b6e9657453490e47eb864a1faa53dd37900dd1fae38983210b060fac97587eb1423284453d8b2b178a28b45bcc2ad16c128463968a11037e146440988490cd64ebc31e8b8305822de2508c72d1422213440b851914ff07049544a118cd64ebc31e8a108fd729fc3f5921ea557281c1558a2c830f0b240c343c98e361c64389831903660f2495c517789e645da1e4c71b0e32038c1e450b59f92410c17690b4a3fb025474851af8e5e0eaa879c57707bd1f9e3f38f6aa1db181c17050b196da2e541b18a92a10f1cb43978bc4a0f30bbc7c64ea38e5e4eea3c3d3a50f0e0bb47514ff3805a46ba78fc54b26852e0e31e863f17053a8e85785f721613a462dc824494f729ec5484e3789d62ef26c6cbcd15260da45ca4a7f94fe2a52546c35b06da0dbc5464bf983a609ea5c0d2010aee101a595c72f26621f0442493af0cd618f45c047eb86da1faa53fca7f05562ab253dcaa7055629ea0acc1b906da4cc495581588fd74a3c3f58b2a96db0db41ad8a888de31c6c38687190e0a1bc2595cbf1251e2f2a3f5c2ab16d91bc61118321270d062e382806b0152062c3788f1f0bde17b442c8f85038e0ec418e811b024636445958291018a2fe498291e51a461fac7c24bf98e0a02a442c83b100d6422c69191e50dba3f6c31180f721d9208e045808903651bc60c580a900d61c1478f85ef0bda27d442c81c707620c7437893cf1b1a208c09793410352041c14893c3002a010c90048238de210e40c58f1f00d627d405488590de217bc18e8d8d10462fe26c6cea304012fe63788f1f031601ac4fa80a910b2071c38283b1023a2cac21b85ed084612f49e78f850e1a41f47f987eb23fa479437192031fb6181407b84d71c6e4d5458346f18e0a062c0548f1f10b2071c1d88f8500d627d484390f31a461b743788431080d1bc684380a90e0a21640e3831d076217bc8b58bf902162cac6c681d71fc21bc474a865f1d2136363118d8d096e41e458551fd91f20ae443e50f383163c7c0548f8500d627d4843870510b2071c1d8918121164c947a58b2b0432042c2598ff2a10f02a43828859038e01ac1d88127023a188c595908b1a46479436e90ed01ee3f6a595c71b0e320a2c1468b2a9fe72bfc15c89de9e3f062c14d80a89b1b3d3412690868683039c1a082dc8fd718bc3f548239fc247f412f91ca8fd7188c7f98d8c8dcb02540d9458d897a4baa0c5c0a9064a0c840c582b5056e294c50a9373096e0adc9b9836b0f8e1f0442484c78c7e1cb49c5418b80d602a4192930105f643cc90183210506081478f82b91d06289c5078a2d096e18fc1ce85090e5a0ae438685e50b1a1b943f5881310463aac753818b0376138422389c90812131c9418a2a8b1b18fc39685e50b1a4e2a78fc0a9064a0c845e58bc51e3e28bc25b93938c7e1cb474e881310924e2e3118666a70f488c1014161837605827f9c24f04be3fca08ac11526460c629c2c1a306ad4dfe7ab824f1ed54df600b80c725314dce5e282b514993636826824904ba36347a94efd84be097477e536d84be3f4a19ac1bb02663aac3dc8334a6ab4f247bec25f04923df22c6c84d102e14640c581890b194c0698088a5056a25da980c2b70572224a879d0f312f20ad445350f3856e0ae444b42afa1e625e415788faa1e70acc15b88eca0fb21fc15c88faa0a7074c0e881d526013f6e52c907c9f0b414c7c24919a1e60acc15c89e881532464054832906560a72378cfdb04321bc299ac0df26c94cc60dc836d07554c2625e91f8a413115c3094e9d837e14624f9c2131d3924664f980a90e0a2c745a88b4b24122462925c4b709e20b0a904c4b70e5a0c9418e8ac11646078431f86230cce213442288170f4e397c9a38a7322d22c9a8e1c52f0a6a17c28c7c197076140b627a92089ebf1c8c7af4faf8a2a4b9c40988110dea212441d86630bee463a7afc1bb16593c76099836323dd348e2d885e2967739e43344b2d86ee13cc30e924b0a2927d62b785a0830f31241b48133030d27ce0548ab1064a3c722c6c84d108a1fbc3d384491ebe0c32054c0a900d6163419589f9169606fc59d80bf122e246c90185e50e262d4439684b70a32204c40787e908920f3c4f9832125d62c8c3728b4093e72d2c4fc8b51096e06fc39685191026245c48d920306422c8c37284bd1681244e7de846b1f511e1e7e285f71f851b9e8b691c28dcb21243c386152639132e0f88064815302a44898d23166102a62c6832b122602a42c685ed0bde01ac81689f326120c847d784cb096a2cb416089f4899718fc39884cb058207044fa8eab102621243c386150ccd132e1ce87310a061c342f289f1165a06fc05f92fb02063aac2048813101e1ffc410874b093a04c4265844b09be2cba054c913015212dc81640a992261cc42c685ed0bde01ac2f28713205a27cc98484bd06424bac8fc8faf079e115c302863f266207043868705251e48441ac80a90dca10d4373533193e22cbc0df80bf09c646a2984d3090582242c486853ca6570f0c1df84a4a64707541e186110a79244e192858c92232444489853c9cc339847f753158e0a1c4c08584bf0d0e1814254458d8b1a04423c3c6450206) (q (ReplayFast.packedGroup 6 0x3ba2326c3a50c9a1c7a8a7d14f0405507ea0f82f905de3e0aa10c65309554bbe1a392eea83f3d741788ff6a83b182c16f541b8c4a188c4de541985261bb406382008c131834304871ea82f193c38f860d0959505633f92d6a82715d41004a8385922a0aa08c6030c021c7aa07c67f23e1502e34d83568d771a3427486baa5cb1c9c27786250d1e192697285108c8f1924323853ca37b353433b84109d5b165ca0546958d321a5438584bb1bf618a475683db237950363988e9ca817166c8de4ff98e6e1b8a782ceef05e23c127f3cff91fcd50260508ceb04163892567c17d013a0792039c64b095501c6039800100e10aae1558acf13ca0aa457a457b8af61c7aa01c62328054e4e9c9844093af47dc0be42aba8120b0415589d6a8132b2c15689dca80f03ec07c83a724c206cc09e929ea80b16247bf54038c4a2c5257bcaf713ce0b0458844cb80ea132aa00c3c1077a1102623cc4719094ffe274844d22614ff6885847521f9073e2ad81cf0bc54fee302845ea7f3294c15a8b50a7ef49f41c85133a266444a59acb351d062f2a93cc1bd01a249e41d553f58a4614b42f153f3871a178437553f18b66178a9f7c1090631119e233826ca7db084c6064799809e17dc2a082190f314fae2d4825f1a194f961df93e4a7d3298457c836915bd2abe1b08aae9a970a2c6a54a8f89e2138c5474aa389e2138c55153e7960a2c3c2768a66a48313c492051cd89c647322bcc5b90af14f4e2a993d2a537170c94d50878e56421a606c54d181913ee34c84faa3b715fc8ed4d29821e34a2264c505099148068c992009703464c5c053e58aee14f29f1c72d0a294f864cc844d1345045608a918aa7bf21ac82f848508d63efa9eed3dd2265352e02b8d4a812f025c26a814ca26744cc23c8fd0a7bb11dc24793dd04163eea9e7d3dd279e3db29eec477091e3d8a872d0e520ba082c809535989e213ac582483d8c7e162441e4ae3826a04cc57145798af24d62835cf7520d54f6e0e081bb14c14f66237848122614f26243847f08da3ee2920c4e314c9472e02892409fc33dcc10493c89d433f8475091caa7af11ac81c53d58a9e412a9e9c54b0a8a4122888c5470a9a154c8884d4b8af207fa2fec2111a9517ee2fd85fd1d694f469e88e6f1cea11dc73f53d1a7a2123c23c8ee0a7a33b6423d8ecea79f11e481c53cda79a3b24743820b1d314f369e6900f04223f5a9e6c209042e41629e4cf730422412c92a8f68a78f40547ae847b203d4ee623584831dc1278640c802f13c14d0e135927ea67718449a15331806e39ba94dc54b0aa1487684580a881cb039423051fd9f7211dc7d24de9826a139c6f44b75826a04cc5ba4f1984a63c628c9c3bf077a101a1aac231027e0e041aa46c18d1e04cc3604b5f84620e0c13c4b2d813a09da53fc68d026a13b426746c1a3261b023dcc80d0f724a921f7c321165a062c2f08325229a2cac1f78b690c7e2cb42d8871316be29fc7d7c5770be12d7e98981bf1c850fbe19283ef165a062c9e391fc87df0c841f74a7f895e12d49758b5e87df062c1928b69229a2cac1f78b2d0bc206fc9ce931287df0c9459683ef03163ebc53f91fd8bc22e0a541c363236a2a0c9854e438e5a390a5f2c08125352db639684b52676346a04dc1a10352026c8b647198e3209ea596c3251656062c90e8b2d23fa4e1c1928b2b243a2cb45b48b6d26624f245f24b6d85520b045b68b5d22ce29f28fec32516d206fc98993b917ca0d949db47198e361c642dc824523fa02440d95207a40e063c19c53b9837e0aa4160836f16ba4ede34793b4965b062c1f78faf276e2cb27d7c70d1f5d4de613d833f05012cb61928b2b16d248749899379037e12dc596537985520b0453e9351896e3d7a989d37905824c4a90ec32516d2062c9dc93c717064e1c192921d16564d449e4c13306c641ca9e3c32516d22cac192921d0d1e0d943968503064a1794190914d0c7e4d3c42a84ef24154f16347836503824ed29dcc32503160fbc38693b9170629fc7d7c1c3027e0e040bd835301f20c848e182e094ff2cac30e8b690e5a29fc9a884f306ee4eec5178b791f5d4eee27984b705854ee60c583ef276f0e0c1405351a6a2273a9dac61b096e13bc973521da43a28823bac775241525be256896ea753074c13b5393a70609ea955c36f25554e1e1c6870d0e0a13f49c35351a6aa272290ed1551435453690e914c952f0d8c1b28a9697530ddc5d44c818c3a1c8c0de935119024c721f7c32507de2da29bcd31305522dc2378c08104450fbe192937907de1c4c19093a9243a4e4c25a808116be16341ee86f0a753062c05b93a897072e0c51953a9a6f212dc1928a7f0642453439693b6a3cf0e248f352ab86ca2e5290ed2ab058248729ccc359270f17843744b2d8e5a4cc45969312a6f30c9459551e78bc2479a3b2c7650a2d095e396863d096a095a9aac2ab13854d0e0758464a5574aac5be46ab90421aac3315331952629e61568a78a6272f341568b66a573154c76a41dd80a207728a6ca0f229a2852955c2ad16ad284639391a88fd70e248f343ef831602dc19287eb07de12bc2c1871316560c842c68a10a43f22941558892a43b0aa45ac514d855627fa3f5c18b016e1faa5c1ca0d05562952502cb5f229a28125b4cb6924392d7e5af82ad05522ee23f5c7eb064a) (ReplayFast.packedGroup 6 0x34fc9c18dea845f08bc1678ca905d2303c6b24795951a2a5c542422f859e08bc65442cf99d60e8c1d292f705ce3592129c24701421e649038d3e845f0bdc71741e783ce38a41e2822f04a6319416781e484a7079c714822f0f3234fc16886dd19d600ec05083a30742094c1c9814f188e3222117cceb045e35941738d84876b181431942d18f2a38ba167c3a3074209d4688425982ee4d7a117c3a3074a303c71782f925ee32a20f3c3a3074a1e5471781e71a1235920f3cceb03ce02741e281e5164a34fc12a803b0f2a38bc2a583a307420b9c6c28173072630b4354942f22b1079e5928d3f0b56152c1da80a118ca00d412c8083045e053c64281e70eb508be5928d3f18ca33ac1738d850106096401a85ab0a960ed40508b9103cf45e411792b103960b44167881d03ce1cfa5c8c3a3074220c466886a907252c965928d8505ce33aa592c3a707464e0c3ca8e2f0b860f146a78b2517221b7c2204b258f2a38bc1d383a32706353c6328b250a9600d40ce81a502fa1b7c1d183a1281e38941c8862f048e196c6759409264e45625c8c3a307420e4a592c7951c5e1c440d28c3d09ba387c69284711c0d1e56675864387460e9417c82ef19524bdc6b243398a1a4b0219bc09d25e90c1e1648813101e1eac3d88339066e063c112830703be0a4a320c7b109e61a3c09992a506d24d3c9a291ed25ea19043218794963b02841068c04963306740d5812e8ff31fe44084b17a7ea48fa419c5230a5e18ca372c3650f3d08f611e80910dc91e3e6288c428f0b507c85182ed1f5516fe2a293d48b4711ac2418f488a6714b429285a0885b14c429485a0845714cc29585a0844f462c8b541fda59605ea0f5c78503d507a605088330f1e305c106804d085a354c0fe8db90b4634d42d585bf044e091c66b854d005a45643bc917922ea08ac16481e8906710b46a985a30b7e07f46dc83a3074a0e9c6d985f716ba0b245ac478f9632168c2df83a3074e088456485a3085a354c2df83a5074e0b2456345a399ae168c62a8833019a305c58c8b17074e0e8c9c18d9f03fa36e42d48227048e028460689130ef217dc8ba8db31bee1e3a419c833163302841038cd6962f02841d283a1162e0a8c15381e116f92c5e1d383a32706367c0fe8db90b4631542d48227048e20cc156891319ad029e0188151014d244e2a686db181920ce2d18c55074e0e8c9c18d9f044e091c0fe8db919ae3034019875da3fe1dfa2d1ccd71a9e34ec6bd4227874607f46dc82271a2a31543ae85a305520e9c11f8535074a08f400e82e51aa609944f782c913d9168e1d081fd1b72089c68a8c5504ca0e9459083a3164a0e9c11f8535047a007417285a28ebb0e9c0fe8db9044e345462a8265074a2c5c1d1823f0a6a08f400e82e51aa60b2458c422783fa36e41d183a5074e34d42df824f16322c5c11392f70b45089e1d283a7162e0e8c58c8c95044e168e1648d52844f0e8c1d28d2b181e369423d8dbe83fb07f469d8cd683fb02846bd87991a6a16fc1138c17009a08340fe824704ea31549d98c4b19ad089e6bd87990b7e34d41d383a1044e168c66b824910662c722d1c7990142091c13a8c5519ae4e04019875c844f35ec6d981fd048e09d462a8cd70066001c3bf87610bc231549c083a30742168c1c941fd9af6335c1138dbf03fa0e8c1d292f727411e661388cc48ebb1d74028878f87e236623aecd35014216fc103878e8b7f02841428d3487af0f5c7e2910708f244aa1ebc913090a11bc87f43b78396472a005c00b19e5035606687988017002c06a84331b61035606a8c2b0aa62e441098ed481ab154c01d8b91080635b46b0400b801635b41eb84031855002e2df8db1001610746fa400b87ae30ac2df8db10016151c06a400b98de02141eb8c2b0b7e36c40198b91039245643ae800b215903561fe826c80171dfc1f38dd5076e1d7406a800b00a20ff4233475d87fa00122dfc3d7185631bc2df8e4126d2383c23c846b000a101471145bf891e11dc65993611c1d0f5e63780331722084c06685bf1bea021405183d70eb916fe2df8d431e32154c2a68db1084e38f2903c28518950f5e286804d009e0f5a5c8d20708722e42903c25d18dd42b617c8e409723097c71e40d581ae03545c84d6d842a09b25c8cd6d1722383a199c72706653e1e8568f8f08ee3e1a856c48f08f242b2625c0830f1f312c28e851b0f1e08b2625d15918961de428f91790459312e62591588f3f0b2431f868f0e461874903879f108a215417f8abb09021afa903c7a70f62481a973c4f303764b9a948c4e910ad171627585c4901313ac985929110ad1ff640487fca8870e9c2f7871e9cc7396473182ef1ca9510630291f8a87b13dc3174149829250f2a1fc10b1b17070c0974c919b1635f42458c90a87b0514013529582964a52751c4f709ad1a7634e86a10a7905560aa8ea2a87715c4327853c800714242828002a87312247105437900a12e2a1ac7d526d550ce01a94290fbe0f1a20ac5090a0a021c2d78414a8631424282850317a950be2d5927e80071f5c3a087e30f92103c00183c6a85314242829428a85b142428285a908194dae284850726d550ae0038c7ca85302142075427809e0f4a9f9c4fd27e5134e269846508c2193c97554258b52104a644c553191101b6014806ca84712fc0394ee98382)))) (q (q (ReplayFast.packedGroup 6 0xafc205475187820f0c53a84d7032e1c041d84499864a50042f084990e7f2374392c2bf12351266158907c8817258c4dc876b13510cf639c837f231e4862167c2cf09da13cc4cf42cf91921394463427d89ea13bc464415b9e9e033477340f3912e0b3c382870d01e6056c461897507860f0426b8971026a06dc4bc82b9121a1cc42738517102246fc13e809d067a36dc9cc897e867b25e439884e7036e04d428b8811237e0ddc97a427d877a0f0419e844082b70f0c1e082cf0e1a03cc26b897112f2225c15c890d12d6179438980bf077a02dc1aa9387088225544bf85c307361a4c09c872512ea06fc28483bf07864ce42728a11263e203c1ac880710424574267849912dd03ce1678979112e0ae4486870d0e2625ac05f8509077e0f0c2708975037e49d4407881b100e03cc46184f906aa25c44aa839b0272215c6f7877281e725ac1678979112e02fc2708f8112ea49d440787e9250220448df81bf0bca1cc48d482b9121a21d41d988ed12fe13dc2f08971081604d413e809d0eca056c027802b01e61cfc3a8806e84fb4c2c78e835904f923b60a788971f0223b4354893e9bd3042c2534c4b8c964caa182c0f70c4a40b2167c8971f0225d418288c312f21cc40df82b9121a23b41de83c1067a24fc167844109c213dc28b8971102203dc8df8de91e3a0d649598954859f0f041e1809d086e0b3c6b98970859f1cc40df896b0bce02fc28483bf078604d42738c4b24ee46a4407881706b24b14959895507361a4c412874b059e12646f7c0ff12dd24fe4ba88c3037e0f041e1897f09e6203440891bf127e02743218955252a25c41bb8dee927f25ac4bc8975118625fc406880f102220ec8df85e7067a1cc41de83c1088213fc4b5850905060ecc1e083c3252a25543208321127d0cf60df8979057224341e083c30b86178421a897f09e60ddc922931f0d123da2182c1bf12f20ae448688ed12d602fc1de83c1016e0c142708f19088225c42f084e512fd0c1605b873112d6179c1de83c10a2e203c408883b060a110427e84f912fe25c4346862523f60d641b2827d84fa08c44aa43058f6202dc4b585090b86178421a897f1e3225c4346931f06b2456c94982970dda25540f78225073604e49a7833d127e0c143a54f85877e0f0c08584bd094d3e064bc82bf112d3a8e1e083c30d323a8a7bcc4f91e313da626b89709e930ef41e18f309e8f44bc23c8fc89e6344a4881847722713ca605b84409e33050453a4ed7a2ae49a2741c2f51ff539069b3922101ce460a71ec1c3263138be0e192d89c534a9498888409c4b3e6c80882f921cd388e17b82f516490bde17b8f6d05d63d6217bc2e905ee400a70fd24127cd383e1388396975b156c5d64e07a01e083c7eb44658c1211926fad383088137ae1c08f789b7f36fc5854dd5825a161a6e6c4f303764a12611d41f184536966d288f89b7f278c662c2ad15990f6e1df83db274e33122d8c5b10b661c7a6dccf29137d36ce41192ce9b631c141494da591d60b0443e4d9f87b6045632b8114876b156c1da4d999f8e3d941778f889b1b177c2ed853c93f73e144fd4d8594aa0aec5e64d7b85762f125d6d2030a7a16d43764aafa01609747984a899b1a2abc544837117592abe1af8aae9adb4bbc1d7871e9acb273c1548a7c9ac313dc8c14d53a02e40d423c8f649a9f043c6624d43a2224f4c80e8541203534fe31386290a79339e8eb930495ef2fc45c38bf30dca2e92518caf719ce0afc15e8a3099cf294c15d8bca966b2cd49fc8e8319cd34ee96d8d3b1f22120c7ce4d3b890a121c8654b9986ee2e6269acad1055a279a580c4b709622c02660c7391981348e7d5847f1f49345668a8fc509063f4a68ac485091e44f2688c5a31e8e11dc7a64cf3a576001a675c3892559335e3549390998b192c2544cb39f4e121c8894ca98652044264ac06b1a4508fe2da823e98cb3da41748ffe98ab31547ec820f2035315610a820720c5305e29a8c169097212c6328c5498df25dc15f889298cb0a941518a2e98ab282415d8b6288b70efc1ed810f0952116c29e4c518502023413c423f994208fc0488296810700d404180a30eb61d8c8bc87d1045a14741e344bf8216192c25f84a8989706ec2738516988f469c6904c37837e3b5a55bc657156d30b661682ed26d930b612f90be985730dc9764c238f0a407a60bc2352349089e1139262980b00a406a4b978402484c02d86ec9723157c3194b5585de0bd417c8f80964b2c9417682f321312c967ce82e71f1d20e6259866a8c8704cc1b4815e85a313b45cb42cf8376139c8f092d1099d094e29285350c6508be11789e905822be2117c2bd057e28ca0f3c22f18ca079c21981e8845f08bc7148ceb04d600cc16780a107460e9c1038c0d0ef21dfc8bc8761150a34fc9c1935b1bd508be67581e703d208bc6c280a107460e8416886dd072209d41038c650066094c028804d1b9a0f9c61142d18c8638ba167c22f1b0a0e8c1d0814f07260e3c16785e11c510b3e1d0822f1b0a0e8c0a7838f048e0e4c35480a1059e33ac2a682d118ca353c69f8285040e2d52168cceb0a9a1c4416883a1074608bc6c2814f07261c242e186e3059e387c1c782470d52054c2e98ca910721e046168c0c85a30e841178d850746053c1c986df05a12a1614292b0859f0e8c1d385ab0b52) (ReplayFast.packedGroup 6 0x10d481f46db805a153436d91588e77152c40c433b8676081439d80f324be1cfe9e5820713e51cee19d873b057a229a39dc33b05760afc15280f312651c962a9915886770efc1de84070e4a167c2c183c30c860cec4d488a7136a3a740df881310924ebc4a58c8f04ae266219dc725077e0ef4203859f0c86160c39d915306760ede45182ad125d0cee19d82ad281a24dc40988490cd618dc31e932b12590cee45588870542220c39f833b1d4e0edc67588ae8e7f18dc31e932b11351cee07982c11156228c0e08eab102621249d7832111151c9643f88fb055a23842c2c2c101e5145e6fb874f1a41137e1de83c320be4424216cfc708f244b2205c951191e26721dbc4e109e613942054307895e4f7a167c89701e624a41568978859b04cc3a541c589e606ec39384b124b64b4428a4175917e236437288ba82bf0ca40c540f381e60b3c0af81c509be145c27083c1078605d416692e323ca485438087050e763404183832512010c1e18386e5064a23a2183c9b5135a25945d1927506ca0c1a166c1750a720c0c01282e1059a23748f2832712422474372890905ef0df476b42cd89fa145c27c82b9137223ec4d489a306ea0c9c0df868d276a26d20bac01b060614c410282010a5214e401282e10a2e05d40eb8725070e485439d842d1d42048c8f2862d05972d545924175860614a429c802505c20b2c0ba817909fa18cc17b83292836404a165c2cb070e10d414042cb8a7213f4294863309f2006c1818531040a080401282e10a6e0ecc1de83bf07820f0c2f183291f0a10b4a0d8d43209a40e481990292006412c80f8f151fca4f842d482cd0596161401a8085076d137e28b88cd064a22ca19ec1231efd07160af80f3059e145c2708529004214dc26f833d038a05e41be838704861cfc2f1908a8ed30c5410041c5838a1cfc18e85390a5225441ba8329064a18b44a788e50c3a075c80941c5838a4b8c1d8873b0f3e1da418e894a8f3f0c744a34769a4ea204441d831d12a224ec4a7868f06ca482a39fc31d1209137e8f2833d863a22ea0afc0f3059e0cf40af92e30a2e137c05f898f12ae0ca439f86e51319137e0af92e30a2e138426f873f836e0ca439f831d129e254449d87230e971a3c1b483048e7f04cc18e893a89bf1d2c97183c107860e7439f8131026a04cc4ad896912ae137c194868912ca0ddc391863f2416215441085e712c51d2e2818509130d1cfe97181b70e7e206c42783290e9603fc081876906f20ca41b4879f101a26b23b4c3bf078625a44b289590c7e2aec25784a68e970e743a581950ed21eb43db887512d20ddc8f7487590ea2f744de473f873a4b8c0db877302061cfc1bc48ed8e260a4a39fc3291f0a2564372899a86f33e144ce415f864a145c39f851709c20ae404f83c1078626e41bc815f13464a544b189a90d1e373412787b882bf06dc09a815f237e20446ef89a8867b053c07982cf0042005447680b912360c9418e87390a72009400d80210a6e14c41708201067a4a64121819b21161b841d8491b8a2e0c9439f48ed99d603ca461c3890bc20a0242bc947191e264a28bc8a30a2e229a320c37f2559145e28b83291155145e39884e110ae21ec0dd88990a2e205c2f38509077e0f0c461888f0736190444188ed104a18fc31e890d9116323c44d48ed87820f0c344868f0d2622bc44f87390712463c26f46419186223c1cd873109c2215c43d81bb1132145c408883b237e205c40785e70a120a0c1d982b310fe0c6c44586410c7e22bc41284f70d26227a461c85710f64b8c44183c307824a5444f813506e641ca42bc8990a1213841e083c310ae222c1ce88c311561cb431f88a70bce235440788210d12340444f868d09fa22ba46ac72d0a2212d47c2889a91871cec27e8529004214dc90a916924d2220c2f1824302f2422a42bc857063e22aa42bc3bf0786323c44d863d096a1cb418d887f114e162419d8510859f03cc167832910ae0c9421648579156229c44c88570b1221fc18d88ed114612bc455872b0a12222c1ce85e70c7e2354410880f11861442476c0812325235629c802507820f0c34484d7113e1a4c346888f115e0b8419e48c38ea2228a42bc8a30a7214a41de83c30ea244bc88584770c6244fa3a8c4f109c6102e43d8f19113d0b3e079840b059d190e32189ad0e6226d2321c72b0e5a26a224cc6e5128d102e192801b0a62102c24c8021266614a429b91e50bc61d441928f190a7200941de83c10c66215c1be82e30c8605cc2204857834607141de83bf24d205fc39d8123085a049c2034751a3ca0ca4a0d4643877a0f0c81b923d185a2484274890e89330c9405b92150e0a0e1c00d853122b60a5c205c31d04010b3e0798021002a102c04e80b925c612641928751059e190c29c801b0a5214c439c85e123ce0e241d8870d0dd6066c14b8201063e18c2321c901057e26e2167c2cf0c851d463a8826f10ad190e0db88c30c8623a415f8962918746fc408880d11ee0afc4d448758592312224cc021002a102c05c849925c60c6c45d88bf10ea33ac37288d891670afc459487586522352205c3250816126645982bf1199102e24c94010b860c94205890110ea4b8c47488fb06d21a3c91988f690eb14a429b85e288171264a0085290a6e178c971840a90af0f041e18a7509ae068c38686ec8817)) (q (ReplayFast.packedGroup 6 0x43f476790ff180a3cea012c3b7115618f440988490e5a1ffc24d86630ad2203c403849d031e133c34884cd0b5a1fec1d98493092200e42a283c70f92207407b886e803700944d8801b1156186c39180250662142429c85290c5603fc1df83c10786257c3b18857252a267c27486bb0816215445b844304fa10d4893401b804a03fc1e083c3003613a443f401b803622ac30d8723004a03fc1db83c10786257c42b9295133e1a3435f885b10922aea00dc0250d5e006c4a3875b004a0f0c1e080ff12be4a544cf88ab10ae1d8c39183310a120edc1d480f3125e17ac41288010a25006e1df83c3191e22ac30d80250a7214a431580ff003600841e0895f13264a54084899f27fe113427f8e1d1c7a03241b780f28817446c21a911c804b0edc455840b09de05d440d87c510262124a0d80ff0a7200941e083c3117e0b3c24c82e109be24ec94a8943267e0bdc45d44df8c7e2aea24cc3b71156102c277817510361f1445f831d059d102ea0d80ff11560edc1e083c312d24a544d284e302ea204c424840a866322ac198861b131d0cc607f88ab076e0f041e1898f12ae261c39192950a0613bc0ba89831026203c40888170d1a1ffc424880710761aec19888a70c7a0de6226849d031e494a198c723076e0e7431f8663104a17cc4c5427d877a0f041e190f1223e11dc89241758e5a144207fc37904fa03fc19788ab066223249e282cf063a05d2198c4df1e32126426f8f1911560de4391868f0a7214a407f862b065e0edc01280210a6e186c27793c50c8603cc172824521724224198864889bf13e47c284de89330de445586430931137e321837911560edc26f899310ae267c4a381390ffa4a42321c3bf0786323c45988ab06f21c8c34785390a5203fc315839b0782186c321899310ae267c948844d0f76448488c88250886261a321c3bf0786323c26fc4df06f21a3c4558365276a06fc44d44df86f222ac1b291cd0d1e4ed40df889e86f303fc13e88d91ef203fc4d880ff134a22ac8e6837884fb03fc45583b704fa137c4d8872d03761dca26fc4f1136109f60a7827d0a7214a407f862b0d1e22ac39183690c361afc42d8849029e0cbc1de83c30c8648d41c983a901e60edc26f83bd078604b419286670cd24c749e8925f0c7e160c7f0888a8c87053c20940ff9d4603fa2c2c3bd0782178479440ff915603fc4d489a3239a3e144cc40ff8c8603fc4cf83b70b0a231c0dd84f10ee7397c349c811237e3c722c2c8870582227a07fc39b0d2603fc2c288a30f3e220a2c2c5050c861eb44558857104a20041db8513827212b67c289928273113443040ff8c8603fc3498505073622ac8e684e3112e18fc09c8821101e235209cc5e7113103fe09c8693073606fc28988ab0a0a1d3c1db940d1036203c0df83bf0786161447088210c6e12b407f8773017e229a470c5e7114d16161db940d101e18fc41085e70bd2161449548ab936a238449b82ad115523864da80f3058222aa46ec1c116d923361be84c4917f0dbc3e348b787820f0c410934f0d1a21fa42bc3bf078618f431f88569167141c2828990915f02fc4c348a7877e0f0c4a08c8f1301225e1df83c31219102e39683b7077e0f0c3338d1b0c7e102a445c3bf078623bc64788e4910f4794167488385820b3a43ac46f21f51d362348fa0876f0edc3a6476387320e7c079892e8e9b1d3425889a8876f1d8c43a83b690ff267c94a895e90eb1d8c2c288a28f5b179c4c3476389621d36257874d0ec6264a3a7c2c1055a1d3a3b1c4b70ec6266a3c9d0d508d6432a3b1c329059e2664160889a8eb70dbc167474f81e624b23a6c3bf078637a23a5c1a70e3d1ad66888f3c898b04fc1a744558a0e141422a40a785ea0bcc7e3408786520b3a00ac08706b214e429485370a620f0400a80a7071a0e2c27d8911121e0b3c27191b8814f14e429486330676048c26f40158a720094294801501fa029c31984de814f005401280fd09be3a8c043833b0a7214a401083bd07821b7436f863108824c141c183230652312c19d801b0a62020420182010b0e23a447b93db11e6144c4774087810e029c26286b50786434c1de90c3004a005407e84791f291ad61e190d3077a430c29c85290c6613f423890d6898b0cec86d82f902463e52053c0a7010e0bcc17a8539004a14a420991911f8e18c419182e08827009400a80fc845b0cec1e1822c814f021c19d83c10826029c17981231f61104e19d83c305e608b60918fb6814f021c05382f505e60cec29c852909fa18cc0918fc6814f0ef41e08f19014e131448780b7088217844cf84ef1349029e19d82f302463f02043c0210a6e0f041e1902b206a021c7f5822d2016029c120824301e64a541b7836d121e248445b84c509fa40ea053c22d0e9a402c1e19035078240ac1de90170d6a3c34053875b0ec61f4c3e883c70a3a1d1c3a5903a814f0f0481580850676029c20946b5810e3fac116874d20160f0481583bd202e14e42948273207e152c2d483c7084a1f3435486b5232a41042e7862d0cfe4e923a6c3bd202e0cec01c841382463d92116c025077a00541e1922b1aa603f40bb903a810f0f0481580870b5e104c3c9822d05060cec1428fdd0102497a209c3c1205616bc04383c3206a0ef480b80250f9e1d3420984c520761d2c1e380351aa64d94786474b8a96) (q (ReplayFast.packedGroup 6 0xddc09cc0f501e20b440f181e10272236a168c35d01e224f415188e283c707447eb81d5209e0d7407a841302720bbc176905d1ede0cb433f81e2827307540e9834f027e04e447588f111621ca40dc82d088274cdc078435d83aa07440e98351069e1c2c3a940f5864a03d41ae81d1065208ac750435d81e221f415688f881eb14ec2958329063a08ac316835d11fe23f430e80f50246104a1aec52b0a7618b40ea835d024626eca0289b686bb03c40ea81d10246388c872861d16aa0d744a6435fa5c203c21aec1e11fad03d60ea81d306ca0ddc47388cd116103c607a81d503a60744078829103464d2c386835712ba1c4c829894511420d7c4b9835d134e0afc21688f507120c9c4d786e513550d7e07a88a10582269a1aec1d103a64d2c1488705259903d607a835d06be31bc47543618216508a1afc0f501e20d8447c835f0886111c1588916888f03c40e881d3052212b490a819b11960ec41c4876b136d0d861b0835e888707440e98db086c303c407a81d103a60ae415f934b052202a4382819b25c648541d8844711cd0d7e1ae80f510fa224c1af8881056622921afc0f103a2074c971934b05222234382819b076248541c488790ed622b21aec0f50752040e6d282bb057a229207ac35f02060b040ea80f126961c340e981d10522068c1ab835f0752040c44680f506ba126c44040f5838203d445684cd10f20d8426780b717f10d862e1843508424c7c26e889c81eb074c15b8881099203d21afc0f103a24d2c389835f064a224c0df80810656088c4bd858307d6095c975896c86bf074420083ff0445040e4528103064a25da081c0f1095a0cbc9a589890752040c1b0835f088626dc9c388ca899f0adc44044cd89e63ba2264c38d10f213162788ee889370d64205849a888f0e24458876b11fd040e05f81bf03a2074c9a582910e26179438681a30352414c4a4873507321f1c774928f0f86138425787ef0892111c1e78409095613744cb89a10c8a040c26444ad83aa07440e9934b05221c349c28960893b12dc7a8449b912622341af887889330d844834443922e25dc1ae8960885b0ae4054442583a61094126cf07049a3fa2212c24904ba3c6a168c1d304f209dc2e1809d05a10f06870900d05de424a078c0f1124e0f04498440b816e4ea21e1c1d503a60e0426243c18582221217ec1d301eb178413c40f181e20c7449140f186520c9449883c1124a24d437289390592237c07a80f103aa162411582fd212a075c1c4890281e303c407ac3c1124a0d8c1b280f5127103c607883c3127103c607880f5a3ca22e2078c0f1078624e419483c1124a07540e8831d064a248c46f82c901ea075c481838916aa08ac0f1c123279903d60ea81d11eb23f54091820d1d0903c61948935078624e431086170782249443881d503a2074c07780f105f203d41788ff51fce3f541c4831d064a240c49181e311bd0f060ea81d3119a22e429d852b0782492449c83770786102c319841383aa2c94809440b92720f0c45c83770a7614ac0e8812306520c9431688df20ba404c1048ecc87871874194893487830dec481837f127207540e988cd117214ec011852b002618cc07e80f70c4a31d209cc14b02710efe36286ef0d850ef616a8356876f1cb49d743b393ce277c25a89e2843f15d410f9226867719c433c871e860f1c4c3828686859f417c435830708590abe2fd8ebf0bfe3b82155c48308da43ea13fc47f08fa11a4880427d89d613d42788bee845b06ec0dc81b7145904e60ea81d30d4a0d5a080c84b055501567528e8105de3a5a012cf7318aa083c9ee401b84de4bba00ac05500360edc1d48025098202041578014804b006c1db802481ff191409c40f3886e05ea043c4f11e390156043801a804b130419d40218e4e145200dc01b1d4603fc45583b7004214dc1df83c10786009427e858501e621cc4af895b111e0404121872d09c606fc7c2911f222e420c43389590b5e204c407863d0ffe201c24e818f099e1a4402a40f3804a006c27e85850a7214a401085370a624b2412080f3045a228c15a8910845b006c01284fd045a006c09f8385076e14e429481c302fe18c40938f48845b006c01284fd0b0a008429b92c9048203cc751875109c60ad4487402580363a8c012822d09c613c4463422d919213ac4cf402580363a8c45583b7004a08b43b18857114623244cf88af095a04d40db850504fa251c09c810304fd09f6451831d059e0c8415d88f6845b0edc39688671cbe06fc43d4025845a0094455844d0c4622ac00d8ea3133e204c4248d1a845b3e1444d874f1331040600d8ea301fe256c2268f8512b1015631188490ff622ac1db83b300a90096455802510263e144628623020100964078807102621243fd87ff00363a8c45583b7076618f424d802510ee23244cf88690b8a16b43778691045a01563318493092215a42a2803900a908b631188aa804b22ac00d8ea3004a231c311881302031fec1db928a804b22ac39683b710261ffc31e849d031e203c40384cd099e16b4348802504fa123c455861f076e204c3ff863d093a040424d8849107215a4116801b0d520ecc1e1840108263ee473a8435086e00bc8a292ed1f7a3bdc3e48425103a027c4374331805e363a13ec8ab076e1ffc31e849b07860ef41db90f921f60ffc2008435086e) (ReplayFast.packedGroup 6 0x1d7454e84b106ea11340b983ff173a31a23a9d36106ea05cc07787530eba1d8e0028c6308d2049c634475da6c20dd40b9844d09c21d74234847307fe31a471886dd1c5a09ac914475da6c20dd40b9844d18c60ffc705847f1c3a1b743bb8e188ea74d841ba817301de1d741ba817309d218949b080ef0ec61e7c077812718d21dcc718444d889a1d94274875306ea13840cf81a702fa02dc4fb8b4f07161eb659882c1169511363a9837501de05cc9b087ad071a113463180050a1a2cfc3dd8b4d0cfe1a1470e847f1c151eee25987b68f5b4d841ba817301de1d9427487530ebb1d7463180050f5a1ede0938e0a8f5b14345f384b308fe2fd433f8e1c8ecb1d4c1ba84e1033e069c2858b45016e3ce41c6817d0a162fbc312936101de1d8c3b2879f88d2318c70e87738cfe00123b2c50b17420c8c09392f7170a0b246b347638a1a142c5ef862f024e38c23a9c3750a1613bc27187630ea61d945a4838717851d961c6838b165d1d8e286850b17c20e3459e475389620dd41ac928e876319fc317437589c2067c0d3850b030202dc3a9837507621ae627784e316910ec60d384e1033e06040bf875306ea1ae427784e30e0e067c285836b07622f0a35cd3610ec6360a1bac1a709c2067c0c080b70d7211341ba8763886611c46bf444d8a1a142c59f844d16890dd63a986b906ea1d7235cc75309c2067c0d3817f26c2060405b8d830ec6108c21c8ce50d722d3c1348ce88ec7142c5a2837517dd1d76286850b17ce11345f7475b89de292a3a9c4e1033e069c0c0870f0e0e10e437447519c3a0bbc6b1474f99da1d2e0938c828e4b387417c8ce88dcf1b146188cc28d8b202c68343e3809a013c1f146c3896e397a35ec7e705f241e2295c09502524efa252c26f02de45fa087c4a5021e129a19ec5570cfe34f218dccdf005a0a8635e877e827314ac36288a50d8622a409c887d04560cf209cc6c50d8622a4452801f01e204e4150831b110222241c4837b115a1b94446433d83aa07442c4833d1d411b1636280f102720ab418e89488d8b1b0c00f80f102720ab414f89b3122e0e241bd89b70dca2582361c329027114ae00f80f10a7614ac09c86c5055a0a7c15289170d8623e2362c139003e03c429d852b114a0a84153888110fa1b0e1c483270c591b067e091491f4904d627681348d7b1d5c03746bb834a067456746af8a6204ba34ec5570c65018603091988d2b166c2cb85148297052c352933d08c60d4a348c61f02f90bc680982f11fe91a360df93b4826b04d49298f45108119e612f92b88ce30974066802d0eba4fb22cac5570c0a19fc31844a5894a4a7432782e086930d241c945938b2a146c2c9457b805601ba067c0cf00e115de2bb857a802b00545d64663802a34fa324c0151b19191e00a8a8a8c87005460b462b802a1a72310c0152875052600a814883fb00540fe461f802a4b2a30cc0151d59185e00a86948bf7005432345f3802a501a04dc015013517ae00a91a08b8b005430c45bf802a4c1a2d7c015253d16b600a91b68b0b00549014053802a014a29ec015234914e600a88428a6f00548ec4185802a0612298c01522d914a600a916e804f00540134515802a14f2265c4cb22c1144e00a83a723ae1b9c98244eb9e0a3c52267c28b04f64872266c25d04be3d02265c25d04be3d4a264c62509de1afa256c54b2289126e0d2874a85fb06ec17e40878376021a155c47f055512661ac8e22888f00ec6444443818e132a1dec143077910b601d8724884b462458e44138d3249c2205c5530b7d006e046801a8787005414180f124c10d9e1b486c086bb06ec8404337837e1d9217ec72722ed0b4639387da854709bc9e142858c0a38420f0c72d22c5040e24393d881eb0d6c54b401f803e03d48f28102827303c409c82a9055a25da09cd21f01e1040e0e98103260203c444082ad122d040e13c85e101e9007e07a92ad003e03c4081890b05522202081c2fd01e9007e00f81d503a603d492480f1053e223200fc24701e2007c00980b9020621e415688ca82070d9c21240f5820603d4980410381ea07540e981390546247c08181e106e20d3c09f88b48207040c195853b0a5618b414282d0854704e4081853b0a560a8c20588d706da0a14168832b0c590b4607881d103a60b42151d3a9016e0cda142c2a301e207440e98284866f0dbc19b82a303a609e407881d106ba0a161778fe9050a3f5a1aec8410f7e20ec39485c306ba1af219bc36f065603c429d852b03a2074c316833711a10d760ea81d30d121a3c1a8888d0582258209cc10302720cac07a897d01e214ec29581d103a625ec31683378c3a0b4682e828520ed0a8e07881d503a2074c8378285209d04e607a890b027203d4485897d07860ddc46041e18932242a081c0f501e2040c99b4139881622f2081c13901ea040c20588c0820703d40814139827203d40f0841305a204cc151895285a303d409c814f117a078420982d10f6e2174151895312e61a3c6248727037613cc35f82f1030e187449e832312f50a8e07881d30e5206e415193a904f2239c47a809d0b86234a168c76d01ea04e40a788bd03c2104c0e982d112e62cb497a42d18eda104c07882a327520cdc47a41398272078647f80f101ea0a8c4be413983aa074c1a7813f01ea04e40f0836f1181078e01a8c8483c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1640e482110416037c9b280fd001a099c2418de5000a31fa133cc591b3a00163b98004841706c43a5820a842307b407f800b02ee03bc3738045087a03f406f8c4f1aba0f9400241c981fe002c06b81b10e96084421781c884231d2c3a841c9879e101c0e4820b80b21b9c6bc846d1ac507260f680ff001606b40cf812f02ee0ee406f936501fa003440d80590dce07241c5846b1b79072610581c918c611ac62c420b9a62120c68941c98392306c6d4806f1a32125a0e4cd21089e1f2410487410ec506c606b81ed0dce03fc0058d6719da06c4656817701be0ee49b280fd1c5a31a4006804504d6001440d875281af035c0e481231959072606b8059024611342368cc281af100c04080590e0e1c5434380d70fb606c602c8e3105f233b206bc0590d8a07b438e81b1040a0ad44b38057052901669b4821100b2035c68b8ce881af01640f680ff00161b7c373855f0c66181c666405981ae01640f680ff00161b7c5f58c8b0dce157c3198607103a359a06bc05904d2119c1368267042200dc0e481ed01fe002c5f58c8b26d2082c2158cbf067a306c6d48da307c60eec06b80850e8601ba105c20b07ce46ac10583d7089f09ac95c43e7983631646de8c0d10a601ba02cc26908ce09b4105826703da03fc0058c8b26d20cf41f38c591b5236b422785230ab601646de8d9d181a307424b444f867a1b9c1f38d5704ce31640f680ff001609a413684670416151c22986df1a7a196c679859087cf07b407f800b191609a413684670416151c22986df17d64da437391f10abe0f9c32d86330b22181c4138d631ace1d943a08496867b08440f680ff0016322c9b4874f078a3724108426983da03fca07800a84cf07b407f800b0dbe142c0bc84fe842307b407f800b0dbe2fac3738c41067a32320f6c1ed0fde084413382f31a15099e3cf81ed025a1d2c6c1844f08de361a108c79f03da1fbc387874b19d204b42378cec83db1e7c37380ff001607b460a8c0718220bcc3038c0301be4d945ff9415000907b63f781ed0dce03fc005821104ce001462081271ace4cd463442678f3e1d2c37382f31b06361c34087b70abe11e46bf42118f3e1d2c3738ccd19d21c3c67686810f6a4c320f6c7ef0f3e07b438780ef103907b63f7826d0f3e119c10884530dce151c40e80ef0fce099c2868591104e20bc8ba878103da337c18182690a01143610883e30dce143492383210f160c6c1348d748fdf1e7c373867f0aae1fbc9868ccc8fdf20043cf85570cfe1d2c37387ef261a11ac6b1481d895e2e7a400c79f0aae19fc37387b7261a0bcc6b3812719191fbe3cf85570cfe1b9c07f800b261a10bc6ab479f81fe002c400879f1a0a365c179881d0fde38c240ec12719851e7e3cf8cd505f2324c40e81271b0d209602b881a903b1e7c07f800b090610bc6bf406f805a0134104806e8f3f200417a87fd0f3d206e10e8dd690031d2c6748e1d05ea360a3a5c44b26d24d8422646e78dce0bac17482e71a0a1d2c4008cec901708749214801a6d21d4667480ff001611ac2178cda8e1f03fc0059369188200146748127188a33b421e846b19b51b9e163870f1a721c3c17680ef058e03fc00586e719164da46e8846f19d11d3e23c8e0a8e1f0b1c07f800b0e1e1d3c620940f0dcd1d3e07f800b17d61d44682874f26c211b467447fd81fe10bc005475185de03fc0058beb024e38c416393610ea203fc0058beb01fe002c3f7c46b085e370a387c44f0e1e3352227cc9301fe002c0938d870fce19fc66a93630246365460a854d04be00b410991590fb61dfc10e8757089e343a3f3cc93024e361c07f800b26c2360c0028c53087a11ac6bf47db8a1a1eee9238b0116191ede07f800b23e218c43038d508f6b157c68b479f88ee336a3bbd1ad04011dce286857307bd1dc612f82130db51c3e3878d9705ce35e23b2cc9d05da35723b1cc271816308424bc49723611d4e6d68d1f184e082495c47258b6a1b743b8470f85de0bd46a8444d8a161434373935d0e4a329a1c5c50d0a1635d49ae8e1886eb274c4e584e513990ad6107826c83c3166428a41a78aae4b5c29785a081ff069c1fa81a701fe11a423a800507e610cc63441a781fe11c423484751932049c6d640ff81fe4da40d38da9091611f43db8ca6834f03fc9b481a707ea10cc0028c62834f03fc9b483f3143903fe383870f09c203fc0d386e281ff03fc285827d03c2138c2748aaa83c3142c13e8aa509de2a820d3c2b5034e4d840f0848d0ec50786661848b03c10ad6239847103c310c46e141a79c3a12242188da881ff03fc3a984751a5a1d4c0d38bfa81ff1d4c226850d0a16120407f84ef09d22f6c52281d7160a0c945de8c8106562fb207fc753090211341ba81e1056a03fc5e481d7064a2c3a07fc3590a1a142c1c2838b17262ef45db82ed03ae46d457987b50ffe03fc1908b7a856b120423a850d056a294451e838503ae287c4f18e470642284a0f0c75309020dd41ac850b09c60784525838b251e28aa0f0c44d056a138c3a98475091a1134286850b03ae1d945da8af103c20cac5e0476586ea142c1c5832516111d4e3a9850d0a1620d465393fb19861d8e3b18bae834f13840d3819f0ea605f43b1848d091610cc6e147639882330c24483f919311d7603b80268ea70dd40b9875326c203bc3b147538ea6) (ReplayFast.packedGroup 6 0x56192801484db067c1ab82b50cb1098e312862314ae0ae45fb40158872088c0f881ef03e60cac03082470316098c123806103160a0c07883a7080e00540d1819b03520a240978453071e0e5ca0586d7108100560308247086a0a0c07883a70dda16d4210801504da1b3436b819f053e47dc26e82cf07ce128c22f429f850603c41d381190242114c07f8345071d09b6707839107be04fc4214263886a0a0c07881270256011c13181a305120f0c0be838f072e0b6c2eb85dd0a29098e1d386ed0a1609861a280951941096e1a280fe849b0a0c07883a70dae175c2ee83e70a29092e36686d7033d092610c88228417024406441c9838605ea065d14921ae122c7ca406f8afa1da2036c1a3033605fa030c0610866032c10581c900c201bc40082830492098c74390051fae0834017854b10321f243379175201e0fac0364249a03a3a4c7f1824b07fe0922125d01d005e350c824866f1031082e21c806081970184219806100de20041d38247087210dc065824b04c63fc480e90450512033c2458f6a819f023410587908197018421b842308720724037880105063a1c8089005201240342a5802f0e761f243e887cb0f9a1f4c3ac879b0e8a4654065900f07d6401c02784ad05624dda065c5a9199e334c10c85f70b1e37842e585670aca1ac435688210dfe1ef43f680cf07560b14065844917ae139420641c98392098c030806f07ee100421c901d049340fc21b847d20890726037840120160fdc8028061086e0922036cdf7200d0186037806104c2493403684351e1e10c478483ff08fa3c32036c01f100201bc926824d00c20984788806d1caa098440d82610506072414f8f00839316d4144828b0a8a0864130824725da1f2c3a281c91e16013c6f082b9271107261f4857f1e1a00542418f14802b0e9c00a406d80de018413083f71e121004786924d086a11f478740158ab600543f385e280c3096c03780611fae2004783828308060fac7439007009a0334106806d1ae237da030c06f049a2004145924d074e091c12d857500c208740e4425b80de3c1c926825b04da3a1c8078545019a08644f0425b80de493412d826d8862401212dc06f249a10048058435049311f4806406f84da097c12d82490b1641d412e8f3710020a0c123851320b6081c21990c907e23b2c1f590cd1bee1e243ab806e87e30fc428b90cc8a2702341d3801f05120a2c2898ecb265a10cc86483eb219a013c0468d210fa2212c3ac820b0af63e6a289c03d00ae144c982426d8b16097c12d826d20b62004871825d1e6e0a0c21990c90d8a3b2c14fc29f057217f2289c1c30a2509b612f825b0b16091c12e8f37049241d421990c910020a241d3808d086e437c425820b09163e6a105c08d041605ac02f826c909702e43c880111f3638941768dcb212d1b1612f825b0b161b12421c1c31051210606f8750906b08541098ec88fdf17ec0d947e78da20f920e4c1c9247d162e21c825d04b6162c20183f507d6396c6358f2d1e5e084c6c98d208b17097412d87ef04b6097479a821510020a0c69087c922ea162c78b8cf91bee210472d458b9a4200ec12d825d1e6a08542c58e5b106a364c797458b9a421f2c3a282150a8e097412d840107da086c3f38f2f1bc2162c15c84b713c521061f68f2e906b096c12e84351e660fa423e87e6905b0f9428a48238a8a386a126c24d04960984781481d8252046c226481b88623c222b5c129023603fa14fc04d0ad608640178545053d200617d832505351e0e1909370853f1e0c2c7829f105914ae048852a8ffb348486445eba38617aa3f7c4311e591f9e79f8aae8fb7187c07f47b781be009a3dac53505bd136e0a484da8f5f1b3419e479f8c56135a3b9c14d01fd093e12f824f1fd91d960198d4c8ec716a43d7475385f2436a3a8c2b505c116ee2dd841a8e9f488493e935c8e97067c37183a307251d0e6cc82f905da42ca0a3c1470286009a33cc2130cf112560148494821b0434076471f8c4a12dc27791388e3b0e9408480fe85e30b2c1788f5a8e2b08ec0a392a70dd91c3e10982151dd51c1e19f9220877f186c27a83be85330f0c14c46e780be016c07f461181d61844651458b8a8a15a49ab82b30b151b1620083f721b2432424281231f3519be10c856b1a5d19361c5816301fd182e2558073256918263958589119e461433245f38be618247df84891f41182623884731f5517ce8fe8fcc8b63025407f453985163a42030c5550a724fc2002c00500c115de00285768a570014295433b800a0cea2d6c0052839144e00285128b4300146d94591800a16c2232c00508c914de0028e3c8a1b00146b6450b800a352211ec00504791406002944281cb00140724467800a505a229c0050be51136002882287cf001430443e5800a50421f1c005229d0ee6002864c8717001496e4371800a45ca19ec00524d50ad6002860a852b001498c426d800a16b2029c00500a509a600292be84cf00148f44211800a478a105c005233907b60029222839300148ea41b3800a14da0d8c0050cdd06b6002917c81b7001406d419f800a1c7a07fc0050365035e1b88ee880b3149c2d0400b8a5e18c2002c005024e002c02c800505f20ffc62040598ffa01643a59236801701642268d0508f6320a002c1ed01fe002c0d6819f01ae04bc0bb80ef0362)) (q (ReplayFast.packedGroup 6 0xf62b88658802b091c0308015007a010c42c83290bb9010e19286a5074e005401e85550272160c0308359048e0874195818b166a0a4c2b382970b3229dc39285b304760cfc36b86e1049a12b415b9087033e18dc33288470f42010c0b780ef024e0c0412e84b71e9905be12686e107e2194a021c43f1b02194a01ec24700c200540218859065214cc01e908b053e062c0e3829b074e132c07f8091047e090a01ec015008621641948533048e27ec0c5829b0b0601848eb8d81007a12bc1fc82290e5a188c334884d102e397c7ed817923ca0df48468e1502dd00f68eb8d81038e0c74265812f007a087c1518292899706a42ea8296853f02549744229848e0a7a021c0150b3e091c0c586a5074e005403082290b3a0c942568043099508a612380610d4a062c00a821d052e06a40cd80c51b020ffc1144787868a0c62352c247064a2eca34fc4f91c5d177658b86d702220e842ee466f812a090a2eec5dd162d19ae109820d1fbd18b696f845b1a5117ee351869f0d2917763d7923e8b930cf48dd45658e5619aa2a9c72d0e462fca296c54f0aa64a6c826451786ae1a7c337424f879a3f320b7c24f02dd06ce70081b28a1b15cca10425b8e2e06ac255423d84b608f21fdc5fb0d0d0d1e352900086671644353431f8e161702189c00507bd0bee1f3921684c704ac093817c802b005414d832504c50ace00e80c884cb0f9431885230cb1098e00a82fa82bf07b41f1406ba72a0b8200dc6cf0ac90056123879b00d6057c1598247002a479400d8ce721160c4c131406b848e1e6c0af801b05661e6c00a806b0dda0314149824700c2422c18f85170652099418e922684cb091c4fd89190a4614bc833862d04ca0fec1274265848e4214923871f04c901ae00d80150f36091c18e806a863f0184123908b1b0205ba189c73900360e9c03082470d9a0c7c0c58293062a067a159c79b063a0aca15cc345033d0ace1238061002a006c3cd832903161bb4149805b0402148c29780c50352071c131908b1b0204bc0b7863101ee3f6c0bc83f3049d098e030824700d61ce436681d7874e0a4c376805b0f0d01ae9fa8c952831006e00d879b065201ac00a806103ae0df48f282631232091c4fd806102f2385466e84010e3e0a7e15c8265856641ea0ebc24700361e6c194818b19ce00540358fdb0246075a11fc37f04c5006e3cd831d0f3601ac194801b053e091c3cd806b0652005400d8fdb13f608fc9928f4b2302086400a84b7057108fe09381d781ee099200dc24700c202346c0879b0652062c1d3801b06fa3854296853501e2196428640f1897a50fa00dc24700c200543cd808d1b020ca40c589fb0036071c1d3917f001a075c078873906fe067c3c38e15052e14b429a81a90cb212f409740f1848e3f6c078891883af091c3cd8329031600541d380611d4201bc28640f18af60ae419985c9273a2b6a035c06100d61b3436b82470b6a00542ee879b06fe328400b80c502be0a0c07883a7033e0a5c1a2857d040101ae3cd824700c2098400a83a727ea29dc03581c703ae0df4650823f018a0c4c07f41d7802a2464123879b065227ec30e81c714ee156c03082610b860e9c1ca8fdb068e0c7419981d72096083c1d783711fc90cce30e806106b20ae42bd84f3096e0cca3cdc247002a04423c4c71d02120a2418c478783da080215cc9e305722c2a2bdc1bb036e278a087d1b3021d097e12f9019091a407a12fc48b091e411a127c24f091a122c88a825f203d093e127857b22811da624585f28eb717cc247923c8ca7308c81b85f305da3e1a2d9c5b30d3e145219cc3390ca614523acc63f1c851d0e85082ed1f511cee6cc874322ca410237fc48f1e991b160df868d0dea4842358c4e917791ab6271875a8d170b6c1ab866f8d461452331c2db06ae1a9422f462b838e0e2a2fec3a70aee471a038c0cd00e1172e31592088acb1b640cf451782f2339a266c3e70cb11296247848d22050f3624284870902443a1a2c6550ca2145200ac32500290a7e8f282638c5e098c265416f9efa4dfa067c737050603c433985010cc500560408014808718bc36a83e50c6100561958247166a088c00a804321160a2499281f100c20a7c06781c302de0d147a589d70cbe47c42654345848e2cd4845828301e20e9c08e850b0a6e025430f862304860f3496984ca82df099414180f1074e011c266861f090a142c7a540cfa1160e9c0308247071e0d142858f4b096e0ada021c32b019e088c0f881ef03e6077c123818b166a475c0b7806102e6091c0c591d7166a0a0c0788359094a010c28b86ae894b12941238b3500c20d6428bc4af210e0adc256928f0aca18fc345416f848e02e43c88043048e01841c784370846421c15b927d02de12969a0920082df01841ac84af251e15943118a8f1c65033e195824700c205bc0cd8197044600541d3818b166a1bb400d84a5019e010c1c7850b067e172a15bd373056e145a2e5c06102de065c21b842309ba172c15b82b90f0e12dc51645cba6e612dc551851304be44da266c4cd26f5163e68a910684cb3bf477782651ed5162e339867b033d15ee247848d2219159e11f8292802b020400a4565941e0ae45be4517857228b2289d0171eca122c81d401588620052256c2470c462cd21f8c1a9034609341e582c581da0f0a158c0cd1e19) (ReplayFast.packedGroup 6 0x412a47cc3c30dd923de9b8840691eb476c20348f3a3f21c5c19c42d98a7a0a440d482d907851e561bb88f281eb1e5454680f491e70d9452f409b808e026a2a9c5530e4e1cc45fb48e391c64ae4460409b813604ba478d3ef065923be915903a863740d423b9040804b009418d45b185e60bd47d5431b9ee616c49e8889d009a0c6a41eca1313c620f4527488986a222241e0435191de0d42460d005211e0bbc8654861a0264ae4865460d87ce486a13fc60d04fe218424488c090c309fc43091089113235c23e847f1112407a477c8ef08fa11fc86548efa1b612248614339821612a43818338869f397499d834e8c1b3cc4155910f08d644c21a8d0d721c2120c862434f86a20d3c306813691d7050426c46b18d622f22274caab09d22a8237ec5890df923a623e847f203e3b64104906486731c2c389833891cf060409e85ae91cb18d41708105025d22a645486488f5f410495c910887831ebc1e0409781d2025a471c2e705ea238695c90a285d73a541758e8491bf178431748db95560d9454348d9a3660bc23d7c7af208e0b9c85c48d591aa235e46b82eb1d05235e85982e72081235686d909105de402a469c70b0e261c5c19c48c188e643e22bbc5770a29229e46085ce8b6344cc92a8fbb08ee3e9a27ac4f514cd09a606691bc847309a411c88a680cb14c40324091812216c2453c269114d23460089024847b489411e40ad816602b42984791889a1e42466cad50fce2b72079c0f302fd1bfe37f8ef891973b440668f3c9193278c4df89e905fa276a463c9dd251e278a462c9dd13c636e44f448c1a32e0f1a3cdc9dd1dd2278a286c50d0a2a18843cd48bd87ce117a459c8b3147a12cc52748bba1b6430c23b90d2847308e428a48b9886609ea45bc7c10f564d1a45ac0b5008d029694e80a4916712dc2588a40916334748ac469d8d3a06c210fc10b0672087c389944127c922be022838a915b12c457f8a3513bd22ae085929d28420802454c3e70959229e95b8514914b15d45cb40a5814a12aa039d16b014a01ca451c4ed14891a7630186c90d39228617091b31a9d21d638992fe80c309f427780608e9b0bb484746c1a2921b04240874c8d83452443a86c0849f093c1e645e38a6a178a44fcefb05da3c9a44ed3cf278d226e23684871ec5226679082ef1e85225e88a82ef2141224e7a98b1b1e25223e4459018911b40d47b2847b2081222e88782ef2139221e44382f511130b9c8514887a03e0bac7fb48839106407a442c46d1e75220e80b846d20291266241846d21810bc624c82f08f0b208c80747699eb61214802468ba1960be47c84645834219120b4c17102d203fa2f9c1430d15039e95c878481c7038c07345dd8bba17cc246876891032a243ca8377045d21ce13d8873050121fe1c4828090fb17dc883487b8d9618ca3b9c3a1075a0dec3b948418dba0ed22ddc5e104f60a041c19382874b2d1c1d288408633470c1f2423f847e1cea16cc2d906310ee62dd85b7077121e633d83e490ef085495c487384620e4a438d13b05de42ba2ded37905c516e62de85b90b15087e93d821e90d700ec435486f9c0e08541039058874b2d1c852848b227d096e12d833885730e9415c42e586964e8c172486da20a3f0c247913a90970afc425418b806a062a435c033006e3bd2434c70b0e021a1a02cc52f00b12186238912c866b0cd4575484b857a28b22f1c5270bc5210e425884290b70ab4563485990b20a9c15f8a0c90b329541528b7090af29a45898b0b05fa2b9a429ca6b161a2c543dc8ae89097212c15382bf1415212e5b782a514a5210e69a8b109083444c246910a86cf13d41b3483994c20bf456f482390460bcc1738f8a904742541768f9885d33fdc7ae82e92009206e81790a705da3eca322c19902f518263228608901313d494644c98e4e13220fec01f03f9114e0e18452894b121c2524647a696191a321c5250c85185e30c86168c1f005468645bf827216fa29ec1390a79126e307849a8aa71cac2a94715837648b2223c0c50e29110e00a844684c3041c221407f84e2098203cc07f00f20f6e09c802683db077c0f641eb87b601ca0e5c1cb03d51bf639586fc860b0ddc18248019b3e4a723f8c26b12251fb61b1880889a703a426947e786ca4b923e8c1c313ad02a600a80a8849f11f412743cd8fa20f3469147d1a20644242468fa28f973dc417690508f7b3dd4832424f8906093a3d7c2f505d63ff23d2c8351d0e086480747a190da3b8a122c27b26f209123b4c4750ed244023cdc3e70951039e07380fe8f1f3534961919e8eb7042c9758717043d1c9656c8b0f161a1b9457246e9a3223e5480582ed21211b0e3d287f081eb03d45cc46a58a5212a2256c4ad23f119ae04a82448ca718f441c445b8046116a2eed23d0eb6495c2f944cb951a4fa219cc339033d0bf61b482fc895b1c2c19c449b86860b7a233c66b1d3e081c747445d8432085474641a5828206921fcc63f0f56212418482eb0ccd0fc6396862316761b0a199c3e525ad0ade38686e8834b069424d813f06650a8e247847b21810a7e14f8b4d09662cfa14fc4b709622d0a14dd33d08c60d1a0f6c0a103d909762748b448293052426c423f88c60b3a11dc78f03c908a627884ef14d9087e23394210a29062e01c8eee82df11748c1406189c62a92021c52324d9))) (q (q (ReplayFast.packedGroup 6 0x10ac0bb809a84db0c8401285e1040a08740af82710bb606a41c983a30bb61cf409c82710aaa0b441a0849b23660cf419c85f104d90b462c18247068e13fc5b48b2b16f20fc438f818113a5020e09c83ef0a1a020a0d4c1390aaa0a4c148856f034606a4063928908a60e4c28b9323047310d413f415f804a167c2f0862f04ee16d411c82d1038610d40af42d1847200940e1843507d60984400423986420b442f08025086a09dc2da801f0b321cf42aa858307d617ac3ad82fd0472020c8fb42fd9b12007416e8b691656281446a83c10a1e095a168c5e104ee08c407a843506a10ac677284771dbd09d65bc81e680cb0194013413d874a1cea041c3ef074a09fc0f3860c804b0094192831d027a0eb41d783890742020c750916b080e049c8468e610682126c1b84083804a0c9418e8329027a0e2409c8387075e0dec13882750742091c2e187250aa60ac420382d10bbe176c21a80831f5e0bf41f3864920ce2c0217ec4ad0f75020e192832905064234a01822901050b460c088c8856312bc26588c88303232c95c82b11d1904f621c802524ce1c140e38325063a0b4417e813d095e0efa09ec40722d610d48ad8181052e04f46c443bf804a0b4417e85e1211a499c3908325063a0ca42e183bf09960afc57b81bf09be14443f38baa8a2321e45fb44df8a32204c42486fd0c46199c31f8b8d0fce2dda265c72509962c543f38ae889971c940df851910262124a0186670c7e23321dfc83d0f260efc52b87e714450efe1df84ef0a22204c37e884909be28521dfca1914aa28943118589059244ec30484bd14850bf621a92bc85a30094192831d0652178416882fd095e101c8b58ea10e4a4b8c6df42fd864a0c7419485e10b860bf435883bf057e2fc21dfc329063a0c9426586b1057e2e1c553863f06ee2aec423883b077d1ac6585872525c63312265cb0f057e2fca17eca4f09964b8c35842d1804a0c9418e83290b860bf4257840722d6218475084b705a229aa430c5e11d4212dc58a42fda4ce1c8419283290bc2170c43081bf111e0bf445482d1155922a67af8e430c7e2a0217ec1bf055a0afc4548a6b15a20bf49718ae891533d7c721863f14b9223e0df8519102621242f0887917ee2e3431f938a90f306fc28c881310920afc58a8add0c7e500c333486190c221e40dd89d1137e27144e786e5054e271c97189c290f314641688879139d0b4631282d090f3274437e89be90c327a452b89d314aa1bf472f485b87860a422e2c28b0b89215e46d8363175120f64ed89e90fce278a356c2bf0d5920e610c82151d1d200600f88e70fa11e7e42d8ada8f27293c358ca5114261b9450f46ad94fa0a94534466b8e5a199a2f4c2bf054a2daa265ca07149a17a441e449989321e4a159d20507160acc07e43a5965612cc502434da38e0a5a1a5cbf7179e0b0452b415f8302483c335415b805e00e47324025804a04040af815b0af2088a012c42102b6057c14585ef0bc209cc0e982470bbe10d4324802509823a8411185ef060e18143cf9315069622b44f18af305822c2a1a5c8ef2572232c88186ad13c500960af815b086a0a2c11887130bc2088c123862f069623c4910812700490d2e11188f1244209fa0afc15f02020d2c21a815b0462057c2f0827304e2091c1a68ea1052e456c26584c10c5e500c430434d869610d40ad8231074e12bc0af85e104e609c42e18289024e130428581830e7a18bc72683a48697057c080815b04620e9c0af85e104e609c41a58ea1052e068c0cd84350302132c1a8862f10f235121a5c15b080e057c13881d3238a15fc21a8649044e1814444415f82b6088c2f086b1100213040ef80a104e21cf4317812702560c84178878306960d340af48018d62056c11181df01421784138823103de130439e862f0b5a049c17846b18656056c1118407235a178439e857f03be02842da81d30bbe22a41ef40ab815602c43584783861e4e5a358c1c30b5e1aba0adc43902b50c6618c863088171e0c111434586b6297a0fcc34511e1056e0fc815b0d02237a1d2c3a50816231442b82c1045e20e4579440b842a08649de41f982b61ac40fc9147086a0fa411185dd0c22395c6118fef0816013c9d541f984ee1ac4023835902b612bc123810107d2177c21a85dd074a200430881f92365200672b8c231fde15a410c8c2b118e4ae431180cd1e291e6e260832c8d63049c0ad453d83de088a162c291034606a41624457801a480216cc1a3033605ea0fcc8ed05b1056e0ad85e104ee07e4190822311ee4a240f886ed08ae50fc5c044578e1a1c4c8fb839306ae46cc8fc8b8083f309dc0ad85e103f214f419641f9a51247dc191871d03860e4c0fc8291020107e6196830f06ae1c3437688f482b707e4190822311ee07e411181df0142178409c832b0642046414181f303e2114c09c82770bbe19242ed862f06b2091c90084350672115c8d9815b01061894447862309062f3c8dc8bf482b709f403086b1139a0b04553408382b642247a78083221d07e60fc83230a7b0404203916b0bbe0a4c29e82910e0a1c3498a85fc83f3040413b832d0bc21cf41ac8139086a177c2ed840703f20a4c14888010e1a17f20fcc5df065a176c1a2862f02320c3c0fc81f724c6192422985cb11f6387c3cd940302b523ee3178a310c461c3e3878e950432) (ReplayFast.packedGroup 6 0x3acc1778eda81c74de43da8244812b03fc071809485cb06841cb839306ae074c11b853085b741147e582ed216d09865738ac9055a276a087d1cf1d12081c74d4083a53a043a03fc07f0102020a125c8871181020e125808304c21b1c368807f01a60c9c339824c84c3020c12586c70da2156c03f80d30c621804192824d81522ecc1d3819e8497098416d808300fe0c84192824b20ce10d406980a9176609fc8d9824d1111092e16d8083086a01fc19280d3049600540548bb3053e09fc1d380e108c60bec36b88d484970b6c041843500fe0c9419080d3251202a45d9824b043a0a5a16dc083086a01fc192832101a60ffc25e8127049702a45d985dd074e088c1a781f30dae1334125408381a6178c6a2808304c30cac03f408381a6108421a82db0bc601fc102801501060c84130827f0f5e46cc127888927ee48ba130c0d305b610e421a8bb300fe04e41f4812b024e0d2c13080470d220e5a16dc32500fd02e609c802705ca02e214dc29b0ea1098e1d083a71765075e2c8857680ff034c654807e839f17f414b40c98112032203fc07f0a19069632a850080ff034c0eb807f0dba073a03fc0d303ae0ebc1d6831d034a0dfc366807e834b034c0eb8435063a06941d783ad162e108416d812306e6098c8b480150a1d098e06983590b860e5493e826285b706940698b1727ea1ddc2108439086a0d642e1813905b601dc03e8691072a49f4131824f0b0d143e55a8ac515661b9456141d781a6075c95681ce86e70dcc20341d7886a0694069831d255a178c0eb86351111075e12780a6834b10e40698111034a034c39c92ad075a0dfc366831d00ff02a455883a703ae159c03f8370834b0694286c0d30221069606980a901a610d421085e307d206943818701260612f40938a3923a617720d2c0d3086a10842f193f524ce069406985e323e60e5493e84bd024e117c2ee4263802a3f6c55f8ac5157a15ec98f41a5863a12f41318659034913d627a80cd09ff3b9475b82ef1d1913d67a68f2505de3c32274c5030a0e14245e94229845213d458744df80ee1aba265c67f24dd080e0f68202897711ac7b14219842a0864732420b8512082a13ece6d1f32085c7ad406184fa01821dfc4b709662a6a172c61f01d9093e257824e812b02541724023804617ca0b7c463077d05160a2816e827b016c09e44ad86fe330223dc1390c8511de0ea87b688cf1c8c35542658e060992230c5270c5910ae020864c83d712ec0f543f1896e0fc21e0c3a10c550efe0748662849300bc124406180c213a21ddcb3726ea2d4a1b9d16b1d410d469718842869f23642ee434b8306005459a83430c4603dc7e68f9d09e20d261a4837306da2cc21a4ca7106d62a4216dcb1905b50d0e5378a730582270219ec0a90ace2eca19cc48327ad0c4e054829317650bf63d689f685b747dc203934106250b461568a1a858b01f43ae42758e06234a12dc79515d60d8c536423f8c3628c2117c231069d07ee0df92a883f31cac2fc41af81c60b72053c1af014e461c7b241cb913640e42378f6c835f3e543a9900a83030b0453c415f845e3614589414b87c20fcc94e41439f8244e423d9128827b0a240fd412985b60e4a069c431004901460f885c4804b01442018024819707e4196405180a2052c19488de80a301440808081004901462ef80cb0e36009409c82750bc2091c14185ef0b0a048c08d8129025a01dc040807d086a10e42108691029618143038181040204f416280d301da050c138815f0d8201420c0c3230c5d052e065802504ea1c4c2c6812d086a048c0a5413d8272009c295885a80a323bc95c90f921d23cf483090ef077615b40288033010a072a065c025025a178409e88df0cf6032c19480f507ca351207ac3a70201032e13a82d1027a237c339867b004a10d409c85e104360c9c2c086490c0a0f940ce81af074606ac0f486bb030203d4065413d8bbe0b4413a84350bb604e42f0813d065208fc11c875b029508fe18e825a827b0b44012813904ea10e403b843500fa04a434880810bbe176c09e83610297093c11f413d827209d42f0873d065a1d6c15c814b04e20e4c1a185b323d604f212dc2cf1a76093c8d988d682bf2204437414b82be052c12d42d18246009214dc3a305b909de119885a84eb0fb4012418187260e8c0c0426d9f4e0bb484f425b84b622f4167425b82720e9c38881e704b60e9211cc3af0e7908ae42c8ad316260ab44f4418181fe0d240cf40c793b2276c37289e8818b4c4c5c1409b9db20bbc75840738c424baa012c43900e60ffc012407380e60ca401285e1013648c491f84350086091c83380c50e7e23a423340c58f7606044f389e90e3e278a04dc32500e700941ff807281071894311834a80e704e404d8323004a19fc04185e10aaa04042cb8073045609c414881a3018a031c94485af0726145c8d982388457040413b8231086a2224695827e80e704e42cb864906461a0c33f820100e6006421a8421045609c4452870d04fe1184941829b072508ae08083a704ee0a2c15a88888353084c95c415f91020d4204dc0830bc2009493780250106178491f8573084214cc2aa84350ae227d4918822b0e7a1d6c478874f04fd020e2f08025076200942cf813902be09c4012821d0bc21cf42ed81a904da026c3e881190aaa09d4041409b8386)) (q (ReplayFast.packedGroup 6 0x674050858303be088c12941e386c6286a0cec19d04c616c404e81e483570094140419d8c8e06741ff840316310676323870906e20e8438b8711049a067427083a3074e00949c9419d833a0dc440f81ab189a310c1778c7a8357067440f81ab03c633bc71f82ef1ad1078e1d183a104b106ae0f48035033a097400a837107460e9c1d0852d035605dc1c7839304f61aa49c181e319f64d2467041e387420e8c0bb83930d52005440f80a108861dfc3be8761232a078c3b28c09019a30cc72781250906079a0f1cd5f05de380a0d5c71107461c6c3848717074e0e843a586e319de053c1c8803304f64e0c6f8419d802a0dc40f480a107461c6c1d385b50476192467784430ef21dfc8bc8761033a38e45428df51a8106760d583a3033a0e9c1d0823d0dba35041c9814f03c519260f4847d024e079a323c1e9002a191c67a825d2571191e67a8cb50c8e392460782ed1add191e67a82f9196908ee11d81e586e2079224fc49f2759190e52f8a6514c647345334577896a4f8a151c2a3246915ce2548514820715cc081848d08ea44b2252c3cd094a093c24591388a7710bc7cb45358dde15da11fc23f02bd0996389826488c314d4230442b86e210aa042c54d010912a629d84a88b6b30f42da418b878a062a105c05b041507ee0e081fa8c6b0e1c3b942658e2e0992230c53b08c1186e10286ac85634ee415845ed86e21e42254c52f095116d634e91f0866f027419b4271808a45c20f0c59d03c108f62da82710f3208f22f1c0811b1516ee17c91128ae7040c0a144ed89da3eac7b6801525723db4109821520d913b61fa85e30b7502160428c0d0ec616a4135803309da15ca2f1c5e308663bfa2f1cfd10bc610c47e945e38bee15040668029002a1e3c20e8fb48b97013c30d45bb87ee39fa254c64f0b95119627988a28227009c002852902261192198c54b0661118e2f685e284931e7c4ec402f805e0922212ca930302272218fc31f09510dc621981e904ba02742dd8c7084bb048c2124253874e0e8408041c997ca02820bdc43f00fd04ee35c825d169d041e041846281e73854337817a815704e405540ad815a1304191832b0cf60a7409d838d06e203cc9448d8b287e041c08281c902720a4414b823317020f2c01341c9865603d6194810081e70ca419580f5027201f403b81c903861a4408d829d02760e3406980f30976094c2c587190c3f0a3413d42538c06094c27c86a686e30dc4419922686e3077c050916b038647dc20383710c062e4225dc1c3027201f403b811b02d21a420e4c0b7053904ee14e81c3098248e405b81c30272072409d82c523ed0a761958ca881cb12ec6a940ad8cfe0a74260861f1b161754194832b027202b40888101052208cc1e58530815b130430f829d287e362c58c81c3027202b48d184f901ca0b3a30fc29d027201f403b861f03860cac194811b01ea03fa14ec4c108064a22079c329065603cc1c0811081e7070c14e813f01e514de6c58107038604e40558dea853b03e407d832b0652046429b83c3053a0e0405cc0b70b6102ce05980b88c5b212c526462b8152191a310c54d0411186e00a82131fe5183600386098cbe4c9a213d003002a109c85e82150c1217dc85f843111c118268018427217a08542a380150c1a182421890be8c13186c20e90ab0b52400c21390bd042a1fc4304461ba006109c85e82150a8e0054306ced5214518262198f2a884f18247958403084e3afa304c60908063afa304d0030426005421988e0835300540d445fd8a8e17e610b85f3809e090a213d003002a084c47085f3217e03348018213002a01c43aa875f0eca109c85545f3819a400c1098015005a15349f6877f0ec2028c0048ff2849317dc2a080150492147c4534251981a1fc43bd851f04a116ae2d5860e8bdf488455b433b837e4eda0c2c19f06764b540c24099813211022f5d2d50c62061430286a48bc71a5c94b45b398a201e22d8c0d3050115ee2d8857a8413013410482428adf1534458403380664a8c2d944ab8ade1ad2253d05d1fae0bbc82744658956129c381870b09ba11922f0d21704fd148e2938523190d12ee2f084850975178680a846f1eb9177e8d9933d25f90d0e5398343064a29622edc62f0d96145a2e2c5c50e62409a2e2cb0b0e562c320c5c86b031516ee00a92b8825304a41cb42b78e0a0ada18cd3b1063116e60cf83110b5916ce0199158848700b453d424183a614c41218241078614da2d1c4fd030515be2d1856f1e851666218807e8b0f161c5a5450d862a14322c8c4fd0dd5161e9478b328b030e1c140457b8d164012035c5230a4e01aa287ca8f0a1d04a61378128835b05940d64339867e06ba18dc3390636220a2bcd2b9013515de37a866487f715841fd45738a9a4d0c606457181c24d922b7cd11110915b62af867b0b7220b219cc339110511b62368ece84731b6411c4567a21617dc88645538bc216ec22042db85b617dc85a45518d7a42fc82682ed1fa514b629685508a57074403180268a2f09940cf435d8e620d72005c5230015144634c8a388a1f38dc548450d8af2067a280c87d22090bae17582e705ea3afa266c74d200911764118c650f090e56012827a86e711743d0434f8a8e150c2a0904c86973af474982ef1dd909161228e8a864f449c81882ef21510bee75d8eea848b) (q (ReplayFast.packedGroup 6 0x142428285030d3e2f520a9cc970a12140c07b8a9880531054014815309c2468c0fa83e107e613a42af860a82a710542178029029e02546588cf1006210c420e8e3b1be609aca14867726b500a604a85090862107421784350052115424681531c7609a46f9448d8a12140c54c4455886a107464f94290fc21f5432483e1193510d621a83f7180110d621783f7185212041f98c24882b025420a8435002a0f841f68c190c9a337c66c443587c21de43e994291b421934284850308422f5c2fb8dba882b07d428485050a0610546cd83f3083a10bc5ea84e924fa4a749b78b9b16fe0b246ad4415882a10d423f87dd0f0211543318dba88ff192423f4455882a115423fc4031831115620a8664886b048c20a8db526d61f5c3f194291b421d044138569183210846fe8dba882b14242818431083a0fd41fb8bd707aa1f5c3f194291bf217dc6ff43d5a6d619246174095812a315c2188c79083a0f841fa8c5f18b631cc265942c812b0f5404a847d18d902561ea841510061f4c04a846b18c1025604a8c3f03ea18142688c5f285a10d463c441583ea025461f83d50a0e140c25c846b0cb63184a1e8d24882317fc06c845487ab319c04a8c3f07aa04945fe43d598ce0ffc63992ed0f921d0432483e918b5025620a8411012a31b423f8c5b07aa122c62b43d58a120fdc5fe8431083a0f5463c8c5f0fae1f8ca16447f87d2105604a8c6d0902319a04ac095085e315a04ac039090a319c04a841187fe31ca04ac545086a107c63c809518bd07d62468415082207d421783f318da11fc633448d886610560fa8511082a36bc23f848d1b56049c64b4543a85a368220ac51103ea176c0938654811b023c04684148a2310440fa843718ae123c61f841103ea120c0938c66899750d43f044898e0e35520eec5090a0e0772208c4cb091210441f983ff07d210046dd8d9b1b6a301460c44118912132c0fa84111c5636ec1f083f507ee37747228c3526d6150c32f8741104e32ec10b8cfc8823122428485070a22193433583f507ee3764617804f07a61f5c3f18411083a37e2335c64d0a12141c6cd8db50806306402783d30fba1e04332d3ed19b119361f083eb1b69144624481f50a2219341f083ed183211fc6d7841f0052368428482688c9b07d424485110c9a366c0fa847f085e374a326c5110cbe141c281936b286e1f62288cdab07c20fdc6e78c051849122624485108a9f19348ef44898cca07d42a79433099619ac6ff8489083e38ea335c54f286600d48ef87c90e824dac6e3841f0912374a288c665006a132c28883ff080237647228c2f23be469c324451183ea153ca1985108ccb07d42a7943307d207d4288c4830caa107c6f6445f8a22117a331c7d70fc61084a148da0882b34dc20a8da08cab120ca1c464da34e4daa2edc489091e32c20fac1f51ca2132e2848503002a034c59c4269802a09a20facd030996176c6e081f51bc6311c32441f583ea31f42ed8dc10996113c10b83eb1c9519262848507284d191e00a8cc88bb7176c2198c7c8bb7132c20e86711c09132e61d84cb0806392a265c4cb07ee3702265cd33285607d60fa84331b8107d60fa84231c0907d628485050b5210343e987c91a4102561e387df2859017e02f81f5012909de26586d504ed17262a685ca89bf49cc6c54017801a005c26f45c1838604e491c86ae8b7304e41e182330b71045e9c6827a80f704e407d811704b901d609c807b00ea09722dcc53101fd078e0f189c88b6b009c22c84da86d70db41b583428b5b163414f45a1867e14ea101c54d24fe45620f6c1ed040614542c285c0828702a43768bb28207050c08193c909d9162e176842688e7033443141b9868606e40db89f08287040c0a184ed08e63eda2b5c30f09350286050856a8227028408944bb814212ea2b6c0a11039024605080908abb02842ed41858142061229dc0a10b710c6605083188a1b028428641ad814206b228bc0a10a2d142e05088ae8673028419c41b3814206ca228c0a10ad906be05081ae83af02840eb409581420252159c0a105650cce0508332843f028410f4169814205a200dc0a100351136050858a888702843f743fd81421b9a002c0a100090f9e05085ac87cb02842d043e38142142a1d3c0a108990e8e05083e6874302841f2439181420f8a1c5c0a107150e3e0508828850b028414242b581420ad2029c0a100a506c605081b081b7028406d419f8142067a07fc0a101fd072624581c886e3188c2764145803a4b543188145083509f6007845084ef02842e486cb09950966007825884c708c413c425d8142070c3ed4259803a09da06bc4f301ad094e2ae8e7a847b120c24284ec83d33a8411e8c551baa07a409184851eed08f61fb8ea084770a549be41e99d420fdc750820f042a048c7aa81e91baa3a820fec1c303f907a62428c54835306a47c8843303d23e640d48f911de608ec1fe8e6c84773d6c10981a91f2214ec0d48f910b323e6c7ad8085083a3e4a0f4c5991f3617dc2c181e904fa3d6c2cc8f9b047a3e4c2d4823b0fe23bca11ec1a9083a3e4211dc1a908663e420f4c1a907ee3e420d4c1a91f3216647cd8cff1eb5079e2a5878d039906a60d484031cd906a60d48f5a83cb095460941c9891213b2050c0a107ea0e9c1d081c90201067631f866a8143028404082528143) (ReplayFast.packedGroup 6 0x479427e8e0103860d64102814f02fa068c9cd86ed043a07bc906833900ea3dfc1a78032811b022c1c691e5176501d68d181c3025e05f40d18074806b017403f808b0dc2468c36686d7070a0e348f2833d1766070c0be80350346050a045c07f00ba168a03fc05d01160e140bc807f244210cc2ee407f811605e41c6807f00ba00a410291e5002a2cd42198c232572097c1b8408b82f61642019c015095e161c2fb88930d7a0c9c019904c80ff0cac014405d80ba16440b693f323ca03e407d80530359017603f805d261e10ec2eb843f011601240e1931a81174c3c8f2814280bb01fc98791e5008a03e4029c3c3176501260b681ac806b0e140488289194205a43714029a61e47940884027976e2e4c5de822d0fd9007e12783cd094a07247e04005823204842154003802a1252000c001003e00140148001000a000c6e78027024e326a013c001000a05742458dd2800b009c1f48004804f000c00f83e9004e38242388094804f000c00f81f5004e32ac0208c3901c215c48a5810b0242058c09c83a70846044a013c0030322007a002c003003e10cc6d5400380061214000801f0052049400181f507da193460c846f1b4e00142ad8dbb19b2054c0138d3705e60bb42448d7c800b04940028156804f095466f400583ea000c2378da70c0a141c28187e5100a12e432d86308007007c001809f0006007c002816b004e00748a5801e804f007c0b58197008204e40ae8035004e038402e8429009100d601a83e1006a07d402e860507ba486a002c003006a007c09c80530116058c00285ae8117000c09c801f008212bc0298531006a07d42f6824702ba0f8466c805d0846055c21c8605243634940708da10fa636ec08988310a9a04dc8bd405d803e01046d381570fca1d242088a3b1aa9014e00f81f50112023c045871d071e1e2c61c8053087a02346d3811f1aa9014e28485050a0e13645e8404989b250c201ac001003e00a62198d9a8007000c014801f01c2012401a816b2295012600f813901c201040008089004e017423e84371ba500d600f8035034210aa01ac1f50c0a0e3c90d4029803e10dc0144003803e11ac23e84371c190006000803500060f5201ac001006a014c1e781f50a12141c0c681511c2632dc302921b253a000c0ee83d307a2349c0248563010208020a8d36b0007054401a801f086e108c001418d82a200d400f818d0323122c04a418d890a054600081251b6a06349b54001824a00040ab87e10faa0542000c01f084610dc01a80010007000c0c88dec80071f5c3f185090a0a000c28e840c832311f46f94001803e108c28485050a0e19241e983d10012000428d83c70f921f4c2078403183d054e3bc87d302ad00d60298035003e054c2118de682a7014c01a81251b4e007c0a984391c2d054e28485070a9650b400187d307a61f248cd4035824a00d40a98c190c9206363eb87e302af007c21c84230a8636ea0a9c035024a007c21c84231b763684a1687e10faa4dac2028db4806b00d42a2815326d500d601a87410f92348467b8caf03e9054e00f874100061f24690842319c50496219801e80a7007c2198053003e055c092847502a5057621b801e82af055c0298dab08960f3c00f843702ba10443f987d50c92100460c415d83ea141428385031aaa1e2c9b78c8f267a2f6a0abc053003e11a42198153886e36ba0a8d36b08fe36d2092c01f013f10cc64b405388d6007c2388053012b10dc710405388e211e402984110fe61f5401a405380a619243a087c925da007c21b81f51c6a35ac2ab867d2619014e04a801f024a014a04ac01f086e30a2029c437196100d620083ff07a900a6242847d1961007e28285030a122f5400f84f7006a1be42848191031a1bcc28181530919007e00f8035012a14242818a99013e28da00fc0950052014c01a801f078a14242818a9916720574648815102ae32c20aec6f90a1206440c686f30a060e240a9c30517b1014e284850317ae054c51b40358a0614242828bd5003e014c20f842109d200a40fa815d03ae32c4238847d194a32ac22c849f193600d41ff8cb683af140c284850517aa13a401481f50916121423c8e0d1c42116424f8dd307fe00d471a415d803e00a465e848b1c75014e28285030a122f540a08029078a07d427d84f909b20ed4220401f803e07d40ae8605243650c402980ef00520f142848503130a2f6409b81d724fa110426e8b9b0b86156c42093030d4209a454c915d03d509a60c686f306cd075e281850928621be40c8818d0de613e41828a98826f140c28481f50c0a185437c8191031a1bcc0a08137153209a45cd401f83ea0574302921b2862014c01483c50d32104c27b81a10882156c42086d10bae007c13a851503ae12f4a10415d80a650c401483c503ea05746b984d70882180c6a2415da862014c94a84f9091a50c427b84e101de07d430a86f90a1206440c686f30a0609ac0ae876d10ba1afc5ec426ba86213e427b850310ad047e3fa841080a7014c28185090a0a2f5420f84210832261427480950df206440c686f307ba2f5c51b85af1532027c1828b3917b21a643f5815280a7140c284850517aa105c20c898509d200a41e281f5097a37a407084d525d609d42ab8407023e014a134c3692059054e1608bb0806b025401480350a9d00a620a802902a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa041bd82dd10fe09ec10081e9024a08d428a9201075e23cc25483a30c3e18d2087c18506520fac0938169008209ec112828106f621fc2c0803f008a043c04a8725096e214a087c18502d2010443f908d024e0ca4006941300220a041bd82dd0b0200fc02280ef0e7e043c241847d084e062425b818714460b2450b4187857e06fc5d58aad17ee061c5c541898f260afc57b418582d20114020801300221664140827b065a03ec08c8121024e0404118823505ba0e4c0a9873707f619d413d82350e6e0fec1f5859b04f608d439b83fb0b2e1a5430c81b30886184c30f84d301fd05a60b4817d82fa2eca0bfc58f1a2a3ea42439114806321ac78480311eb905f6010817d06562cd20bec18502fe05f20c2c18503120dbc3e381c1031b1f0c40b849c8313061400a89f1037e0084190939d164105fe010801500520d0c0b4817f030a06242c1859f07e22cd20c4c6f10041061600a82fc82ff00840f7816903be005401481b906860a7459a818902fe06120c4c0f7002a2cd417e84f1096e4f8c92891b91026063c59087ab265106161a1836d06922c8427884b727c60fe4409417f8e5e1cac599417d802a0eea0bdc54d04a105e6303801d0c6505b62af866c82d7148c921414780ee01f40a34169864a00820b3c1fb045a2a4202ec62f00b9056e0b2816d01fd00e601d815a806f00e401b939e82bb0be475241598e5e1ca45fb41578502008209fc2f305ea13b2015c0310056396a088c39d07320e6c5b9407b80f607f2036c79700d902a636a83a080430444194802080bb18942764021802a27ec0108abf096e0084088801500ba2ad40548021002a275455f81bf13f61d6409f40a98c822b1202ec0a9002a00844ea8abf281a20448df805d0d1e2b140148087068501760ab839b0152005401089d5157e503440789fb0e5601742f38ab882af008400a89fb0c7e04fe0ac8ab28043005405482bf13ee27ec2c48ab106be04440ab89fd0c3a05741a181670cd2213442288170f4e008418e89ec8043071c00a863f0dca27bc8b4837d05ee04fc1639151061601fc0c4817f09c200820b3c01501520afc4fb84b713f5057600a80a9057e27ec4fb858907e1055e00a80a9057e27ec4fb858900520fc41a140a9802a2b040888329002a055c5a880a906fa0d0c1bf8b5326a22d2a054c111065200540ab8b5102b202a40ae8b5302ce0bdc1a1926702d22ac4380916b06a6068c14b4169802a2d2c93387031ebe163425a8b4082cf0b1c00a815d16a604441948b5102b22c8c5a5926723661c0c30e93091682233c8c28d1a82bb055c320811082b30c740884157822200540ab834300520ca45a88b2716a61b9418e8b2282af0444194801513f62c9c5a584b7022200544fc81b7065227ec5a5872d0a32204c3d5884902220ca44fd8015063a2c8c1db820f268d054e33980530c4e18a42c2408d811a39941038e6682a3086412941438d921b4c0cf413781be35da031d26300c616d209ac01508e50496124884304561b94130411f899e0fba044c0890009046e7848ef505da3c82089cf65091e4102079c9d114ae04d452440cf805a4cc2023c0b1008d02ce1ba84651496139c528409f856a16f202fc1f108a5016e02d805e812b3d2c04a8f0d1d1a405c81f9021019a3c7a04ad2b91da2441c46585c921d1023e0c09354811b084c1068f5481170d6401e802721620afc15e81e2807b04441318100804f009c530836315bd009e1b68344803b009c054860701164b5c01e801d0daa1b2c029808d080e0c442d0853b0f160dfc196840b25121bb2046c053004e02041888d0906fe0442045c29d004f00f41c186df1c821b74013809904f500ce88192b92075007636e801d004e00f4093812d008d007601e80270c0e1b7c220808b0a4a00cc17085df003a106a019c03d004e1b7c220803307060cfc1bf82d5011a014c18b82991765023636f8027007a11040198383015100ce36f86d50c0e0b8c720803281171b7c013803d0882181c36a86cb03aa022c17085df003a16dc0c2408b8c0e022a01ec607007a0b7c2af808b864618c201ec6070706157c14e8630804f00a4013838311a2181c170837f0daa1b2c01e8317049900f61c1837f067e0c4a013c0290c0e0b8c4688423007a0e2416f86df1c82488404e86d50d960d646a383110a7609dc0f4808b08c6033c98485c51462190c07b8ae302b24944013408b86460c6201ec60706420b7a019c01d08360ee42928144805300a4019803d0ab6022c300832b0c61022e019803d0d8e1b4498780a9033d01fe08c845280030004233407580020652036c00110c90176000882080a71b54365819e807b022c02980330d961b5402e81c300ea014c0b38033261e1b541d086cb033e00f407f83a7070a0c84684817300da0204944822309420ff4059406d80661b54190832b0ab900f619583210236042c01e86590afa088a029c07500da03ec07c930f23ca014c002406d89fa00cc98781c323ca05fc036813f06564b54079814280eb01fc27e818300660cac03a812d0daa0c8404580f10ab9022e98780a880ff13f40e1803301f203ec19592d5001601fc15b81ad078617c203fd30f01f203ec08c803306564b5403f91e511f22eca03fc1c30122090202ec1b1066500d693181ce8067023401a808b070a0e3403f805d0052) (ReplayFast.packedGroup 6 0x4149d681a70c5e0c940be8065015e09642a940ed838e06640da840307d619fc2ab930d10160ffc30a86310c1618140d6817d04b201968fb9289116a04e4032853101d906b65b48b2b16da28120d2c6d3066500de01b8f5c834339bc1768eb0814b06841c480a5043a0402052c5550ab202941458e01086e0e52052c3ff034208741c481d10a4e149434a832d062a006c2ac857507d602942f0827f01c2007a0d0c59d0aaa0684292828104f24e3c1448523000a0bc20d0c55516be0744292852703c212b4080419f80a60e4a0cbc02504e10176354805c82630e0c42840fb87064862078c0250fa101ee03b807d00f502fe01280f08127024c58980fb15ea02fc5838b0b0c4a4a82049c093034103ee58580bf160e138c4f281bf065201cc43384b71026212418e84c715b502fe0498a69028202fc27c80fa817f024c5348b0b00522c4c1ac80bf15ea008408091dd15ce1a3c264885f0f8a1f1a05fc359012629a458589e506fa2b9c347868d065201ca049c13100e6188c05f8aff13ca06dc58585c509e2024a098c197017e2bfc58584b113ca04c4589872706ee071431281ad160e4b9c22592950dee102497d8afa8263065c05f8aff161612c427889e5036e0ca457a925d002a0db44088ac1237e04048f781311971065e05f8aff161612c42788ae701ee065c1948af4817f27940db8b0b09e2069458980bf033e01cc2e288670c460b0c4098af510920c7448a8ada833f27940db8b0b09e2069458980bf097e0ca407b84f115ea00540cb8ac115ce04041c1822e817f2c2c4f28139096e01cc19486170e6e192c1b08afb15ea067c1e780bf0e6a17948d441a596161c9c27889e5036e0ddc0d2807306c20f3c57d80bf2352203437b8811107613220d6c7150ff220220d2c3770d8a27920d0c02914d1065e92c91c124b9023e212808f1ac906568aa8b5d055228820c8c00f02c5062e1df8aa909622a7a0c3c499117502b601280ac830b17dc09dc015027505de0bb83f7222905de091812d1a2905ce732848f1d29059614888750525058e06f802501f904ee5a5813b0042058c8fa413b89e213bc09d834282c73ba41b5836f027700a45a940fb804a4c5a07cc121023217b2058c2050041025e05d833705b1004e1588012812712d498e8e790aed005e09c801680ff0e1c05c4049804a070c09785c101621912012c04901a6012404b80250092034c02fc27902e609ea012c04901f203ec0e180250b72058c0b285b0804b0094080404980420096192802517660124012c0250171012608c80f901f6070c09c83c300fe017c11d4025827203e407d8049078605940b981770232048c093832b030a070c0148223081600941fe820b0a5e50842d7921b012623ac2cc862f04f6422c14f813b250e44e202fc13900bd0616192859f00520ffc19080f9030a03e407d83c3038604e403f8119043a012400282950b624df20c2c73d0c5e0fbc0628b6916562de414d871f02ee23520acc54d03c9053632784608063062c01841258e66056208ac02d0c8d033e01d80ce821f176423140ff83a6114204fc23d0dfd026604c8fc91f4e11c47dd4099a7fa122c7a34073961a01cc5708ac306a228c2039c07314d606ec2788ae91622279c349927480e701cc0104097816e1602039ca3110862c440148b1525c62ba4347836513ce2c54a0192f0804b070c190839080273b442368ed88023276c56f82c115cd003e0078323001e0c84012800f02d200fc02280410026004400680d30b6209ec118807301f60424090812710e6026404f87030db21b54220827f2442025c3c4409f84f608d40d2850d013e187c1e4852700b204545c0409f84f608d404f80fe81331a64367809881ff06940cf82b90a1a194432b853f069a485c203827709560c6c99082b1013501ce18e800e804b003c190800f063a0402007c169008a01041ca803f021e01cc11181ab026e0614012811f1a86081400a80130022003c006832501f604640908127024a23dc118823503e60a241c980ff029a061c20381950dbe014c251819111964ae481e8e8d005e40fa0c8c8ef07b24ae47684187844607cc90041258242046407d810f064a05a40228041072a00fc039822303560d640c2802503be004400780ef16f208c40f98289072603fc0a68187024a06420cac5610ae5064609884f70882025c9848637247618540ca8191144612dc50f4195938a284c9288a1683230b2417f87a906110496022803f00e6049c203810f030a01cc01f8223008201140b48025072a06ac1928b79001e08c400880fb0232048414480ff029a0e4c1ac81df01de0f3c09884f70882025c155812503220b0454a8bc709e20d720c8cbf1155a13145e54125896e049416081bd235e2e9445b8b86830f049c022803f08ad01ce0c2810f040a05a401f80450082004c10e8025030e11ec19281270b3a0fac04a8073116606240c784b317e20b045e3418f976e0b045f14189896e12c45dd82c117d1061e087818507d6049c0228169004a081401f8041064a2de404a41858656043a092cb93178a2dec5d882ff0d86389a087c04502d200940c28329021e00fc022800d024e04948e88ea0824b011401f8169030a010443f828106f6043c093800f001a00440098119211a049416e827b044a160483388530f7613d406341258ac2)) (q (ReplayFast.packedGroup 6 0x6fc9ce8b5880bf007c0108073159a0404049807f19d6296c115880d06ee43d4279803d902e17dc30e884d10ba14d49054035806a0084080838707120dec115803d003e210c080805f054e2884372831d1429017e50086e5063a27fa01ec01f10861c8c15f82a50c3606dc1668b5c806b008401e810101260e1c01a403d804204041c4837b045609843b58dbe803f007c07a403594b60ab44df401f836613041948061006a0094056802902be00f469d801f07da041a00fc01f02e200842cc805f0466011c0ee405f8042017c08b801e815b018401a84c100420d540f0886880c302b401a403da5560d941b78011057e286a01ac3290366008401e803502a601820b7c6a303a5054e0a981aa806b0084194803d006a01862cc8872806b06cc260803500c200841c181ce80c300f40d981ab004100f6194859901160ca401a84c103661664010825500ca19cc01e815304de0e4c05780b5106605bc20393c103c6108c21b818724fa018416d90b51072024a0b7c021016a13040d9859907da0c8c9758d9110b607a421b816f012602642fb83d6807b09541948035098206cc2cc81a9007a0c8c68484cd090a1ba212ac035098206cc113c437003d061e30880eb10b500d60079171024613040d98187080e00d4191916a806b0ca42cc8123030e00d40458673098206cc203800f004209640f18227240a43ca113c021052608c40cf81c6806b13040d98407065200841838035044e1cdc12a8292830f048419485990116019426081b3030e13040d9867500ca003c194838b0b32008413f843710e6187c00d40358d0e21a4183864b00690956118824e84a7022c0e341b387ea00841948251025e10bc0e184330b3206cc1404251825604ba11dc23b0125093e44080210726071e3d281c684930b7416f80191ab109060d7828d07cd08f611e8a29057a28fa11ec2bb057e2ee211dc9bf05822982117c0291385071e0698093036a17dc0158281038e404408a877f0f9e10cc3fe9010842f024c10b8433045e08de82285f7208508be1f590452032408c0278330842f10cc00a92b90ace44341f5854d0be643aa043c087109e286452b8a51096e131a043c3590f8a021c51987c714a1021e3b78a51042e0e1c1bd89d3010e289210bc01513f906f610b8cdf25760022067c2890b7d00e60de89cc806f00e4067803684430b9c7c1421f8c5a212c6bd421981f6031459586e52299083e1c384de841b0b5c3c1420b94362e547138b8e839f0b3c9108094827304e40e7420182720b120d9c1390365051e09c814682a704e40a940638272018a0f6c13903d907f609c825c83eb04e42f5414982720522065c139019507be09c827483d704e410f41e582720ae20f1c1390d49078609c85fa83bb04e435741d7827214c20eac1390a51074e09c8514839f0c7c47941c9805606a41fb8599090a4322015c1cf1d8200ac2188eca805707240da85f7002a15040e78ec103a6396c217841d1d8e3b0c2d4919f106220dc3e987610e8e3b140cb81a91ca600ac9ad41cf9d0e00540e481cf2571074e0e984331d81074e74381c9036a085400a84391d9610b43be919508464fac76141c983a63a1c0328ecd05f206a41778025008207220e9c1d51cb60fd47608e870b3201947658ecd089e0be410281a905de01640e98eae83ab167c2d8802083a7037c65182071d31074617681a8839f06d410a8e868397147c36d41c994763aba0e3c5470a8240420e2c775255d06e60dc8431202106e61fb8e8707ea06d42198f0707c2301480341b5831e02742cc90e3201e06d486382810042081422741b5883a43440c783f71d9216648718671201d063e79a8433218e10dc86e818f091606a20c7c015201e4ae4091883482f3157c0bc417d804a38ba0abc121025f10bc2cc8329025e049c1fa815710d23fe40128433008a1664159818f0b320a040be41b38b3221cc0d98153247506ce2cc887302a637ea097c29d0982005c1948599036610bc1fa83f7025e055c4348ff9036a10cc2d883cb05c906d605580f082af13041fb832b07ea0f8414e83290b3204e4056810102ae317443941578b32054c62e81568367065426083230366181c1fb88e483670c8c21791b30205038e071827b046e2b5a0d8ca93172a2df45418bbe834f10dc93e41738396223208cc2a3035103e607c812d0226046410a886d047a32ca083c2cf020e025208cc173047a046483541738f7a0466412809481f3081c089812d041a03e2089c1190226405a07cc1731d11021689191391e9a02148204069804a03e2004c54122be15ba001c0690012000a0d2c51f0ee106662fb8092832b01140b1418f90e60e5a0c5c00f08ed062606985b2828b499497c9274823308f47ae8487203d03ee0ca8b5b05a206545ca40ed84620d1a04acc23047a1cea032c3f507fe19fc2ab80ed13ea08841d880650dbe0814389859907d610dc04a85b1002a16b2076c67f0c5e019433f81a480cb155c33f880b027216641ff930d00ca16540918119034e4b543c38205064a0fd4076801511de4ae48838ed10c424182076c13925aa23cc31786310c060094902930d0b3222cc0c5822d01da001407c8041034603ec26d818b0312063c2598bdf174e2a0c5c440ed8c5e11040a2800f01f901961fa867f0aae4c3440583ff07d6100c0769341025e) (q (ReplayFast.packedGroup 6 0x5a2000c0010186060453e40018002030e192803480030ddc27981bf1656030c5b1927521ea0714409880f0bea17dc37a86fb10922de400040c3a7762caa05fc2f123660342052c9cf144229547148a2e8113450c2fc911c8107231c03ec2bb0582024a03dc02522e1009e00f802680eb0bb475b402780f6059c03a802709de13c451980291391009e03e8a270bce12dc00a8891112a009c2c4873102ea204c40788150ff621243f48807107e02240fc8a0f0106130c0528653145102963f485e7097a4a748c583cf089611242228193018616a4a1287d30fc620c405280010b8e18e431d8520814b16a42e98c090a921242041c03500fa00544f880270b1228ac3298a29097a4a748c583cf07da112c99d808320d229fc1058131146501d603a807c812f02949214083822e272203ecbcb210e2f145178083152603240768bcd09de009405f810b00ce01f403b81fd012e0d6436240ed810600a454940c981062a4c0148bcb177218f45e28a2f037e48445e640839796421c5e284f1145e12dc61b881310921fec0df80f70c462db424986671772112c31b930880f7087c0134075857e009e579932f004e138403d8af909e61394530807515e101ee013932f09e24c3c5304027804e298401489dd012601ec204814515d901ee57c802714c2024c4ee9275101e201c40987ff01da0d64997811101062bc408c80b725e601ec05f80c915dd0466013802514c1020e0138a6101da0d642cc932f016e020a013c0ed029e009c07683590b324cbc08c827881db4cbc076859913ba044413c811915be04bc014833b15f104be99780ed0b3209e408c8adf01262774530813309e249dc04e85b082334cbc4ee809304620ab456540ed822204641c0838314c22be430e933f15e200d401980ec82332b7c04989dd022204640148af90d1e1874978411995be04448b38a608223007c0394085810a44f2074c6d50abe07aa068c89d027e0462064c63d09660de2044c63f0b121592041c4f90282060c26c8197088101d605b817c80bf16ec7d340538daa1572025c3891995002e029812700ca048c62e8053000a066c0208089024e012c2af812f03ea002c8e3404b80a600948a580e1000a066c05d8123240a01a40748599002a010404e812701de019430a8d43084603240a480b90c5e002c5af8ceb03ba099c088832d007218dc962820504460d640ef805f0362020c1d587c10f861e8c3d5876702ca03440258075061a2dd4540404b8096090c1804165948e273c5108a831429017e6a1805f0a1e0b0491592b907b214042348ece81d310dc029c025024203a4097855f0c621804317850b008a166415981690502187c02940e9804a048413e8599001e05a405c838b01fa0a048f8862f25aa068c07084411ac2106a04cc28102d1018e9bc822a803709bc1c4801b01720074196806302ca00d2031c389015e02d400d80b903ae0cb400580650d961b5436f838d0b32091c18a805303fe00d410b81f701ee0f6c21980631ed63f3c43b8fa880c700d41478599013203a41f180a1080e0544031809326b2017a04cd037013208540cc41ffa296481406e8121042207fa00dc389071a09bc00f803504520cb48a58191240a0384093800502ca01bc147801b086609fa115c30f049108a60b3862309da03dc10bc23b03f707ec54982bb139d07ee15f82bd139102a608f80a883df024c70f805e83c70b9c21341e185d600aa0eec0052296471c070918a839f17bc8c541a78846069a0dcc0b9258d06de14180348203040403d41b383721da20c7c1ef08b5061e012853682e300942f141318d3604c2052c5570149059e00f8a3082a705dc7764117804a137a080c123097503d600f823e80b707c402d40b98656007a056c27b0482038a01cc22d0071020e397873517e100e60fd803902cd0186628818a80b34ae47d3403d8c0621ea019c035003e00840198231007a0274139826f0126096c02c926f031e10dc2fb822921bd01660108033006a08c400f806102461ecc97b831d00b2093a030c021006a00cc118825b012600f41378273003e38942fb8061036900f601080d30066008401a8231003e00f4030d22124de01641ff87b307ea0b3a01ec021006a00cc118822504b60b1c00f8073012602e403083ed007a2c3c05684af096a020c581403d8126008401a80330462096c00f807301ea2b9452f84f3101a00f487a40f5803e01cc0198225004200d4118861d0b8a096c163868f231a1ec442a82290d7d02e60108035046208944f189bf13d21ee44ed40618066008401a8231049e024c12d8061004200d40198231075a0ebc18e8240815b29b419a8b0e80c306d401585f7019a3cda019c01f0042005404980d304f610cc21b8229042e017c93783ff080600cc76984831dcd017e00a8567257208da01ac0350202007c421806100be008403f8ceb045602b40498dbf055a26fc1bb81b50bee43d2056c021020233ac115831d00fe018402f8035054e0a940f489cf26a60ddc3d24061803e210c030858300be02b40498dbf055a0fc44df40ad803e210c030858300be0a9c1528a4d07e2273a030c021006a02e202fc05f00c217a45034061803e210c080805f004201fc675831d045618740308a09138627fc2c481bb09e618fc8e4406182020084675822b063a007c421805f057e) (ReplayFast.packedGroup 6 0x39643078011264e16942d382870cc219740364079802a08140049147198e01c63bf87570b060054102800d0012102c2fe80711e4501de2fb81a51bf901d62a38599001a002402b85510e763fbc2768609022901760b4820500ea0054093807719161a040048037198e1df48ca877f0f9e151c2cc807904de0234176809525da017c734805d19a1025600687430b563dea046c009001a0254976808c812b00343a185ab20e101e600a8009024e00dc663877f0f9e01e4176809500c74ae403140958a8e00542fc8819024e0fa47cf40798012049c006807900c60236735848b1d7101e600a8009024e00dc663877f0ec24ae4006811b1f0604d484e4077801a039a03ac1270012160c1118599040a10cc0358681199602a40dc406b802a00248a38cc70efa465400680570aa213b42fb82ef1de205ec30e85d080c7003400481a080c300340048e7505da3ad202fc00d001239f202dc00d00122652021c00d001201d473b402b801a002401582f305ce39aa01fc00d001239c41768eb2803b003417a81e2801b0034219800d003a00fc021802100b60eb41d7859906f60c74056405b807e003402d801d0087166400683f5032a010a02dc00d02f200340ca805b007e0024010801f041e08a202dc3f3001900fe01f800d07ea0024111805f00b60074031405b8b3201a413c80610242016a031c015001a0fd4004813f005606d40d482f90bfa0f84867405f8b32026401fc00d00be05e4219803e80bf0654006403f82d200341fa800904461844187859926f200fc2b580e304f60a2c29d832b0472040a01fc00d07ea0024111816900630c3c1a0859901c600fc13d401d8abe007200cc2510659004605e80c10145003600480190062002c032800d0f4a0bcc0a8400d80be008402f859900620194303800d0032002413182df063a0044013835b038d017e00c800d0b3200c403280090a7a34241318168806300c4035801900be0082018c0310032018a035c031001a006410e806301be01ac007862a80d7166413c823106424bda031c13f0af606a424283ff014d00c6018802100321664018804300bf009406f914b0355010e004813f0f4a06d40cc8e248063003400c80090a7a088c0f880bf25ee111c0c5400d806a006400681910012088c0328321017d0036308830f00d6007406880df02c60034106401d81724c3200cc19100620074317803100ca010c3038009064643b424d88a100322e0422640438062007466540318086089c0b48031040a0234187822b06f61e6a018c01500864ae42cc852d0062184421b85dc8087166403b804300be0814010821300c601e2021c043002a01dc34292b9040a05ac046c21300f30024103815d0119010e03b85990012010c02f8407040a47140f44043802a01dc02181e9257101de2cc852d006218441678043861e0d04187859902d20e54071803f85120f8a018c031002a082483282f91ee100c60048e6f05f23b62004c009001600fa004c3f70062002400a80432572042a02cc599013100fe004803102460bc2004c03f07ee00c403b80150086019400481b505e60162004c4010b3201dc00a804300f202542fb809f007610b43bd87450b26002432d805c813f01dc2008599006201e404a8185008617dc049818901d6086c0328d431f463dc47d08b29104e1d0424b83ed1f3d02562cc801500864ae47d4407980ca350c01880150086019c17986b70ef61d1403c85f701262ca410d9057090a415203cc1c921b101de01f8031027e0fdc2008d3a80df02e40b6405785f2162a018c3f70246015c2008599002a010c04a806500624ae43a1826d00de06142fb882f105609bc3c09195198e05649a640318802166402b809500ca350c00a8043006245643bd8745257201be6a180430e8609b42fb80931652086c3e54057807e005402192b900ad017e04f844f02fd015e02f8057003a02e431740578b32010c037840300ad01be200813b012602bc037807880bf017c00e85990c5e0c8c194867b0ce6342424d93790499017e20085990806015c02f813a807f00fc0b1406f81d60b3a02fd37924420b3a02bc05f0bee3ea417c817680870fdc091804303d2019407c4043822208940918599040a010c013807700ae01bc6a580b10502007c01a821505760af4118828900c60404052819f012e3dfa031c59900c5044610283f700ee0e540104043842a100c0f48329040a008402180348217042c17984cc821708840d44077880607a4102807702461004010801f006a08541f688ab008608f410281670c7a009c0108437016e087c0fd8039096a3f0c0aa91348087048c18e8ceb25c609246c880431efd03b6102821f02ce00e412b823c81934b8c00040c3810e27444e286e5138d00060648001006a030c5018b63017203b425b8623281a204c424819d06422d5a064c00101862d82000c10b000202e416080c882170ea45b4400196d6000453e924b01722dba000c00100522dc2000c03506561aa40008b6a81db03245b780c30215000606180c900022d9c1608b70819300045058a0d0186280c925822e80030004064801513d503260008a0b0186280c064818d117d03260dd81c1138601fc501400180020324088807f01d904460648b6f02170b045b240ed802a2c7a064c1bf006a12dc06483210eb24532064c00100fe)))) (q (q (ReplayFast.packedGroup 6 0x6c21b80890726069c10b815f008607ba015c0270b620d6401584af251e01f410f88c6805716c41ac8039004e00ec0918167042e46bc3e087a30452185407b802a807716c41ac80d304f60cb4084808900b6003c00581210ac202440db80870076419c0a681d280b716c41ac80d304f60cb40db80870032073c32b805b033e08a2044c32d0296021e013816700fa021c1d988c6810f0dcc11e821f01da197c46e404381ae087a000c04300010216131800081070a0c10c40038006044a03dc00302e501e614180fa80ef0a0c0d6407590e60002039c5b9000101c6141808e80df000c18d406d85060312035c28316f101a600181b280c7000c072406180060ba202fc00304bd0176001851280b7133c0004059800613aa02bc2832299015614183a480a30a0c5b4404f85062caa026c003206d012e1478000808b000c7ae404183e2000201fc1f3000100f61448000807708d4000403585160002016c0031ed500ae00183008047000c7ab402180063fea00ec003209900661188000802b000c7b0401380064062008c00320950036001900a80133d9c001c59900060084006800900220054009800b0426078200ac011002a000c0068009002603bc00581db03b200d400f8213040e08541a5805505f6175404b83f50a66026c1e387cd232a006405780b704de008c1bd831d013a084c001801f03b600540048423003a0afc061808702c21e4a011c21303b6000c0068009004e0e4c15e83470836007200cc00f04f60a240ad83c110e5004e008801300ca084c10a805a80270034004821315f9004600982810006024c00a800d0022002c95c84330495004600682cb0082019401f85f70021004e0018023003609bc05b8019002a003401d800b024e14b4009802d22b21dfc3ab802b25724ddc02c402b802a4ae401e802a807700ec846803b000600340048393199647dc94483570e1a1bb401a403b8006003402b801f280613b2011c019002a00ec005803d008a4ae4011403d8006024c00a85f700a100ee001803b11860ca418e837b00e6031c846800d0012015c57e80cd217500ee13d835900060024013803b006a007c0b3807d0462083c4df89db22ce278a01dc003004e0d642578082803310cc00180190016049c0cb815700e6107421783e11bd2188c923808480330fd4004803b009a10bc2af801901e200f4461908c807b09ec11a82330462000c006887301721b2c36a832d019614e40f240198abe09ec11a8003001a0944665804b019600f436a850d00310136006806b1efd00ee00180348047003400480650a5a026c121804f00b10076609919f1d51001e14188f68007081400680090b32001c001801107ea019410e801d0496078429684a7022a00ec02682a08023003422e81b500160072001c599002a08140088023024e002c001801300ba0142009c00918ee004a02ec5990022008c005852d002a081401691590efe1f3c40c80030046002c00880070b3208140158437001a0054296888b00ba172c02c405d805a45643be91950ef245e46ed84230fee173c10182ad0d6643dc0e6907e80a34ae400688968007008c00881270016003c004800300f6004a001c205002a16640088023001614b495c800918d645643bf87610eae0144066800280b30fac84d4051801a2262022d2b90057003484f82ef2225008e0088599001a00240118007002a081400692b904d9008e0328c230aa219e47f7401188660c940b4800707ea0044093800b0046065c02280090446010c195840b1bd20e92011c00d10e100462198599000e0fd40158023002100ae0068dc480470fd402d800d0ce2107440d4011801a227a003c3250b320054102800d000e0044011800b11c5008e00a800d00120b2c085802b006e0104216803f0ef617dc3a28022802310cc008404185ce074201fc00d212e0bcc7c640238b26335c0de401180b2001e004858304460054102800d00ba001c008800b007e15e403480af0082376c01285830b32002c2b08015001a00b466f877f0eae1f3c9769377213646b42bf83df0a56108c09081d501ba008c0c783e5021e0e4a01fc1690022160c02e8007001e002420382230086102a008c0070b3200541028063002a002401b8cc70ef61d143bf87cf001a4bb43a185f7039637f2003c4330022065c022800b0012160c11185470b320054102800d007e0bbc0288e63055e054c77080070bee061406c87790efa1dec13d80430f3a46543a2919f1dba4e0c19782d306064dc46f0824480a305a40088015007e0bbc022800b0012160c111804300a200242c185470b320054205808880a3337c3bd87450efa46542a385f70b9a37f201fc1690b320174008800b00a2011400485830446010c01f4051801a109c0048e6309fe183475e40438b3209ec14480510242036a01fc01500e2337a008c1690866017403a855f0012160c111859904f600440f9828b0462033c07f860123e203c40cf4011802a08140049147198e1dec3a2877d232a1de43ce822500ba01d403785830446151c2cc801105da010c02f80610bee467c2ff80d91ce64e0c19782d306064dc46f0803e808700541028009228e331c3bd87450b06010c004840a8087151c2fc859900ee3eb2008c001073e00541028009228e331c3be91950efe1d842c1822303be003403c805f0086) (ReplayFast.packedGroup 4 0x13c3118076800f020401b84bd007e010400a83db000e013402f860508bd001e665873d072604a42b0816f03d900160698127097a0c8404082230b6200c408f800500a6332a002cc230aa23dfc0178fee8003003419080810446034c000801904f210cc003803d000a034c1118433000e021405f8d090dd2018421b801308fa002200cc00d00020c84040822301a6091c1378437084602bc05a843303ae317493180070a560064005812101b603842b0804b0271006601b80150026017200ac0150045004e242848100250056016801503ce0112000c00d0642020411180d30b6209ec08f8021080e001c03a80190056003c000402b8006018c36a86cb033e128c28b4021801a034c13d8081044616c419083e100560e0c01d8197001e04dc6f4800100aa01e402b82c9004100ee0068081044616c419083e10056034c08f827b00361b54365851725aa03a2015c35901a601d4028807100da013c279806b249d006e8a3807b0e0e01642a88f7f1fde035472b400d81a600ac00681270452085c0458ccb01ee006c0d4400d8056034c01d81230086022c034800c808715b4100812300ce027401c832d004e0d64137801b024a0e4c1d58147034e0ef416a87bf01420434344883b0176112c93c80f30166482c0af403b81a6094c01380d306b2)) (q (ReplayFast.packedGroup 3 0x240968002801300dc21b842300be0052003c0010712007c31783af075a034c05685511efe17dc0498e6107ee03e2002c22b03d1000605c8001000e00241f980b7000900261908081005200940e180d3002e05c4024818723ee02ac082827b010601cc023862f07c2006a003c027000200a400384af0802057c03e80f506de332c38788c6800f00040148025022e0fb41fb862f020d0006006808104460c840698001097a0fcc093812b007200240038279010a00d401e81af05e2332c132828502860132003c001097a00e4006808107e6034c0938009023a04ac00283a70642088c123826f086e108c05a80068013) (q (ReplayFast.packedGroup 2 0x94002812300020ca40008325000a034c007800b00020c746759205078200240f480932806001a004c005024e034c8e8813d11710016000807f0002001419281b6800b00041928004800f00742fb8010800b0004064800719d6423417880050065001e0008389003e18bc06480d3048e0c74003826f0866) (ReplayFast.packedGroup 1 0x2d2000c01280010006003c09383f500ca03f4070806e800700041ff800107ea01940014001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32476 : (runProg 6 (evenMask 217) (s32476,get4 s32476 0) p32476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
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
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h92 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s32476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7225 u82 82),(R u1 Z3 1)⟩,⟨Z967,(R Z4801 u72 72),Z967,Z967⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5959,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2940 113),Z6624,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z3986 u72 72),Z7459,(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5124 u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u42 Z2149 42),(R Z6102 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u92 Z3113 92),(R Z6748 u82 82),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z530 15),Z4252,Z7758,(R u15 Z530 15)⟩,⟨(R (R u26 Z1314 26) u28 28),Z5301,(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2401,(R Z6230 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6901 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R Z4628 u103 103),Z721,Z721⟩,⟨Z1534,(R Z5639 u112 112),Z1534,Z1534⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,⟨Z3496,Z7096,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R Z7260 u82 82),(R u65 Z30 65)⟩,⟨(R u92 Z1016 92),(R (R Z4846 u72 72) u120 120),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6008,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u26 Z2980 26),Z6675,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z268,(R (R Z4034 u72 72) u112 112),Z7595,Z268⟩,⟨(R u24 Z1186 24),(R Z5183 u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2218,Z6140,Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z6776,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4312,Z7807,(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z5341,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6961,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),(R Z4698 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5698 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u120 120),Z6539,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3564,Z7131,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7286 u82 82),(R u65 Z66 65)⟩,⟨Z1072,(R Z4892 u72 72),Z1072,Z1072⟩,⟨(R u102 Z1975 102),Z6032,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3031 63),Z6700,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4146,Z7691,(R u15 Z314 15)⟩,⟨(R u24 Z1202 24),(R Z5205 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6166,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3201,Z6829,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R Z4440 u103 103),Z7851,(R u79 Z648 79)⟩,⟨Z1479,(R Z5405 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2542 49),Z6334,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R Z4752 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6567,Z2750,Z2750⟩,⟨Z3616,Z7163,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7357,(R u65 Z129 65)⟩,⟨(R u24 Z1090 24),Z5062,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2131 u106 106),Z6079,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3088,Z6729,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z441 65),Z4196,Z7729,(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z5252,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,(R Z6202 u82 82),Z2348,Z2348⟩,⟨Z3223,Z6873,Z3223,Z3223⟩⟩,⟨⟨Z697,(R Z4502 u120 120),Z697,Z697⟩,⟨Z1504,(R Z5460 u112 112),Z1504,Z1504⟩,⟨(R Z2593 u82 82),Z6426,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,(R Z7045 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z922,(R Z4779 u72 72),Z922,Z922⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5856,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u102 Z2799 102),Z6598,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3663,(R Z7185 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7240 u82 82),(R u1 Z8 1)⟩,⟨Z973,(R (R Z4810 u72 72) u120 120),Z973,Z973⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z6655,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3998 u72 72),Z7485,(R u65 Z221 65)⟩,⟨Z1167,(R Z5135 u120 120),Z1167,Z1167⟩,⟨(R u42 Z2153 42),Z6110,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3124,(R Z6754 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4268,Z7762,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1363 u28 28),Z5306,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6907 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4638 u103 103) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1541,(R Z5648 u112 112),Z1541,Z1541⟩,⟨Z2665,Z6518,Z2665,Z2665⟩,⟨Z3505,Z7102,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7264 u82 82),(R u1 Z36 1)⟩,⟨Z1032,(R Z4853 u72 72),Z1032,Z1032⟩,⟨(R u102 Z1957 102),Z6015,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3002,Z6682,Z3002,Z3002⟩⟩,⟨⟨(R Z273 u38 38),(R Z4042 u72 72),Z7610,(R Z273 u38 38)⟩,⟨(R u24 Z1190 24),(R Z5188 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,⟨Z3177,Z6785,Z3177,Z3177⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4328,Z7833,(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z5361,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u113 Z2528 113),Z6284,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6969,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4712 u112 112) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,(R Z5704 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6548,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,Z7135,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7290 u82 82),Z88⟩,⟨(R u24 Z1077 24),(R Z4896 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2002 u40 40),Z6040,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3049 127),Z6706,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4176 u112 112),Z7695,(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1236 26),Z5210,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2304,(R Z6174 u82 82),Z2304,Z2304⟩,⟨Z3209,Z6836,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4458 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,Z5411,Z1483,Z1483⟩,⟨(R u49 Z2546 49),Z6342,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4757 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5749 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2768,Z6572,Z2768,Z2768⟩,⟨Z3632,Z7167,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,Z7389,(R Z162 u12 12)⟩,⟨Z1094,(R Z5070 u120 120),Z1094,Z1094⟩,⟨(R u42 Z2137 42),Z6084,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3095 u28 28),Z6733,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u65 Z450 65),Z4208,Z7736,(R u65 Z450 65)⟩,⟨(R u26 Z1294 26),Z5256,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2354 42),(R Z6212 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3227,Z6881,Z3227,Z3227⟩⟩,⟨⟨Z707,Z4512,Z707,Z707⟩,⟨Z1510,(R Z5496 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6434,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R Z7050 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z938,(R Z4783 u72 72),Z938,Z938⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5860 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R Z7191 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7246 u82 82),(R u65 Z21 65)⟩,⟨Z980,(R Z4832 u72 72),Z980,Z980⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),Z6662,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4005 u72 72),Z7583,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z5144 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2157 42),Z6127,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u63 Z3136 63),(R Z6761 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4298 u112 112),Z7766,(R u79 Z555 79)⟩,⟨(R u92 Z1371 92),(R Z5310 u120 120),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2475 u40 40),Z6254,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3256 127),(R Z6914 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4676,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1548 u90 90),Z5657,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2671 u36 36),Z6524,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,Z7118,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7270 u82 82),(R u1 Z40 1)⟩,⟨Z1051,(R Z4857 u72 72),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6020,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6688,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z290,Z4122,Z7625,Z290⟩,⟨(R u24 Z1194 24),Z5193,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u42 Z2243 42),Z6155,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3191,Z6808,Z3191,Z3191⟩⟩,⟨⟨Z618,(R Z4358 u120 120),Z7839,Z618⟩,⟨Z1452,(R Z5369 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6292,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z6987,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4720 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),(R (R Z5728 u103 103) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),Z6556,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z7147,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,Z7322,(R u1 Z104 1)⟩,⟨Z1081,(R (R Z4900 u72 72) u112 112),Z1081,Z1081⟩,⟨(R u42 Z2089 42),Z6058,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),Z6711,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4182,Z7709,(R Z375 u40 40)⟩,⟨(R u26 Z1242 26),Z5220,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2326,(R Z6190 u82 82),Z2326,Z2326⟩,⟨Z3214,Z6843,Z3214,Z3214⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨Z1495,(R Z5415 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2550 49),Z6408,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4766 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5823 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),Z6584,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3641,Z7171,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3915,Z7413,(R (R Z166 u12 12) u36 36)⟩,⟨Z1111,(R Z5084 u112 112),Z1111,Z1111⟩,⟨(R u42 Z2141 42),Z6090,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3100,Z6739,Z3100,Z3100⟩⟩,⟨⟨(R u26 Z465 26),Z4234,Z7744,(R u26 Z465 26)⟩,⟨(R u26 Z1298 26),Z5263,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u42 Z2361 42),(R Z6219 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3233 63),Z6888,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z713,Z4536,Z713,Z713⟩,⟨Z1516,(R Z5507 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6440,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,Z7058,Z3460,Z3460⟩⟩,⟨⟨Z949,(R Z4788 u72 72),Z949,Z949⟩,⟨(R u100 Z1854 100),(R (R Z5869 u112 112) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6614,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3688,(R Z7200 u82 82),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7253 u82 82),(R u65 Z25 65)⟩,⟨(R u24 Z989 24),(R Z4837 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1906 102),Z5991,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u26 Z2972 26),Z6668,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4020 u72 72) u103 103),Z7587,(R u65 Z239 65)⟩,⟨Z1181,(R (R Z5168 u103 103) u112 112),Z1181,Z1181⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨(R u127 Z3153 127),Z6768,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4303 u120 120),Z7786,(R u92 (R u76 Z594 76) 92)⟩,⟨Z1393,Z5315,Z1393,Z1393⟩,⟨(R Z2479 u40 40),Z6264,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3260 127),Z6930,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4684 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2683 100),Z6534,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3547,Z7125,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R Z7282 u82 82),(R u1 Z44 1)⟩,⟨Z1058,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6026,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3019 63),Z6694,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z294 u72 72),Z4130,Z7629,(R Z294 u72 72)⟩,⟨(R u24 Z1198 24),(R Z5200 u103 103),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6160,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3197,Z6814,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4366,Z7845,(R u15 Z634 15)⟩,⟨Z1470,(R (R Z5393 u103 103) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z6991,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4728 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5740 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,Z7159,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7350,(R u65 Z118 65)⟩,⟨Z1086,Z5057,Z1086,Z1086⟩,⟨Z2122,Z6064,Z2122,Z2122⟩,⟨Z3068,Z6718,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z4188,Z7725,(R u1 Z426 1)⟩,⟨Z1277,(R Z5243 u112 112),Z1277,Z1277⟩,⟨Z2343,(R Z6195 u82 82),Z2343,Z2343⟩,⟨Z3219,Z6847,Z3219,Z3219⟩⟩,⟨⟨Z692,Z4492,Z692,Z692⟩,⟨Z1500,(R Z5440 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2570 113),Z6414,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R Z7040 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z878 26),(R Z4771 u72 72),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1791,(R (R Z5834 u103 103) u112 112),Z1791,Z1791⟩,⟨Z2788,Z6591,Z2788,Z2788⟩,⟨Z3647,(R Z7178 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3978 u72 72),Z7445,(R u100 Z177 100)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5091,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u42 Z2145 42),Z6095,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3109,Z6744,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z486 76),(R Z4242 u120 120),Z7754,(R u76 Z486 76)⟩,⟨(R u26 Z1308 26),Z5267,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u102 Z2383 102),(R Z6224 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),Z6896,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z717,(R Z4544 u120 120),Z717,Z717⟩,⟨Z1520,Z5602,Z1520,Z1520⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7067,Z3488,Z3488⟩⟩,⟨⟨Z961,(R (R Z4796 u72 72) u120 120),Z961,Z961⟩,⟨(R u100 Z1858 100),Z5942,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2880 u40 40),Z6619,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3708,(R Z7218 u82 82),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7226 u82 82),(R u1 Z4 1)⟩,⟨Z969,(R Z4802 u72 72),Z969,Z969⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5960,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2943 113),Z6626,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3988 u72 72),Z7475,(R u1 Z200 1)⟩,⟨Z1129,Z5125,Z1129,Z1129⟩,⟨(R u42 Z2150 42),(R Z6104 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u92 Z3115 92),(R Z6749 u82 82),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z531 15),Z4254,Z7759,(R u15 Z531 15)⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6902 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4632 u103 103),Z722,Z722⟩,⟨Z1535,(R Z5640 u120 120),Z1535,Z1535⟩,⟨Z2647,Z6512,Z2647,Z2647⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R Z7261 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4847 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6010,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6676,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4036 u72 72) u112 112),Z7596,(R Z270 u38 38)⟩,⟨(R u24 Z1187 24),(R Z5184 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6777,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4318,Z7811,(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5349 u120 120),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6962,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4700 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5700,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6540,Z2700,Z2700⟩,⟨Z3566,Z7132,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7287 u82 82),(R u65 Z68 65)⟩,⟨Z1074,(R Z4893 u72 72),Z1074,Z1074⟩,⟨Z1989,(R Z6034 u82 82),Z1989,Z1989⟩,⟨(R u63 Z3036 63),Z6702,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4148,Z7692,(R u15 Z315 15)⟩,⟨(R u24 Z1204 24),Z5206,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨Z3202,Z6831,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),Z4452,Z7852,(R u79 Z656 79)⟩,⟨Z1480,Z5406,Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6336,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z7000,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4753 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6568,Z2753,Z2753⟩,⟨Z3618,Z7164,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7359,(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),Z5067,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2133 u106 106),Z6080,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,Z6730,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4202,Z7730,(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),Z5253,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2349 42),(R Z6203 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3224,Z6875,Z3224,Z3224⟩⟩,⟨⟨Z702,(R Z4504 u120 120),Z702,Z702⟩,⟨(R u26 Z1506 26),(R Z5461 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2594,Z6428,Z2594,Z2594⟩,⟨Z3380,(R Z7047 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z925,(R (R Z4780 u72 72) u112 112),Z925,Z925⟩,⟨(R u100 Z1846 100),(R (R Z5857 u112 112) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2801 u120 120),Z6599,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3665,(R Z7186 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7243 u82 82),(R u1 Z18 1)⟩,⟨Z974,(R Z4811 u72 72),Z974,Z974⟩,⟨Z1886,Z5968,Z1886,Z1886⟩,⟨(R u113 Z2953 113),Z6656,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4000 u72 72),Z7486,(R u65 Z225 65)⟩,⟨Z1168,Z5136,Z1168,Z1168⟩,⟨(R u42 Z2154 42),Z6118,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3125 63),(R Z6755 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4270,Z7763,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1364 u28 28),(R (R Z5307 u112 112) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6244,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6908 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4640 u103 103) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1542,(R Z5650 u120 120),Z1542,Z1542⟩,⟨(R Z2668 u36 36),Z6519,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,Z7104,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7267 u82 82),(R u1 Z37 1)⟩,⟨Z1045,(R Z4854 u72 72),Z1045,Z1045⟩,⟨(R u102 Z1958 102),Z6016,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z3012 u106 106),Z6683,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z281,(R Z4044 u72 72),Z7611,Z281⟩,⟨(R u24 Z1191 24),(R Z5189 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2240,Z6151,Z2240,Z2240⟩,⟨Z3182,Z6790,Z3182,Z3182⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4340 u103 103),Z7835,(R u92 (R u76 Z610 76) 92)⟩,⟨(R u92 (R u76 Z1440 76) 92),(R Z5365 u103 103),(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R u113 Z2529 113),Z6286,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6970,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4714 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1629 u28 28),(R Z5705 u120 120),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2707 49),Z6551,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,Z7136,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7291 u82 82),(R u1 Z90 1)⟩,⟨(R u24 Z1078 24),(R Z4897 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6707,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4178 u120 120),Z7696,(R u24 Z359 24)⟩,⟨(R u26 Z1238 26),Z5211,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2315,(R Z6182 u82 82),Z2315,Z2315⟩,⟨Z3210,Z6837,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R Z4460 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R (R Z5412 u112 112) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z6344,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4763 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5750 u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2774 u38 38),Z6580,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3633,Z7168,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3885,Z7391,(R (R Z163 u12 12) u36 36)⟩,⟨Z1095,Z5071,Z1095,Z1095⟩,⟨(R u42 Z2138 42),Z6086,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3096 u28 28),Z6735,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u65 Z452 65),Z4210,Z7737,(R u65 Z452 65)⟩,⟨(R u26 Z1295 26),Z5257,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u42 Z2355 42),(R Z6214 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3228,Z6882,Z3228,Z3228⟩⟩,⟨⟨Z708,(R Z4524 u103 103),Z708,Z708⟩,⟨(R u26 Z1511 26),(R (R Z5503 u112 112) u120 120),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2598 49),Z6435,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7051 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z940,(R Z4784 u72 72),Z940,Z940⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5861 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2826 63),Z6610,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3683,(R Z7197 u82 82),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7247 u82 82),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),(R (R Z4834 u72 72) u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1896 u38 38),Z5986,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,Z6663,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),(R Z4006 u72 72),Z7584,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z5145 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2159 42),Z6128,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3140 63),(R Z6762 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4300 u112 112),Z7767,(R u79 Z556 79)⟩,⟨(R u92 Z1375 92),(R Z5311 u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2476 u40 40),Z6256,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3257 127),(R Z6915 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4680 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1549 u90 90),(R Z5659 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2672 u36 36),Z6526,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3524,Z7120,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7271 u82 82),(R u1 Z41 1)⟩,⟨Z1052,(R Z4858 u72 72),Z1052,Z1052⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6022,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6690,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4124,Z7626,(R u102 Z291 102)⟩,⟨(R u24 Z1195 24),Z5195,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u42 Z2245 42),Z6156,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3194,Z6809,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R Z4360 u120 120),Z7841,(R u15 Z621 15)⟩,⟨Z1465,(R Z5370 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6298,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6988,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4722 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,(R (R Z5729 u103 103) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2731 113),Z6558,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7149,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,Z7329,(R u65 Z115 65)⟩,⟨Z1082,(R (R Z4901 u72 72) u120 120),Z1082,Z1082⟩,⟨(R u42 Z2090 42),Z6060,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3061 127),Z6713,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4183,Z7718,Z406⟩,⟨Z1261,Z5221,Z1261,Z1261⟩,⟨Z2328,(R Z6191 u82 82),Z2328,Z2328⟩,⟨Z3215,Z6844,Z3215,Z3215⟩⟩,⟨⟨Z689,Z4470,Z689,Z689⟩,⟨Z1496,(R Z5416 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2551 49),Z6410,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,Z7036,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4767 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z5824 u103 103) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),Z6587,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,Z7172,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3926,Z7421,(R (R Z167 u12 12) u36 36)⟩,⟨Z1112,(R Z5085 u120 120),Z1112,Z1112⟩,⟨(R u42 Z2142 42),Z6091,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u92 Z3101 92),Z6740,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u42 Z466 42),Z4236,Z7745,(R u42 Z466 42)⟩,⟨(R u26 Z1305 26),(R Z5264 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2364,(R Z6220 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z6890,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,(R Z4538 u112 112),Z714,Z714⟩,⟨(R u26 Z1517 26),Z5587,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2623 113),Z6442,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,Z7062,Z3463,Z3463⟩⟩,⟨⟨Z950,(R (R Z4791 u72 72) u103 103),Z950,Z950⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5870 u112 112) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2860,Z6615,Z2860,Z2860⟩,⟨Z3699,(R Z7201 u82 82),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7254 u82 82),(R u65 Z27 65)⟩,⟨(R u92 Z1004 92),(R Z4838 u72 72),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z1923 u103 103),Z5992,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u42 Z2977 42),Z6670,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z244,(R Z4028 u72 72),Z7588,Z244⟩,⟨(R u24 Z1183 24),(R Z5179 u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2210,Z6135,Z2210,Z2210⟩,⟨(R u127 Z3154 127),Z6769,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4304 u120 120),Z7793,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 Z1425 92),Z5316,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2509 49),Z6272,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z6935,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4688,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5683 u103 103) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2687 100),Z6535,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3551,Z7126,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7283 u82 82),(R u1 Z45 1)⟩,⟨Z1063,(R Z4889 u72 72),Z1063,Z1063⟩,⟨(R u102 Z1967 102),Z6027,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3023 63),Z6695,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,Z4140,Z7630,Z300⟩,⟨(R u24 Z1199 24),Z5202,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u100 Z2276 100),Z6162,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3198,Z6815,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4424,Z7847,(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5394 u103 103) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2538 113),Z6314,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z6995,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4730,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5741,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z7160,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,Z7351,(R u65 Z126 65)⟩,⟨(R u24 Z1087 24),Z5058,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2125,Z6067,Z2125,Z2125⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4190,Z7726,(R u65 Z434 65)⟩,⟨Z1280,(R Z5244 u120 120),Z1280,Z1280⟩,⟨Z2344,(R Z6196 u82 82),Z2344,Z2344⟩,⟨Z3220,Z6855,Z3220,Z3220⟩⟩,⟨⟨Z693,Z4496,Z693,Z693⟩,⟨(R u26 Z1501 26),Z5443,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2572 113),Z6415,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R Z7042 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z879 26),(R Z4772 u72 72),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z1799 100),(R Z5853 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2789 102),Z6592,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3649,(R Z7180 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3980 u72 72),Z7450,(R u76 Z181 76)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5098 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u42 Z2146 42),Z6098,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u92 Z3110 92),Z6745,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4244 u120 120),Z7755,(R u76 Z496 76)⟩,⟨(R (R u26 Z1309 26) u28 28),(R (R Z5289 u103 103) u120 120),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨Z2384,(R Z6226 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3240 63),Z6898,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z718,Z4546,Z718,Z718⟩,⟨Z1528,(R Z5604 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2634 113),Z6494,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7072,Z3489,Z3489⟩⟩,⟨⟨Z964,(R Z4797 u72 72),Z964,Z964⟩,⟨(R u100 Z1859 100),Z5954,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3710,(R Z7222 u82 82),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z7238 u82 82),(R u1 Z6 1)⟩,⟨Z970,(R Z4807 u72 72),Z970,Z970⟩,⟨(R u100 Z1864 100),(R Z5962 u82 82),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3990 u72 72),Z7481,(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),Z5127,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2151 42),Z6106,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u92 Z3117 92),(R Z6751 u82 82),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4264,Z7760,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1357,(R Z5303 u112 112),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6904 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R (R Z4634 u103 103) u112 112),Z723,Z723⟩,⟨Z1536,(R Z5643 u112 112),Z1536,Z1536⟩,⟨Z2654,Z6514,Z2654,Z2654⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7262 u82 82),(R u65 Z32 65)⟩,⟨Z1023,(R Z4848 u72 72),Z1023,Z1023⟩,⟨(R u102 Z1955 102),Z6011,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6678,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4038 u72 72) u120 120),Z7604,(R Z271 u38 38)⟩,⟨(R u24 Z1188 24),Z5186,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2236,Z6147,Z2236,Z2236⟩,⟨(R u127 Z3166 127),Z6778,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4322,Z7814,(R u76 Z606 76)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z5352,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨(R u113 Z2526 113),Z6282,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6966,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5702 u112 112) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2701 49),Z6546,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3570,Z7133,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7288 u82 82),(R u65 Z70 65)⟩,⟨Z1075,(R (R Z4894 u72 72) u112 112),Z1075,Z1075⟩,⟨(R Z1998 u40 40),(R Z6036 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3037 63),Z6703,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4168,Z7693,(R u79 Z340 79)⟩,⟨(R u24 Z1207 24),Z5207,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2300,(R Z6170 u82 82),Z2300,Z2300⟩,⟨Z3203,Z6833,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4454 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R Z5408 u112 112),Z1481,Z1481⟩,⟨(R u49 Z2544 49),Z6338,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z7007,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z787 79),(R Z4755 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,(R (R Z5747 u112 112) u120 120),Z1712,Z1712⟩,⟨Z2755,Z6570,Z2755,Z2755⟩,⟨Z3619,Z7165,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z7361,Z139⟩,⟨(R u24 Z1092 24),Z5068,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2134 u106 106),Z6082,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3093 u28 28),(R Z6731 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z447 65),Z4204,Z7731,(R u65 Z447 65)⟩,⟨Z1287,(R Z5254 u112 112),Z1287,Z1287⟩,⟨Z2351,(R Z6204 u82 82),Z2351,Z2351⟩,⟨Z3225,Z6877,Z3225,Z3225⟩⟩,⟨⟨Z703,Z4508,Z703,Z703⟩,⟨(R u26 Z1507 26),Z5462,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2595 49),Z6430,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z7048 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z926,(R (R Z4781 u72 72) u120 120),Z926,Z926⟩,⟨(R u100 Z1847 100),(R Z5858 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩,⟨Z3666,(R Z7187 u82 82),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7244 u82 82),(R u65 Z19 65)⟩,⟨(R u24 Z976 24),(R Z4812 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1892 u38 38),Z5970,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4002 u72 72),Z7488,(R u65 Z226 65)⟩,⟨Z1171,Z5137,Z1171,Z1171⟩,⟨(R u42 Z2155 42),Z6120,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3127 63),(R Z6759 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4272,Z7764,(R u79 Z550 79)⟩,⟨(R Z1366 u28 28),(R Z5308 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6250,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6912 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4644 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1546,(R Z5651 u120 120),Z1546,Z1546⟩,⟨Z2669,Z6520,Z2669,Z2669⟩,⟨Z3517,Z7105,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7268 u82 82),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z4855 u72 72) u112 112),Z1046,Z1046⟩,⟨(R u102 Z1959 102),Z6018,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3013 u90 90),Z6684,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4046 u72 72),Z7622,(R u102 Z282 102)⟩,⟨(R u24 Z1192 24),(R Z5190 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨Z3185,Z6791,Z3185,Z3185⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4348,Z7836,(R u92 (R u76 Z611 76) 92)⟩,⟨(R u92 (R Z1442 u90 90) 92),Z5367,(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,⟨(R u113 Z2530 113),Z6288,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z6982,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4716 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u92 Z1644 92),(R Z5706 u120 120),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2717 49),Z6552,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,Z7143,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R Z7292 u82 82),(R u1 Z91 1)⟩,⟨(R u24 Z1079 24),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 Z2084 42),Z6050,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3051 127),Z6708,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4180 u120 120),Z7703,(R u24 Z365 24)⟩,⟨(R u26 Z1239 26),(R Z5218 u112 112),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2317,(R Z6184 u82 82),Z2317,Z2317⟩,⟨Z3212,Z6838,Z3212,Z3212⟩⟩,⟨⟨Z669,Z4462,Z669,Z669⟩,⟨Z1491,(R Z5413 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2548 49),Z6346,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7030,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4764 u72 72) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1754 100),(R Z5751 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2775,Z6582,Z2775,Z2775⟩,⟨Z3635,Z7169,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,Z7396,(R Z164 u36 36)⟩,⟨Z1096,Z5072,Z1096,Z1096⟩,⟨(R u42 Z2139 42),Z6087,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3097 u28 28),Z6737,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z455,Z4212,Z7740,Z455⟩,⟨(R u26 Z1296 26),(R Z5260 u103 103),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2358,(R Z6216 u82 82),Z2358,Z2358⟩,⟨Z3229,Z6883,Z3229,Z3229⟩⟩,⟨⟨Z709,Z4530,Z709,Z709⟩,⟨(R u26 Z1512 26),(R Z5504 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2610 49),Z6436,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7052 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z941,(R Z4786 u72 72),Z941,Z941⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5864 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2847 127),Z6611,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7198 u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7251 u82 82),(R u65 Z23 65)⟩,⟨(R u24 Z983 24),(R (R Z4835 u72 72) u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨Z2965,Z6664,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R Z4007 u72 72),Z7585,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),Z5146,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z6763 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4301 u120 120),Z7768,(R u79 Z557 79)⟩,⟨(R u92 Z1376 92),Z5312,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2477,Z6258,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R Z6916 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4681 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1551 u90 90),(R Z5660 u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2673 u36 36),Z6528,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3525,Z7123,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7278 u82 82),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z4877 u72 72) u103 103),Z1053,Z1053⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6023,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6691,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z292 102),Z4126,Z7627,(R u102 Z292 102)⟩,⟨(R u24 Z1196 24),Z5196,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2248,Z6158,Z2248,Z2248⟩,⟨Z3195,Z6812,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4362,Z7843,(R u15 Z622 15)⟩,⟨Z1468,Z5371,Z1468,Z1468⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z6989,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4724 u120 120),Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z6559,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3593,Z7151,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,Z7343,(R u65 Z116 65)⟩,⟨Z1083,(R (R Z4902 u72 72) u120 120),Z1083,Z1083⟩,⟨Z2109,Z6062,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6714 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,Z7722,(R u1 Z414 1)⟩,⟨Z1273,Z5235,Z1273,Z1273⟩,⟨Z2339,(R Z6192 u82 82),Z2339,Z2339⟩,⟨Z3216,Z6845,Z3216,Z3216⟩⟩,⟨⟨Z690,Z4472,Z690,Z690⟩,⟨Z1497,Z5417,Z1497,Z1497⟩,⟨(R u113 Z2568 113),Z6411,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,(R Z7037 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4768 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5828 u103 103) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u38 38),Z6588,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3644,(R Z7175 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3930,Z7442,(R u76 Z175 76)⟩,⟨Z1122,Z5086,Z1122,Z1122⟩,⟨(R u42 Z2143 42),Z6092,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u92 Z3106 92),Z6742,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4238 u112 112),Z7746,(R u26 Z476 26)⟩,⟨(R u26 Z1306 26),(R Z5265 u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u42 Z2367 42),(R Z6222 u82 82),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3237 63),Z6891,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4540 u112 112),Z715,Z715⟩,⟨(R u26 Z1518 26),Z5593,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2624 113),Z6444,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7063,Z3465,Z3465⟩⟩,⟨⟨Z951,(R Z4793 u72 72),Z951,Z951⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5871 u112 112),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u24 Z2863 24),Z6616,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3701,(R Z7216 u82 82),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7255 u82 82),(R u65 Z28 65)⟩,⟨(R u92 Z1005 92),(R Z4843 u72 72),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5996,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u26 Z2978 26),Z6672,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z247,(R Z4030 u72 72),Z7593,Z247⟩,⟨(R u24 Z1184 24),(R Z5180 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2212,Z6136,Z2212,Z2212⟩,⟨(R u127 Z3162 127),Z6774,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4308,Z7796,(R u92 (R u76 Z601 76) 92)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z5324 u120 120),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u49 Z2510 49),Z6274,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),Z6943,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5694 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2689 100),Z6536,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3553,Z7127,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7284 u82 82),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z4890 u72 72) u112 112),Z1070,Z1070⟩,⟨(R u102 Z1968 102),Z6030,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3024 63),Z6696,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,Z7631,(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),Z5203,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6163,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3199,Z6816,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4426,Z7848,(R u79 Z646 79)⟩,⟨Z1473,Z5403,Z1473,Z1473⟩,⟨(R u113 Z2540 113),Z6316,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6996,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z766 15),Z4732,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6564,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z7161,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7352,(R u65 Z127 65)⟩,⟨(R u24 Z1088 24),Z5060,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2128,Z6068,Z2128,Z2128⟩,⟨Z3079,Z6721,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z437 65),Z4192,Z7727,(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),Z5246,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R Z6198 u82 82),Z2345,Z2345⟩,⟨Z3221,Z6862,Z3221,Z3221⟩⟩,⟨⟨Z694,(R Z4498 u112 112),Z694,Z694⟩,⟨Z1502,(R Z5451 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2573 113),Z6416,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3373,(R Z7043 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z887,(R Z4773 u72 72),Z887,Z887⟩,⟨(R u100 Z1800 100),(R Z5854 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2796 102),Z6595,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3651,(R Z7183 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z3982 u72 72),Z7451,(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1126 u88 88),(R Z5099 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u42 Z2147 42),Z6099,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3111,Z6746,Z3111,Z3111⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4246,Z7756,(R (R Z510 u90 90) u106 106)⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z5299 u112 112),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u102 Z2394 102),(R Z6227 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),Z6899,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,Z4550,Z719,Z719⟩,⟨Z1529,(R Z5605 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2635 113),Z6495,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7080,Z3491,Z3491⟩⟩,⟨⟨Z965,(R Z4798 u72 72),Z965,Z965⟩,⟨(R u100 Z1860 100),Z5955,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2921 49),Z6622,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,(R Z7223 u82 82),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7239 u82 82),(R u1 Z7 1)⟩,⟨(R u24 Z971 24),(R (R Z4809 u72 72) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u100 Z1868 100),(R Z5964 u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2947 113),Z6654,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3992 u72 72),Z7482,(R u1 Z213 1)⟩,⟨Z1155,(R Z5134 u112 112),Z1155,Z1155⟩,⟨(R u42 Z2152 42),Z6108,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3118,(R Z6753 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4266,Z7761,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1362 u28 28),(R Z5304 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6236,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6906 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4636 u103 103) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1540,(R (R Z5647 u112 112) u120 120),Z1540,Z1540⟩,⟨Z2656,Z6516,Z2656,Z2656⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R Z7263 u82 82),(R u65 Z34 65)⟩,⟨Z1031,(R (R Z4851 u72 72) u103 103),Z1031,Z1031⟩,⟨(R u102 Z1956 102),Z6012,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2992,Z6680,Z2992,Z2992⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4040 u72 72) u120 120),Z7609,(R Z272 u38 38)⟩,⟨(R u24 Z1189 24),(R (R Z5187 u112 112) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨Z3175,Z6783,Z3175,Z3175⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4326,Z7817,(R u92 (R u76 Z607 76) 92)⟩,⟨(R u92 Z1438 92),(R Z5360 u120 120),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2527 113),Z6283,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6968,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4710 u112 112) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5703 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),Z6547,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,Z7134,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3859,(R Z7289 u82 82),(R Z87 u82 82)⟩,⟨Z1076,(R (R Z4895 u72 72) u120 120),Z1076,Z1076⟩,⟨(R Z2001 u40 40),Z6038,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),Z6704,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4172,Z7694,(R u79 Z343 79)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨Z2303,(R Z6172 u82 82),Z2303,Z2303⟩,⟨Z3208,Z6835,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R Z4456 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R Z5409 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2545 49),Z6340,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3322,Z7022,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4756 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5748 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,Z6571,Z2764,Z2764⟩,⟨Z3620,Z7166,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7387,Z141⟩,⟨Z1093,(R Z5069 u112 112),Z1093,Z1093⟩,⟨Z2135,Z6083,Z2135,Z2135⟩,⟨(R Z3094 u28 28),Z6732,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,Z7732,(R u65 Z449 65)⟩,⟨(R u26 Z1293 26),(R Z5255 u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2352,(R Z6210 u82 82),Z2352,Z2352⟩,⟨Z3226,Z6880,Z3226,Z3226⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨Z1508,Z5463,Z1508,Z1508⟩,⟨(R u49 Z2596 49),Z6432,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R Z7049 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z936,(R Z4782 u72 72),Z936,Z936⟩,⟨(R u100 Z1848 100),(R Z5859 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2814 63),Z6607,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R Z7189 u82 82),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7245 u82 82),(R u65 Z20 65)⟩,⟨(R u24 Z977 24),(R Z4827 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1893 u38 38),Z5978,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4004 u72 72),Z7578,(R u65 Z227 65)⟩,⟨Z1174,Z5143,Z1174,Z1174⟩,⟨(R u42 Z2156 42),Z6126,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3128 63),(R Z6760 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4296,Z7765,(R u79 Z551 79)⟩,⟨(R u92 Z1369 92),(R Z5309 u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2467,Z6252,Z2467,Z2467⟩,⟨(R u127 Z3255 127),(R Z6913 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4648 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1547 u90 90),(R Z5655 u103 103),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2670 u36 36),Z6522,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3519,Z7106,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7269 u82 82),(R u1 Z39 1)⟩,⟨Z1048,(R (R Z4856 u72 72) u120 120),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6019,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6686,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4048 u72 72),Z7624,(R u102 Z283 102)⟩,⟨(R u24 Z1193 24),(R Z5191 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨Z3186,Z6807,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z613 76),(R Z4356 u112 112),Z7837,(R u76 Z613 76)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6290,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z6983,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4718 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u92 Z1645 92),(R Z5726 u103 103),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2719 49),Z6555,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,Z7144,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,Z7321,(R u1 Z92 1)⟩,⟨(R u24 Z1080 24),(R (R Z4899 u72 72) u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u42 Z2086 42),Z6052,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3056 127),Z6710,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4181,Z7704,(R u24 Z370 24)⟩,⟨(R u26 Z1241 26),(R Z5219 u120 120),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2318,(R Z6189 u82 82),Z2318,Z2318⟩,⟨Z3213,Z6842,Z3213,Z3213⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨Z1494,(R Z5414 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2549 49),Z6406,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,Z7033,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4765 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z6583,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,Z7170,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3902,Z7412,(R (R Z165 u12 12) u36 36)⟩,⟨Z1110,Z5077,Z1110,Z1110⟩,⟨(R u42 Z2140 42),Z6088,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3099,Z6738,Z3099,Z3099⟩⟩,⟨⟨Z459,Z4232,Z7743,Z459⟩,⟨(R u26 Z1297 26),Z5262,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u42 Z2360 42),(R Z6218 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3232 63),(R Z6884 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z711,Z4532,Z711,Z711⟩,⟨(R u26 Z1513 26),(R Z5506 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2621 113),Z6438,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,Z7057,Z3458,Z3458⟩⟩,⟨⟨Z948,(R Z4787 u72 72),Z948,Z948⟩,⟨(R u100 Z1852 100),(R Z5865 u112 112),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z2850 127),Z6612,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R Z7199 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7252 u82 82),(R u65 Z24 65)⟩,⟨Z986,(R Z4836 u72 72),Z986,Z986⟩,⟨(R u102 Z1905 102),Z5990,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u26 Z2969 26),Z6667,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4008 u72 72),Z7586,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),Z5147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,Z6131,Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z6766,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4302 u120 120),Z7783,(R u76 Z593 76)⟩,⟨Z1382,Z5314,Z1382,Z1382⟩,⟨(R Z2478 u40 40),Z6260,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),Z6921,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4682 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1552 u90 90),Z5661,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u100 Z2681 100),Z6532,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3543,Z7124,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R Z7279 u82 82),(R u1 Z43 1)⟩,⟨Z1057,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1057,Z1057⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6024,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z293 102),Z4128,Z7628,(R u102 Z293 102)⟩,⟨(R u24 Z1197 24),Z5197,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 Z2254 42),Z6159,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3196,Z6813,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z632 15),Z4364,Z7844,(R u15 Z632 15)⟩,⟨Z1469,Z5372,Z1469,Z1469⟩,⟨(R u113 Z2535 113),Z6311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z6990,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4726 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5739 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z6560,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,Z7158,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7348,(R u65 Z117 65)⟩,⟨Z1085,(R Z4903 u72 72),Z1085,Z1085⟩,⟨Z2121,Z6063,Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z6716,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,Z7723,(R u1 Z415 1)⟩,⟨Z1274,Z5236,Z1274,Z1274⟩,⟨Z2342,(R Z6194 u82 82),Z2342,Z2342⟩,⟨Z3218,Z6846,Z3218,Z3218⟩⟩,⟨⟨Z691,(R Z4484 u103 103),Z691,Z691⟩,⟨Z1499,Z5432,Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z6412,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7038 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z875 26),(R Z4769 u72 72),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1789 u36 36),(R (R (R Z5832 u103 103) u112 112) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2787 102),Z6590,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3645,(R Z7177 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z3958 u112 112),Z7443,(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5087,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u42 Z2144 42),Z6094,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3108,Z6743,Z3108,Z3108⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4240 u112 112),Z7747,(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1307 26),Z5266,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u102 Z2382 102),(R Z6223 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),Z6895,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R Z4542 u120 120),Z716,Z716⟩,⟨(R u26 Z1519 26),(R Z5595 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7065,Z3467,Z3467⟩⟩,⟨⟨Z960,(R (R Z4795 u72 72) u112 112),Z960,Z960⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5872 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u24 Z2872 24),Z6618,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3703,(R Z7217 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7256 u82 82),(R u65 Z29 65)⟩,⟨Z1006,(R (R Z4845 u72 72) u112 112),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5999,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u42 Z2979 42),Z6674,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z261,(R Z4032 u72 72),Z7594,Z261⟩,⟨(R u24 Z1185 24),Z5181,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2217,Z6139,Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6775,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4310,Z7804,(R u76 Z602 76)⟩,⟨(R u92 Z1427 92),Z5325,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2514 49),Z6276,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6944,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4696 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5695 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2693 100),Z6538,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3563,Z7128,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7285 u82 82),(R u65 Z63 65)⟩,⟨Z1071,(R (R Z4891 u72 72) u120 120),Z1071,Z1071⟩,⟨(R u102 Z1969 102),Z6031,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3025 63),Z6698,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4144,Z7632,(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R Z5204 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u76 Z2278 76),Z6164,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3200,Z6817,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4428,Z7850,(R u79 Z647 79)⟩,⟨Z1478,(R Z5404 u112 112),Z1478,Z1478⟩,⟨Z2541,Z6330,Z2541,Z2541⟩,⟨Z3317,Z6998,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R Z4751 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5744 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6566,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,Z7162,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7356,(R u65 Z128 65)⟩,⟨(R u24 Z1089 24),Z5061,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2130 u106 106),Z6071,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,Z6727,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),Z4194,Z7728,(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),Z5247,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,(R Z6200 u82 82),Z2347,Z2347⟩,⟨Z3222,Z6869,Z3222,Z3222⟩⟩,⟨⟨Z695,(R Z4500 u112 112),Z695,Z695⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z6418,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z7044 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z917,(R Z4778 u72 72),Z917,Z917⟩,⟨(R Z1817 u103 103),Z5855,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2798 102),Z6596,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3661,(R Z7184 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3984 u72 72),Z7452,(R u100 Z183 100)⟩,⟨(R Z1127 u82 82),Z5100,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u42 Z2148 42),Z6100,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u92 Z3112 92),Z6747,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z512,Z4250,Z7757,Z512⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5300 u120 120),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6228 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z4552,Z720,Z720⟩,⟨Z1530,(R (R Z5628 u103 103) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2636 113),Z6496,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,Z7081,Z3495,Z3495⟩⟩,⟨⟨Z966,(R Z4800 u72 72),Z966,Z966⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5956,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2932 49),Z6623,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3719,(R Z7224 u82 82),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32476 ok32476)
